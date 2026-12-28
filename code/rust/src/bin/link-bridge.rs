//! Zero-dependency pure-integer NDJSON stdio bridge binary (`link-bridge`) for `@cluesurf/link`.
//!
//! Exposes native `cluesurf_link` algorithms over a fail-closed line-delimited JSON protocol:
//! - `ping`: reports protocol version, capabilities (`dijkstra`, `egraph`, `mdl_eval`), and hard limits
//! - `solve_dijkstra`: exact deterministic integer Dijkstra over bounded directed weighted graphs
//!   (matching TypeScript `solveUniversalProblem` bit-for-bit, with optional `ProblemGraph` mode)
//! - `evaluate_specialist_mdl`: exact Elias-gamma two-part MDL + live batch verification via
//!   `cluesurf_link::specializer::emulate_specialist_eval_mdl_wgsl`
//! - `egraph_simplify`: sound algebraic E-Graph saturation and minimum-cost extraction via
//!   `cluesurf_link::engine::IntEGraph` and `verify_term_equivalence`
//!
//! Hard invariants:
//! - Zero external crates (`std` + `cluesurf_link` only)
//! - Zero floating-point types or literals
//! - Zero randomness or PRNGs
//! - Strict fail-closed bounds on line bytes, JSON nesting depth, nodes, edges, steps, and candidates

use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};
use std::io::{self, BufRead, Write};

use cluesurf_link::engine::{
    audit_rewrite_axiom_soundness, verify_term_equivalence, IntEGraph, RewriteAxiom, TermExpr,
};
use cluesurf_link::shaders::compute_dispatch_2d;
use cluesurf_link::specializer::{
    emulate_specialist_eval_mdl_wgsl, exact_bit_width, flat_sequence_bits, library_bits,
    signed_bit_diff, CandidateMetaGpu, SpecialistEvalParamsGpu, CAND_DISABLED_BIT,
};
use cluesurf_link::INF_U32;

const PROTOCOL_VERSION: u32 = 1;
const MAX_LINE_BYTES: usize = 4_194_304;
const MAX_JSON_DEPTH: usize = 32;
const MAX_NODES: usize = 65_536;
const MAX_EDGES: usize = 262_144;
const MAX_EXPANSIONS: usize = 262_144;
const MAX_STEPS: usize = 65_536;
const MAX_ACTIONS: usize = 1_024;
const MAX_CANDIDATES: usize = 4_096;
const MAX_SKILL_LIBRARY: usize = 512;
const MAX_EGRAPH_ITERS: usize = 64;
const MAX_EXPR_NODES: usize = 512;

#[derive(Clone, Debug, PartialEq, Eq)]
enum JsonValue {
    Null,
    Bool(bool),
    Int(i128),
    Str(String),
    Array(Vec<JsonValue>),
    Object(BTreeMap<String, JsonValue>),
}

impl JsonValue {
    fn as_object(&self) -> Result<&BTreeMap<String, JsonValue>, String> {
        match self {
            JsonValue::Object(map) => Ok(map),
            _ => Err("expected JSON object".to_string()),
        }
    }

    fn as_array(&self) -> Result<&[JsonValue], String> {
        match self {
            JsonValue::Array(items) => Ok(items),
            _ => Err("expected JSON array".to_string()),
        }
    }

    fn as_str(&self) -> Result<&str, String> {
        match self {
            JsonValue::Str(s) => Ok(s.as_str()),
            _ => Err("expected JSON string".to_string()),
        }
    }

    fn as_i128(&self) -> Result<i128, String> {
        match self {
            JsonValue::Int(n) => Ok(*n),
            _ => Err("expected JSON integer".to_string()),
        }
    }

    fn as_u64(&self) -> Result<u64, String> {
        let v = self.as_i128()?;
        if v < 0 || v > (u64::MAX as i128) {
            return Err("integer out of u64 range".to_string());
        }
        Ok(v as u64)
    }

    fn as_u32(&self) -> Result<u32, String> {
        let v = self.as_i128()?;
        if v < 0 || v > (u32::MAX as i128) {
            return Err("integer out of u32 range".to_string());
        }
        Ok(v as u32)
    }

    fn as_i32(&self) -> Result<i32, String> {
        let v = self.as_i128()?;
        if v < (i32::MIN as i128) || v > (i32::MAX as i128) {
            return Err("integer out of i32 range".to_string());
        }
        Ok(v as i32)
    }

    fn as_usize(&self) -> Result<usize, String> {
        let v = self.as_i128()?;
        if v < 0 || v > (usize::MAX as i128) {
            return Err("integer out of usize range".to_string());
        }
        Ok(v as usize)
    }
}

struct JsonParser<'a> {
    input: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            input,
            bytes: input.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_root(&mut self) -> Result<JsonValue, String> {
        self.skip_ws();
        let val = self.parse_value(0)?;
        self.skip_ws();
        if self.pos != self.bytes.len() {
            return Err("trailing characters after JSON value".to_string());
        }
        Ok(val)
    }

    fn parse_value(&mut self, depth: usize) -> Result<JsonValue, String> {
        if depth > MAX_JSON_DEPTH {
            return Err("JSON nesting depth exceeded".to_string());
        }
        self.skip_ws();
        let ch = self.peek().ok_or_else(|| "unexpected end of JSON".to_string())?;
        match ch {
            b'{' => self.parse_object(depth + 1),
            b'[' => self.parse_array(depth + 1),
            b'"' => self.parse_string().map(JsonValue::Str),
            b't' => self.parse_literal(b"true", JsonValue::Bool(true)),
            b'f' => self.parse_literal(b"false", JsonValue::Bool(false)),
            b'n' => self.parse_literal(b"null", JsonValue::Null),
            b'-' | b'0'..=b'9' => self.parse_integer().map(JsonValue::Int),
            _ => Err("unexpected token in JSON".to_string()),
        }
    }

    fn parse_literal(&mut self, lit: &[u8], out: JsonValue) -> Result<JsonValue, String> {
        if self.bytes.len() - self.pos < lit.len() {
            return Err("truncated JSON literal".to_string());
        }
        if &self.bytes[self.pos..self.pos + lit.len()] != lit {
            return Err("invalid JSON literal".to_string());
        }
        self.pos += lit.len();
        Ok(out)
    }

    fn parse_integer(&mut self) -> Result<i128, String> {
        let start = self.pos;
        let negative = if self.peek() == Some(b'-') {
            self.pos += 1;
            true
        } else {
            false
        };
        let digit_start = self.pos;
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err("leading zero in JSON integer".to_string());
                }
            }
            Some(b'1'..=b'9') => {
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => return Err("invalid JSON integer".to_string()),
        }
        if matches!(self.peek(), Some(b'.' | b'e' | b'E')) {
            return Err("floating-point numbers are forbidden in discrete protocol".to_string());
        }
        if self.pos == digit_start {
            return Err("empty integer token".to_string());
        }
        let slice = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| "invalid UTF-8 in integer".to_string())?;
        let parsed = slice
            .parse::<i128>()
            .map_err(|_| "integer out of i128 bounds".to_string())?;
        if negative && parsed == 0 && slice == "-0" {
            return Err("negative zero is forbidden".to_string());
        }
        Ok(parsed)
    }

    fn parse_string(&mut self) -> Result<String, String> {
        if self.peek() != Some(b'"') {
            return Err("expected opening quote".to_string());
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b < 0x20 {
                return Err("unescaped control character in JSON string".to_string());
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = self
                    .peek()
                    .ok_or_else(|| "truncated escape in JSON string".to_string())?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000C}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        if self.bytes.len() - self.pos < 4 {
                            return Err("truncated unicode escape".to_string());
                        }
                        let hex = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
                            .map_err(|_| "invalid unicode escape".to_string())?;
                        let code = u32::from_str_radix(hex, 16)
                            .map_err(|_| "invalid hex in unicode escape".to_string())?;
                        self.pos += 4;
                        let ch = char::from_u32(code)
                            .ok_or_else(|| "unsupported surrogate unicode escape".to_string())?;
                        out.push(ch);
                    }
                    _ => return Err("unknown escape sequence in JSON string".to_string()),
                }
            } else {
                let ch = self.input[self.pos..]
                    .chars()
                    .next()
                    .ok_or_else(|| "unexpected end of string".to_string())?;
                out.push(ch);
                self.pos += ch.len_utf8();
            }
        }
        Err("unterminated JSON string".to_string())
    }

    fn parse_array(&mut self, depth: usize) -> Result<JsonValue, String> {
        self.pos += 1;
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonValue::Array(items));
        }
        loop {
            let val = self.parse_value(depth)?;
            items.push(val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonValue::Array(items));
                }
                _ => return Err("expected ',' or ']' in JSON array".to_string()),
            }
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<JsonValue, String> {
        self.pos += 1;
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonValue::Object(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            if map.contains_key(&key) {
                return Err(format!("duplicate JSON object key: {key}"));
            }
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err("expected ':' after JSON object key".to_string());
            }
            self.pos += 1;
            let val = self.parse_value(depth)?;
            map.insert(key, val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonValue::Object(map));
                }
                _ => return Err("expected ',' or '}' in JSON object".to_string()),
            }
        }
    }
}

fn json_escape_string(input: &str) -> String {
    let mut out = String::with_capacity(input.len() + 2);
    out.push('"');
    for ch in input.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn format_id_field(id_opt: Option<&JsonValue>) -> String {
    match id_opt {
        Some(JsonValue::Int(n)) => format!(",\"id\":{n}"),
        Some(JsonValue::Str(s)) => format!(",\"id\":{}", json_escape_string(s)),
        _ => String::new(),
    }
}

fn error_response(id_opt: Option<&JsonValue>, code: &str, message: &str) -> String {
    format!(
        "{{\"ok\":false{},\"error_code\":{},\"error\":{}}}",
        format_id_field(id_opt),
        json_escape_string(code),
        json_escape_string(message)
    )
}

fn get_required<'a>(
    obj: &'a BTreeMap<String, JsonValue>,
    key: &str,
) -> Result<&'a JsonValue, String> {
    obj.get(key)
        .ok_or_else(|| format!("missing required field '{key}'"))
}

fn handle_ping(id_opt: Option<&JsonValue>) -> String {
    format!(
        "{{\"ok\":true{},\"protocol_version\":{},\"capabilities\":[\"dijkstra\",\"egraph\",\"mdl_eval\"],\"limits\":{{\"max_nodes\":{},\"max_edges\":{},\"max_steps\":{},\"max_expansions\":{},\"max_candidates\":{}}}}}",
        format_id_field(id_opt),
        PROTOCOL_VERSION,
        MAX_NODES,
        MAX_EDGES,
        MAX_STEPS,
        MAX_EXPANSIONS,
        MAX_CANDIDATES
    )
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct DijkstraSolveOutput {
    status: &'static str,
    solved: bool,
    actions: Vec<u32>,
    final_state: usize,
    total_cost: u128,
    expansions: usize,
    peak_memory_states: usize,
}

/// Exact deterministic integer Dijkstra matching `@cluesurf/link`'s `solveUniversalProblem`
/// bit-for-bit on `(cost, insertion_sequence)` ordering, viability filtering, multi-goal sets,
/// `max_expansions`, and fail-closed `max_memory_states` truncation.
fn solve_universal_dijkstra_exact(
    node_count: usize,
    start: usize,
    is_goal: &[bool],
    viable: &[bool],
    adjacency: &[Vec<(u32, usize, u64)>],
    max_expansions: usize,
    max_memory_states: usize,
) -> DijkstraSolveOutput {
    if !viable[start] {
        return DijkstraSolveOutput {
            status: "unsolvable",
            solved: false,
            actions: Vec::new(),
            final_state: start,
            total_cost: 0,
            expansions: 0,
            peak_memory_states: 1,
        };
    }
    if is_goal[start] {
        return DijkstraSolveOutput {
            status: "solved",
            solved: true,
            actions: Vec::new(),
            final_state: start,
            total_cost: 0,
            expansions: 0,
            peak_memory_states: 1,
        };
    }

    let mut best_cost: Vec<Option<u128>> = vec![None; node_count];
    let mut best_seq: Vec<u64> = vec![u64::MAX; node_count];
    let mut parent: Vec<Option<(usize, u32)>> = vec![None; node_count];
    let mut heap: BinaryHeap<(Reverse<u128>, Reverse<u64>, usize)> = BinaryHeap::new();

    best_cost[start] = Some(0);
    best_seq[start] = 0;
    let mut next_sequence: u64 = 1;
    let mut known_states: usize = 1;
    let mut peak_memory_states: usize = 1;
    let mut expansions: usize = 0;
    let mut memory_capped = false;
    let mut min_dropped_memory_cost: Option<u128> = None;
    let mut expansion_capped = false;

    heap.push((Reverse(0), Reverse(0), start));

    while let Some((Reverse(cur_cost), Reverse(cur_seq), cur_state)) = heap.pop() {
        if best_cost[cur_state] != Some(cur_cost) || best_seq[cur_state] != cur_seq {
            continue;
        }

        if is_goal[cur_state] {
            if let Some(min_dropped) = min_dropped_memory_cost {
                if cur_cost > min_dropped {
                    return DijkstraSolveOutput {
                        status: "memory_budget_exhausted",
                        solved: false,
                        actions: Vec::new(),
                        final_state: start,
                        total_cost: 0,
                        expansions,
                        peak_memory_states,
                    };
                }
            }
            let mut actions = Vec::new();
            let mut walk = cur_state;
            while let Some((prev, act)) = parent[walk] {
                actions.push(act);
                walk = prev;
            }
            actions.reverse();
            return DijkstraSolveOutput {
                status: "solved",
                solved: true,
                actions,
                final_state: cur_state,
                total_cost: cur_cost,
                expansions,
                peak_memory_states,
            };
        }

        if expansions >= max_expansions {
            expansion_capped = true;
            break;
        }

        expansions += 1;
        for &(action_id, next_state, step_cost) in &adjacency[cur_state] {
            if !viable[next_state] {
                continue;
            }
            let next_cost = match cur_cost.checked_add(step_cost as u128) {
                Some(v) => v,
                None => continue,
            };
            let existing = best_cost[next_state];
            if let Some(prev_cost) = existing {
                if next_cost >= prev_cost {
                    continue;
                }
            } else if known_states >= max_memory_states {
                memory_capped = true;
                min_dropped_memory_cost = Some(match min_dropped_memory_cost {
                    Some(prev) if prev <= next_cost => prev,
                    _ => next_cost,
                });
                continue;
            } else {
                known_states += 1;
                if known_states > peak_memory_states {
                    peak_memory_states = known_states;
                }
            }

            let seq = next_sequence;
            next_sequence = next_sequence.saturating_add(1);
            best_cost[next_state] = Some(next_cost);
            best_seq[next_state] = seq;
            parent[next_state] = Some((cur_state, action_id));
            heap.push((Reverse(next_cost), Reverse(seq), next_state));
        }
    }

    let status = if expansion_capped {
        "expansion_budget_exhausted"
    } else if memory_capped {
        "memory_budget_exhausted"
    } else {
        "unsolvable"
    };

    DijkstraSolveOutput {
        status,
        solved: false,
        actions: Vec::new(),
        final_state: start,
        total_cost: 0,
        expansions,
        peak_memory_states,
    }
}

fn handle_solve_dijkstra(
    id_opt: Option<&JsonValue>,
    obj: &BTreeMap<String, JsonValue>,
) -> Result<String, String> {
    let node_count = get_required(obj, "node_count")?.as_usize()?;
    if node_count == 0 || node_count > MAX_NODES {
        return Err(format!(
            "node_count must lie in 1..={MAX_NODES}, received {node_count}"
        ));
    }
    let start = get_required(obj, "start")?.as_usize()?;
    if start >= node_count {
        return Err("start state out of bounds".to_string());
    }
    let goals_arr = get_required(obj, "goals")?.as_array()?;
    if goals_arr.is_empty() || goals_arr.len() > node_count {
        return Err("goals must be non-empty and <= node_count".to_string());
    }
    let mut is_goal = vec![false; node_count];
    for g in goals_arr {
        let idx = g.as_usize()?;
        if idx >= node_count {
            return Err("goal state out of bounds".to_string());
        }
        is_goal[idx] = true;
    }

    let max_expansions = get_required(obj, "max_expansions")?.as_usize()?;
    if max_expansions == 0 || max_expansions > MAX_EXPANSIONS {
        return Err(format!(
            "max_expansions must lie in 1..={MAX_EXPANSIONS}"
        ));
    }

    let max_memory_states = match obj.get("max_memory_states") {
        Some(val) => {
            let m = val.as_usize()?;
            if m == 0 || m > MAX_NODES {
                return Err(format!("max_memory_states must lie in 1..={MAX_NODES}"));
            }
            m
        }
        None => node_count,
    };

    let mut viable = vec![true; node_count];
    if let Some(mask_val) = obj.get("viable_mask") {
        let mask_arr = mask_val.as_array()?;
        if mask_arr.len() != node_count {
            return Err("viable_mask length must equal node_count".to_string());
        }
        for (i, item) in mask_arr.iter().enumerate() {
            let bit = item.as_u32()?;
            if bit > 1 {
                return Err("viable_mask entries must be 0 or 1".to_string());
            }
            viable[i] = bit == 1;
        }
    }

    let edges_arr = get_required(obj, "edges")?.as_array()?;
    if edges_arr.len() > MAX_EDGES {
        return Err(format!("edges length exceeds MAX_EDGES ({MAX_EDGES})"));
    }

    let engine_mode = match obj.get("engine_mode") {
        Some(v) => v.as_str()?,
        None => "universal",
    };

    let mut adjacency: Vec<Vec<(u32, usize, u64)>> = vec![Vec::new(); node_count];
    for edge_val in edges_arr {
        let tuple = edge_val.as_array()?;
        if tuple.len() != 4 {
            return Err("each edge must be [u, action_id, v, cost]".to_string());
        }
        let u = tuple[0].as_usize()?;
        let action_id = tuple[1].as_u32()?;
        let v = tuple[2].as_usize()?;
        let cost = tuple[3].as_u64()?;
        if u >= node_count || v >= node_count {
            return Err("edge endpoint out of bounds".to_string());
        }
        if cost == u64::MAX {
            return Err("edge cost must be < u64::MAX".to_string());
        }
        adjacency[u].push((action_id, v, cost));
    }

    let outcome = match engine_mode {
        "universal" | "problem_graph" => solve_universal_dijkstra_exact(
            node_count,
            start,
            &is_goal,
            &viable,
            &adjacency,
            max_expansions,
            max_memory_states,
        ),
        _ => return Err(format!("unsupported engine_mode: {engine_mode}")),
    };

    let actions_json: Vec<String> = outcome.actions.iter().map(|a| a.to_string()).collect();
    Ok(format!(
        "{{\"ok\":true{},\"status\":{},\"solved\":{},\"actions\":[{}],\"final_state\":{},\"total_cost\":{},\"expansions\":{},\"peak_memory_states\":{}}}",
        format_id_field(id_opt),
        json_escape_string(outcome.status),
        outcome.solved,
        actions_json.join(","),
        outcome.final_state,
        json_escape_string(&outcome.total_cost.to_string()),
        outcome.expansions,
        outcome.peak_memory_states
    ))
}

fn parse_u32_or_inf(val: &JsonValue) -> Result<u32, String> {
    let n = val.as_i128()?;
    if n == -1 {
        return Ok(INF_U32);
    }
    if n < 0 || n > (u32::MAX as i128) {
        return Err("table entry out of u32/-1 range".to_string());
    }
    Ok(n as u32)
}

fn handle_evaluate_specialist_mdl(
    id_opt: Option<&JsonValue>,
    obj: &BTreeMap<String, JsonValue>,
) -> Result<String, String> {
    let num_states = get_required(obj, "num_states")?.as_u32()?;
    let num_actions = get_required(obj, "num_actions")?.as_u32()?;
    let initial_state = get_required(obj, "initial_state")?.as_u32()?;
    let max_dl_bits = get_required(obj, "max_dl_bits")?.as_u32()?;
    let mdl_weight = get_required(obj, "mdl_weight")?.as_u32()?;
    let max_exec_steps = get_required(obj, "max_exec_steps")?.as_u32()?;

    if num_states == 0 || (num_states as usize) > MAX_NODES {
        return Err(format!("num_states must lie in 1..={MAX_NODES}"));
    }
    if num_actions == 0 || (num_actions as usize) > MAX_ACTIONS {
        return Err(format!("num_actions must lie in 1..={MAX_ACTIONS}"));
    }
    if initial_state >= num_states {
        return Err("initial_state out of bounds".to_string());
    }
    if max_dl_bits == 0 {
        return Err("max_dl_bits must be >= 1".to_string());
    }
    if max_exec_steps == 0 || (max_exec_steps as usize) > MAX_STEPS {
        return Err(format!("max_exec_steps must lie in 1..={MAX_STEPS}"));
    }

    let expected_table_len = (num_states as usize)
        .checked_mul(num_actions as usize)
        .ok_or_else(|| "state*action table overflow".to_string())?;
    if expected_table_len > MAX_EDGES {
        return Err("state*action table exceeds MAX_EDGES".to_string());
    }

    let next_state_arr = get_required(obj, "next_state_table")?.as_array()?;
    let step_cost_arr = get_required(obj, "step_cost_table")?.as_array()?;
    let state_flags_arr = get_required(obj, "state_flags")?.as_array()?;

    if next_state_arr.len() != expected_table_len || step_cost_arr.len() != expected_table_len {
        return Err("transition table length must equal num_states * num_actions".to_string());
    }
    if state_flags_arr.len() != (num_states as usize) {
        return Err("state_flags length must equal num_states".to_string());
    }

    let mut next_state_table = Vec::with_capacity(expected_table_len);
    for item in next_state_arr {
        next_state_table.push(parse_u32_or_inf(item)?);
    }
    let mut step_cost_table = Vec::with_capacity(expected_table_len);
    for item in step_cost_arr {
        step_cost_table.push(parse_u32_or_inf(item)?);
    }
    let mut state_flags = Vec::with_capacity(num_states as usize);
    for item in state_flags_arr {
        state_flags.push(item.as_u32()?);
    }

    let mut library: Vec<Vec<u32>> = Vec::new();
    if let Some(lib_val) = obj.get("library") {
        let lib_arr = lib_val.as_array()?;
        if lib_arr.len() > MAX_SKILL_LIBRARY {
            return Err(format!("library exceeds MAX_SKILL_LIBRARY ({MAX_SKILL_LIBRARY})"));
        }
        for skill_val in lib_arr {
            let skill_arr = skill_val.as_array()?;
            if skill_arr.len() > MAX_STEPS {
                return Err("skill length exceeds MAX_STEPS".to_string());
            }
            let mut skill = Vec::with_capacity(skill_arr.len());
            for act in skill_arr {
                skill.push(act.as_u32()?);
            }
            library.push(skill);
        }
    }

    let candidates_arr = get_required(obj, "candidates")?.as_array()?;
    if candidates_arr.is_empty() || candidates_arr.len() > MAX_CANDIDATES {
        return Err(format!(
            "candidates length must lie in 1..={MAX_CANDIDATES}"
        ));
    }

    let action_bits = exact_bit_width(num_actions as u64);
    let lib_def_bits = library_bits(&library, action_bits);

    let mut packed_actions: Vec<u32> = Vec::new();
    let mut candidate_meta: Vec<CandidateMetaGpu> = Vec::with_capacity(candidates_arr.len());
    let mut candidate_call_bits: Vec<u64> = Vec::with_capacity(candidates_arr.len());
    let mut candidate_lens: Vec<u64> = Vec::with_capacity(candidates_arr.len());

    for cand_val in candidates_arr {
        let cand_obj = cand_val.as_object()?;
        let actions_arr = get_required(cand_obj, "actions")?.as_array()?;
        let call_site_bits = get_required(cand_obj, "call_site_bits")?.as_u64()?;
        if actions_arr.len() > MAX_STEPS {
            return Err("candidate actions length exceeds MAX_STEPS".to_string());
        }
        if packed_actions.len().saturating_add(actions_arr.len()) > MAX_EDGES {
            return Err("total packed candidate actions exceed MAX_EDGES".to_string());
        }
        let offset = packed_actions.len() as u32;
        for act in actions_arr {
            packed_actions.push(act.as_u32()?);
        }
        let disabled = match cand_obj.get("disabled") {
            None => 0,
            Some(JsonValue::Bool(true)) => CAND_DISABLED_BIT,
            Some(JsonValue::Bool(false)) => 0,
            Some(_) => return Err("candidate field 'disabled' must be a boolean".to_string()),
        };
        let over_dl_budget = call_site_bits == 0 || call_site_bits > (max_dl_bits as u64);
        let effective_flags = if over_dl_budget {
            disabled | CAND_DISABLED_BIT
        } else {
            disabled
        };
        candidate_meta.push(CandidateMetaGpu {
            action_offset: offset,
            action_len: actions_arr.len() as u32,
            dl_bits: call_site_bits.min(u32::MAX as u64) as u32,
            flags: effective_flags,
        });
        candidate_call_bits.push(call_site_bits);
        candidate_lens.push(actions_arr.len() as u64);
    }

    let (_, _, grid_width) = compute_dispatch_2d(candidate_meta.len() as u64);
    let params = SpecialistEvalParamsGpu {
        num_candidates: candidate_meta.len() as u32,
        num_states,
        num_actions,
        initial_state,
        max_dl_bits,
        mdl_weight,
        grid_width,
        max_exec_steps,
    };

    let evals = emulate_specialist_eval_mdl_wgsl(
        params,
        &candidate_meta,
        &packed_actions,
        &next_state_table,
        &step_cost_table,
        &state_flags,
    );

    let mut winner_index: Option<usize> = None;
    let mut winner_key: Option<(u32, u32, u64, usize)> = None;
    let mut results_json = Vec::with_capacity(evals.len());

    for (idx, ev) in evals.iter().enumerate() {
        let valid = ev.status_valid == 1;
        let call_bits = candidate_call_bits[idx];
        let flat_bits = flat_sequence_bits(candidate_lens[idx], action_bits);
        let two_part_bits = lib_def_bits.saturating_add(call_bits as u128);
        let two_part_saved = signed_bit_diff(flat_bits, two_part_bits);
        if valid {
            let key = (ev.levin_mdl_score, ev.total_exec_cost, call_bits, idx);
            if winner_key.map_or(true, |best| key < best) {
                winner_key = Some(key);
                winner_index = Some(idx);
            }
        }
        results_json.push(format!(
            "{{\"candidate_index\":{},\"valid\":{},\"total_exec_cost\":{},\"levin_mdl_score\":{},\"steps_executed\":{},\"call_site_bits\":{},\"flat_bits\":{},\"two_part_mdl_bits\":{},\"two_part_bits_saved\":{}}}",
            idx,
            valid,
            ev.total_exec_cost,
            ev.levin_mdl_score,
            ev.steps_executed,
            json_escape_string(&call_bits.to_string()),
            json_escape_string(&flat_bits.to_string()),
            json_escape_string(&two_part_bits.to_string()),
            json_escape_string(&two_part_saved.to_string())
        ));
    }

    let winner_str = match winner_index {
        Some(i) => i.to_string(),
        None => "null".to_string(),
    };

    Ok(format!(
        "{{\"ok\":true{},\"action_bits\":{},\"library_definition_bits\":{},\"winner_index\":{},\"results\":[{}]}}",
        format_id_field(id_opt),
        action_bits,
        json_escape_string(&lib_def_bits.to_string()),
        winner_str,
        results_json.join(",")
    ))
}

fn parse_term_expr(val: &JsonValue, remaining_nodes: &mut usize) -> Result<TermExpr, String> {
    if *remaining_nodes == 0 {
        return Err("expression exceeds MAX_EXPR_NODES".to_string());
    }
    *remaining_nodes -= 1;
    let obj = val.as_object()?;
    let kind = get_required(obj, "kind")?.as_str()?;
    match kind {
        "var" => {
            let idx = get_required(obj, "index")?.as_u32()?;
            if idx > 2 {
                return Err("var index must be in 0..=2".to_string());
            }
            Ok(TermExpr::Var(idx as u8))
        }
        "const" => {
            let c = get_required(obj, "value")?.as_i32()?;
            Ok(TermExpr::Const(c))
        }
        "neg" => {
            let inner = parse_term_expr(get_required(obj, "inner")?, remaining_nodes)?;
            Ok(TermExpr::Neg(Box::new(inner)))
        }
        "shl1" => {
            let inner = parse_term_expr(get_required(obj, "inner")?, remaining_nodes)?;
            Ok(TermExpr::Shl1(Box::new(inner)))
        }
        "add" => {
            let left = parse_term_expr(get_required(obj, "left")?, remaining_nodes)?;
            let right = parse_term_expr(get_required(obj, "right")?, remaining_nodes)?;
            Ok(TermExpr::Add(Box::new(left), Box::new(right)))
        }
        "mul" => {
            let left = parse_term_expr(get_required(obj, "left")?, remaining_nodes)?;
            let right = parse_term_expr(get_required(obj, "right")?, remaining_nodes)?;
            Ok(TermExpr::Mul(Box::new(left), Box::new(right)))
        }
        _ => Err(format!("unknown term expr kind: {kind}")),
    }
}

fn serialize_term_expr(expr: &TermExpr) -> String {
    match expr {
        TermExpr::Var(i) => format!("{{\"kind\":\"var\",\"index\":{i}}}"),
        TermExpr::Const(c) => format!("{{\"kind\":\"const\",\"value\":{c}}}"),
        TermExpr::Neg(a) => format!("{{\"kind\":\"neg\",\"inner\":{}}}", serialize_term_expr(a)),
        TermExpr::Shl1(a) => format!("{{\"kind\":\"shl1\",\"inner\":{}}}", serialize_term_expr(a)),
        TermExpr::Add(a, b) => format!(
            "{{\"kind\":\"add\",\"left\":{},\"right\":{}}}",
            serialize_term_expr(a),
            serialize_term_expr(b)
        ),
        TermExpr::Mul(a, b) => format!(
            "{{\"kind\":\"mul\",\"left\":{},\"right\":{}}}",
            serialize_term_expr(a),
            serialize_term_expr(b)
        ),
    }
}

fn handle_egraph_simplify(
    id_opt: Option<&JsonValue>,
    obj: &BTreeMap<String, JsonValue>,
) -> Result<String, String> {
    let mut budget = MAX_EXPR_NODES;
    let orig = parse_term_expr(get_required(obj, "expr")?, &mut budget)?;
    let max_iters = match obj.get("max_iterations") {
        Some(v) => {
            let n = v.as_usize()?;
            if n == 0 || n > MAX_EGRAPH_ITERS {
                return Err(format!("max_iterations must lie in 1..={MAX_EGRAPH_ITERS}"));
            }
            n
        }
        None => 8,
    };

    let candidate_axioms = [
        RewriteAxiom::AddZero,
        RewriteAxiom::MulOne,
        RewriteAxiom::MulZero,
        RewriteAxiom::DoubleNeg,
        RewriteAxiom::AddSelfToShl1,
        RewriteAxiom::MulTwoToShl1,
        RewriteAxiom::FactorDist,
        RewriteAxiom::CancelNeg,
    ];
    let mut sound_axioms = Vec::with_capacity(candidate_axioms.len());
    for axiom in candidate_axioms {
        if audit_rewrite_axiom_soundness(axiom) {
            sound_axioms.push(axiom);
        }
    }

    let original_cost = orig.exec_cost();
    let mut eg = IntEGraph::new();
    let root = eg.add_expr(&orig);
    let merges = eg.saturate(&sound_axioms, max_iters);
    let (simplified, simplified_cost) = eg.extract_min_cost(root);
    let verified = verify_term_equivalence(&orig, &simplified);
    if !verified {
        return Err("egraph equivalence verification failed".to_string());
    }

    Ok(format!(
        "{{\"ok\":true{},\"original_cost\":{},\"simplified_cost\":{},\"merges\":{},\"verified_equivalent\":true,\"simplified\":{}}}",
        format_id_field(id_opt),
        original_cost,
        simplified_cost,
        merges,
        serialize_term_expr(&simplified)
    ))
}

fn handle_request_line(line: &str) -> String {
    if line.len() > MAX_LINE_BYTES {
        return error_response(None, "line_too_large", "request line exceeds MAX_LINE_BYTES");
    }
    let mut parser = JsonParser::new(line);
    let root = match parser.parse_root() {
        Ok(v) => v,
        Err(msg) => return error_response(None, "invalid_json", &msg),
    };
    let obj = match root.as_object() {
        Ok(m) => m,
        Err(msg) => return error_response(None, "invalid_request", &msg),
    };
    let id_opt = obj.get("id");
    let op = match obj.get("op").and_then(|v| v.as_str().ok()) {
        Some(op) => op,
        None => return error_response(id_opt, "missing_op", "field 'op' must be a string"),
    };

    let result = match op {
        "ping" => Ok(handle_ping(id_opt)),
        "solve_dijkstra" => handle_solve_dijkstra(id_opt, obj),
        "evaluate_specialist_mdl" => handle_evaluate_specialist_mdl(id_opt, obj),
        "egraph_simplify" => handle_egraph_simplify(id_opt, obj),
        _ => Err(format!("unknown operation '{op}'")),
    };

    match result {
        Ok(resp) => resp,
        Err(msg) => error_response(id_opt, "operation_error", &msg),
    }
}

fn read_bounded_line<R: BufRead>(reader: &mut R, limit: usize) -> io::Result<Option<Result<String, &'static str>>> {
    let mut buf: Vec<u8> = Vec::new();
    let mut exceeded = false;
    loop {
        let available = reader.fill_buf()?;
        if available.is_empty() {
            if buf.is_empty() && !exceeded {
                return Ok(None);
            }
            break;
        }
        if let Some(nl_idx) = available.iter().position(|&b| b == b'\n') {
            let chunk = &available[..nl_idx];
            if !exceeded && buf.len().saturating_add(chunk.len()) <= limit {
                buf.extend_from_slice(chunk);
            } else {
                exceeded = true;
            }
            reader.consume(nl_idx + 1);
            break;
        }
        if !exceeded && buf.len().saturating_add(available.len()) <= limit {
            buf.extend_from_slice(available);
        } else {
            exceeded = true;
        }
        let consumed = available.len();
        reader.consume(consumed);
    }
    if exceeded {
        return Ok(Some(Err("request line exceeds MAX_LINE_BYTES")));
    }
    while matches!(buf.last(), Some(b'\r')) {
        buf.pop();
    }
    match String::from_utf8(buf) {
        Ok(s) => Ok(Some(Ok(s))),
        Err(_) => Ok(Some(Err("request line is not valid UTF-8"))),
    }
}

fn main() {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = stdin.lock();
    let mut writer = stdout.lock();

    while let Ok(Some(line_res)) = read_bounded_line(&mut reader, MAX_LINE_BYTES) {
        let response = match line_res {
            Ok(line) => {
                if line.trim().is_empty() {
                    continue;
                }
                handle_request_line(&line)
            }
            Err(msg) => error_response(None, "line_error", msg),
        };
        if writeln!(writer, "{response}").is_err() {
            break;
        }
        if writer.flush().is_err() {
            break;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use cluesurf_link::specializer::{ProceduralBlockWorld, STATE_GOAL_BIT, STATE_VIABLE_BIT};
    use cluesurf_link::ProblemGraph;

    #[test]
    fn test_ping_response() {
        let resp = handle_request_line("{\"id\":7,\"op\":\"ping\"}");
        let parsed = JsonParser::new(&resp).parse_root().expect("valid json");
        let obj = parsed.as_object().expect("object");
        assert_eq!(obj.get("ok"), Some(&JsonValue::Bool(true)));
        assert_eq!(obj.get("id"), Some(&JsonValue::Int(7)));
        assert_eq!(obj.get("protocol_version"), Some(&JsonValue::Int(1)));
        let caps = obj.get("capabilities").unwrap().as_array().unwrap();
        assert_eq!(caps.len(), 3);
    }

    #[test]
    fn test_malformed_and_float_and_bounds_rejection() {
        let bad_cases = [
            "{broken",
            "{\"op\":\"ping\"} trailing",
            "{\"op\":\"solve_dijkstra\",\"node_count\":3.5}",
            "{\"op\":\"solve_dijkstra\",\"node_count\":0,\"start\":0,\"goals\":[0],\"edges\":[],\"max_expansions\":10}",
            "{\"op\":\"solve_dijkstra\",\"node_count\":999999,\"start\":0,\"goals\":[0],\"edges\":[],\"max_expansions\":10}",
            "{\"op\":\"solve_dijkstra\",\"node_count\":2,\"start\":5,\"goals\":[1],\"edges\":[],\"max_expansions\":10}",
            "{\"op\":\"unknown_op\"}",
        ];
        for req in bad_cases {
            let resp = handle_request_line(req);
            let parsed = JsonParser::new(&resp).parse_root().expect("error json");
            let obj = parsed.as_object().expect("obj");
            assert_eq!(obj.get("ok"), Some(&JsonValue::Bool(false)), "failed on {req}");
        }
    }

    #[test]
    fn test_dijkstra_parity_with_problem_graph_and_specializer() {
        // Build a weighted graph with a zero-cost edge, a trap node, and a shorter weighted detour
        let req = r#"{"id":1,"op":"solve_dijkstra","node_count":5,"start":0,"goals":[4],"viable_mask":[1,1,1,0,1],"edges":[[0,10,1,2],[0,11,2,10],[0,12,3,1],[1,20,2,3],[2,30,4,4],[3,40,4,1]],"max_expansions":100}"#;
        let resp = handle_request_line(req);
        let parsed = JsonParser::new(&resp).parse_root().expect("valid json");
        let obj = parsed.as_object().unwrap();
        assert_eq!(obj.get("ok"), Some(&JsonValue::Bool(true)));
        assert_eq!(obj.get("solved"), Some(&JsonValue::Bool(true)));
        assert_eq!(obj.get("total_cost"), Some(&JsonValue::Str("9".to_string())));
        let acts: Vec<u32> = obj
            .get("actions")
            .unwrap()
            .as_array()
            .unwrap()
            .iter()
            .map(|v| v.as_u32().unwrap())
            .collect();
        assert_eq!(acts, vec![10, 20, 30]);

        // Cross-check against cluesurf_link::ProblemGraph
        let mut pg = ProblemGraph::new(5);
        pg.add_edge(0, 1, "10", 2);
        pg.add_edge(0, 2, "11", 10);
        pg.add_edge(1, 2, "20", 3);
        pg.add_edge(2, 4, "30", 4);
        pg.finalize();
        let pg_out = pg.astar_search(0, 4, |_| 0);
        assert!(pg_out.found);
        assert_eq!(pg_out.total_cost, 9);

        // Cross-check against cluesurf_link::specializer::ProceduralBlockWorld
        let world = ProceduralBlockWorld::new(3, 4, true);
        let (spec_sol, _) = world.solve_object_level(10_000);
        let (spec_plan, spec_cost) = spec_sol.expect("solvable");
        let mut edges_json = Vec::new();
        for s in 0..world.num_states {
            for a in 0..world.num_actions {
                let idx = (s as usize) * (world.num_actions as usize) + (a as usize);
                let nxt = world.next_state_table[idx];
                let cost = world.step_cost_table[idx];
                if nxt < world.num_states && cost < INF_U32 {
                    edges_json.push(format!("[{s},{a},{nxt},{cost}]"));
                }
            }
        }
        let viable_json: Vec<String> = world
            .state_flags
            .iter()
            .map(|f| if (f & STATE_VIABLE_BIT) != 0 { "1" } else { "0" }.to_string())
            .collect();
        let goals_json: Vec<String> = world
            .state_flags
            .iter()
            .enumerate()
            .filter_map(|(i, f)| {
                if (f & STATE_GOAL_BIT) != 0 {
                    Some(i.to_string())
                } else {
                    None
                }
            })
            .collect();
        let world_req = format!(
            "{{\"op\":\"solve_dijkstra\",\"node_count\":{},\"start\":{},\"goals\":[{}],\"viable_mask\":[{}],\"edges\":[{}],\"max_expansions\":10000}}",
            world.num_states,
            world.initial_state,
            goals_json.join(","),
            viable_json.join(","),
            edges_json.join(",")
        );
        let world_resp = handle_request_line(&world_req);
        let world_parsed = JsonParser::new(&world_resp).parse_root().unwrap();
        let wobj = world_parsed.as_object().unwrap();
        assert_eq!(wobj.get("solved"), Some(&JsonValue::Bool(true)));
        assert_eq!(
            wobj.get("total_cost"),
            Some(&JsonValue::Str(spec_cost.to_string()))
        );
        let bridge_plan: Vec<u32> = wobj
            .get("actions")
            .unwrap()
            .as_array()
            .unwrap()
            .iter()
            .map(|v| v.as_u32().unwrap())
            .collect();
        assert_eq!(bridge_plan, spec_plan);
    }

    #[test]
    fn test_evaluate_specialist_mdl_and_egraph() {
        let world = ProceduralBlockWorld::new(3, 3, true);
        let next_str: Vec<String> = world
            .next_state_table
            .iter()
            .map(|v| if *v == INF_U32 { "-1".to_string() } else { v.to_string() })
            .collect();
        let cost_str: Vec<String> = world
            .step_cost_table
            .iter()
            .map(|v| if *v == INF_U32 { "-1".to_string() } else { v.to_string() })
            .collect();
        let flags_str: Vec<String> = world.state_flags.iter().map(|v| v.to_string()).collect();
        let req = format!(
            "{{\"op\":\"evaluate_specialist_mdl\",\"num_states\":{},\"num_actions\":{},\"initial_state\":0,\"max_dl_bits\":200,\"mdl_weight\":2,\"max_exec_steps\":64,\"next_state_table\":[{}],\"step_cost_table\":[{}],\"state_flags\":[{}],\"library\":[[0,1,2]],\"candidates\":[{{\"actions\":[3],\"call_site_bits\":4}},{{\"actions\":[0,1,2,0,1,2,0,1,2],\"call_site_bits\":10}},{{\"actions\":[0,1,2,0,1,2,0,1,2],\"call_site_bits\":36}}]}}",
            world.num_states,
            world.num_actions,
            next_str.join(","),
            cost_str.join(","),
            flags_str.join(",")
        );
        let resp = handle_request_line(&req);
        let parsed = JsonParser::new(&resp).parse_root().unwrap();
        let obj = parsed.as_object().unwrap();
        assert_eq!(obj.get("ok"), Some(&JsonValue::Bool(true)));
        assert_eq!(obj.get("winner_index"), Some(&JsonValue::Int(1)));
        let results = obj.get("results").unwrap().as_array().unwrap();
        assert_eq!(
            results[0].as_object().unwrap().get("valid"),
            Some(&JsonValue::Bool(false))
        );
        assert_eq!(
            results[1].as_object().unwrap().get("valid"),
            Some(&JsonValue::Bool(true))
        );

        // E-Graph simplification: (x * 2) + 0 -> shl1(x)
        let eg_req = r#"{"op":"egraph_simplify","expr":{"kind":"add","left":{"kind":"mul","left":{"kind":"var","index":0},"right":{"kind":"const","value":2}},"right":{"kind":"const","value":0}},"max_iterations":8}"#;
        let eg_resp = handle_request_line(eg_req);
        let eg_parsed = JsonParser::new(&eg_resp).parse_root().unwrap();
        let eg_obj = eg_parsed.as_object().unwrap();
        assert_eq!(eg_obj.get("ok"), Some(&JsonValue::Bool(true)));
        assert_eq!(
            eg_obj.get("verified_equivalent"),
            Some(&JsonValue::Bool(true))
        );
        let orig_cost = eg_obj.get("original_cost").unwrap().as_u32().unwrap();
        let simp_cost = eg_obj.get("simplified_cost").unwrap().as_u32().unwrap();
        assert!(simp_cost < orig_cost);
    }

    #[test]
    fn test_budget_constrained_dijkstra_and_mdl_guards() {
        // 1. Both universal and problem_graph modes must enforce max_expansions and max_memory_states strictly
        for mode in ["universal", "problem_graph"] {
            let exp_req = format!(
                "{{\"op\":\"solve_dijkstra\",\"node_count\":5,\"start\":0,\"goals\":[4,4],\"edges\":[[0,1,1,1],[1,2,2,1],[2,3,3,1],[3,4,4,1]],\"max_expansions\":2,\"engine_mode\":\"{mode}\"}}"
            );
            let exp_resp = handle_request_line(&exp_req);
            let exp_parsed = JsonParser::new(&exp_resp).parse_root().unwrap();
            let exp_obj = exp_parsed.as_object().unwrap();
            assert_eq!(exp_obj.get("ok"), Some(&JsonValue::Bool(true)));
            assert_eq!(exp_obj.get("solved"), Some(&JsonValue::Bool(false)));
            assert_eq!(
                exp_obj.get("status"),
                Some(&JsonValue::Str("expansion_budget_exhausted".to_string()))
            );
            assert_eq!(exp_obj.get("expansions"), Some(&JsonValue::Int(2)));

            let mem_req = format!(
                "{{\"op\":\"solve_dijkstra\",\"node_count\":5,\"start\":0,\"goals\":[4],\"edges\":[[0,1,1,10],[0,2,2,1],[0,3,3,1],[1,4,4,10],[2,5,4,1]],\"max_expansions\":50,\"max_memory_states\":3,\"engine_mode\":\"{mode}\"}}"
            );
            let mem_resp = handle_request_line(&mem_req);
            let mem_parsed = JsonParser::new(&mem_resp).parse_root().unwrap();
            let mem_obj = mem_parsed.as_object().unwrap();
            assert_eq!(mem_obj.get("ok"), Some(&JsonValue::Bool(true)));
            assert_eq!(mem_obj.get("solved"), Some(&JsonValue::Bool(false)));
            assert_eq!(
                mem_obj.get("status"),
                Some(&JsonValue::Str("memory_budget_exhausted".to_string()))
            );
            assert_eq!(mem_obj.get("peak_memory_states"), Some(&JsonValue::Int(3)));
        }

        // 2. Non-boolean 'disabled' must fail closed
        let bad_disabled = r#"{"op":"evaluate_specialist_mdl","num_states":2,"num_actions":1,"initial_state":0,"max_dl_bits":100,"mdl_weight":1,"max_exec_steps":4,"next_state_table":[1,1],"step_cost_table":[1,1],"state_flags":[1,3],"library":[],"candidates":[{"actions":[0],"call_site_bits":4,"disabled":"yes"}]}"#;
        let bad_resp = handle_request_line(bad_disabled);
        let bad_parsed = JsonParser::new(&bad_resp).parse_root().unwrap();
        assert_eq!(
            bad_parsed.as_object().unwrap().get("ok"),
            Some(&JsonValue::Bool(false))
        );

        // 3. call_site_bits > u32::MAX when max_dl_bits == u32::MAX and mdl_weight == 0 MUST be rejected
        let overflow_dl = r#"{"op":"evaluate_specialist_mdl","num_states":2,"num_actions":1,"initial_state":0,"max_dl_bits":4294967295,"mdl_weight":0,"max_exec_steps":4,"next_state_table":[1,1],"step_cost_table":[1,1],"state_flags":[1,3],"library":[],"candidates":[{"actions":[0],"call_site_bits":5000000000}]}"#;
        let ov_resp = handle_request_line(overflow_dl);
        let ov_parsed = JsonParser::new(&ov_resp).parse_root().unwrap();
        let ov_obj = ov_parsed.as_object().unwrap();
        assert_eq!(ov_obj.get("ok"), Some(&JsonValue::Bool(true)));
        assert_eq!(ov_obj.get("winner_index"), Some(&JsonValue::Null));
        let ov_res = ov_obj.get("results").unwrap().as_array().unwrap();
        assert_eq!(
            ov_res[0].as_object().unwrap().get("valid"),
            Some(&JsonValue::Bool(false))
        );
    }
}
