//! Zero-dependency deterministic Rust primitives for `@cluesurf/link`:
//! - `ProblemGraph` with deterministic A* and bidirectional shortest-path search
//! - `ReversibleTernaryEmbedding` realizing `U_R(x, y) = (x, (y + R(x)) mod 3)` with `U_R^3 = I`
//! - `CegarSplitter` performing failure-driven state abstraction refinement with guaranteed termination
//! - `shaders`: production WebGPU WGSL compute shaders over integer semilattices
//! - `engine`: lock-free multi-threaded CPU mirror, tropical `L_inf` potentials, `Pow(S)` belief bitsets, and `LinkEvolutionEngine`

pub mod engine;
pub mod shaders;

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, VecDeque};

/// Directed weighted edge in a discrete problem space.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edge {
    pub to: usize,
    pub action: String,
    pub cost: u64,
}

/// Deterministic search outcome.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SearchOutcome {
    pub found: bool,
    pub states: Vec<usize>,
    pub actions: Vec<String>,
    pub total_cost: u64,
    pub states_expanded: usize,
}

#[derive(Clone, Eq, PartialEq)]
struct HeapNode {
    f_score: u64,
    state: usize,
}

impl Ord for HeapNode {
    fn cmp(&self, other: &Self) -> Ordering {
        // Reverse ordering for min-heap with deterministic tie-breaking by state id
        other
            .f_score
            .cmp(&self.f_score)
            .then_with(|| other.state.cmp(&self.state))
    }
}

impl PartialOrd for HeapNode {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Directed weighted problem graph with deterministic forward and reverse adjacency lists.
#[derive(Clone, Debug, Default)]
pub struct ProblemGraph {
    num_states: usize,
    forward: Vec<Vec<Edge>>,
    backward: Vec<Vec<(usize, String, u64)>>,
}

impl ProblemGraph {
    pub fn new(num_states: usize) -> Self {
        Self {
            num_states,
            forward: vec![Vec::new(); num_states],
            backward: vec![Vec::new(); num_states],
        }
    }

    pub fn add_edge(&mut self, from: usize, to: usize, action: impl Into<String>, cost: u64) {
        assert!(from < self.num_states && to < self.num_states, "state out of bounds");
        let act = action.into();
        self.forward[from].push(Edge {
            to,
            action: act.clone(),
            cost,
        });
        self.forward[from].sort_by(|a, b| a.action.cmp(&b.action).then(a.to.cmp(&b.to)));
        self.backward[to].push((from, act, cost));
        self.backward[to].sort_by(|a, b| a.1.cmp(&b.1).then(a.0.cmp(&b.0)));
    }

    pub fn num_states(&self) -> usize {
        self.num_states
    }

    /// Deterministic A* search with admissible heuristic `h`.
    pub fn astar_search<H>(&self, start: usize, goal: usize, heuristic: H) -> SearchOutcome
    where
        H: Fn(usize) -> u64,
    {
        let mut heap = BinaryHeap::new();
        let mut g_score = vec![u64::MAX; self.num_states];
        let mut closed = vec![false; self.num_states];
        let mut parent: Vec<Option<(usize, String, u64)>> = vec![None; self.num_states];

        g_score[start] = 0;
        heap.push(HeapNode {
            f_score: heuristic(start),
            state: start,
        });
        let mut states_expanded = 0usize;

        while let Some(node) = heap.pop() {
            let cur = node.state;
            if closed[cur] {
                continue;
            }
            if cur == goal {
                let mut states = vec![goal];
                let mut actions = Vec::new();
                let mut u = goal;
                while let Some((prev, act, _)) = &parent[u] {
                    actions.push(act.clone());
                    u = *prev;
                    states.push(u);
                }
                states.reverse();
                actions.reverse();
                return SearchOutcome {
                    found: true,
                    states,
                    actions,
                    total_cost: g_score[goal],
                    states_expanded,
                };
            }
            closed[cur] = true;
            states_expanded += 1;

            for edge in &self.forward[cur] {
                if closed[edge.to] {
                    continue;
                }
                let next_g = g_score[cur].saturating_add(edge.cost);
                if next_g < g_score[edge.to] {
                    g_score[edge.to] = next_g;
                    parent[edge.to] = Some((cur, edge.action.clone(), edge.cost));
                    heap.push(HeapNode {
                        f_score: next_g.saturating_add(heuristic(edge.to)),
                        state: edge.to,
                    });
                }
            }
        }

        SearchOutcome {
            found: false,
            states: Vec::new(),
            actions: Vec::new(),
            total_cost: u64::MAX,
            states_expanded,
        }
    }

    /// Deterministic bidirectional BFS returning shortest hop path and expansion count.
    pub fn bidirectional_search(&self, start: usize, goal: usize) -> SearchOutcome {
        if start == goal {
            return SearchOutcome {
                found: true,
                states: vec![start],
                actions: Vec::new(),
                total_cost: 0,
                states_expanded: 0,
            };
        }

        let mut fwd_visited = vec![false; self.num_states];
        let mut bwd_visited = vec![false; self.num_states];
        let mut fwd_parent: Vec<Option<(usize, String, u64)>> = vec![None; self.num_states];
        let mut bwd_child: Vec<Option<(usize, String, u64)>> = vec![None; self.num_states];

        let mut fwd_q = VecDeque::new();
        let mut bwd_q = VecDeque::new();
        fwd_visited[start] = true;
        bwd_visited[goal] = true;
        fwd_q.push_back(start);
        bwd_q.push_back(goal);
        let mut states_expanded = 0usize;

        let assemble = |meet: usize,
                        fwd_parent: &[Option<(usize, String, u64)>],
                        bwd_child: &[Option<(usize, String, u64)>],
                        expanded: usize|
         -> SearchOutcome {
            let mut left_states = vec![meet];
            let mut left_actions = Vec::new();
            let mut total_cost = 0u64;
            let mut u = meet;
            while let Some((prev, act, cost)) = &fwd_parent[u] {
                left_actions.push(act.clone());
                total_cost += *cost;
                u = *prev;
                left_states.push(u);
            }
            left_states.reverse();
            left_actions.reverse();

            let mut v = meet;
            while let Some((next, act, cost)) = &bwd_child[v] {
                left_actions.push(act.clone());
                total_cost += *cost;
                v = *next;
                left_states.push(v);
            }

            SearchOutcome {
                found: true,
                states: left_states,
                actions: left_actions,
                total_cost,
                states_expanded: expanded,
            }
        };

        while !fwd_q.is_empty() && !bwd_q.is_empty() {
            let fwd_level = fwd_q.len();
            for _ in 0..fwd_level {
                if let Some(cur) = fwd_q.pop_front() {
                    states_expanded += 1;
                    for edge in &self.forward[cur] {
                        if fwd_visited[edge.to] {
                            continue;
                        }
                        fwd_visited[edge.to] = true;
                        fwd_parent[edge.to] = Some((cur, edge.action.clone(), edge.cost));
                        if bwd_visited[edge.to] {
                            return assemble(edge.to, &fwd_parent, &bwd_child, states_expanded);
                        }
                        fwd_q.push_back(edge.to);
                    }
                }
            }

            let bwd_level = bwd_q.len();
            for _ in 0..bwd_level {
                if let Some(cur) = bwd_q.pop_front() {
                    states_expanded += 1;
                    for (prev, act, cost) in &self.backward[cur] {
                        if bwd_visited[*prev] {
                            continue;
                        }
                        bwd_visited[*prev] = true;
                        bwd_child[*prev] = Some((cur, act.clone(), *cost));
                        if fwd_visited[*prev] {
                            return assemble(*prev, &fwd_parent, &bwd_child, states_expanded);
                        }
                        bwd_q.push_back(*prev);
                    }
                }
            }
        }

        SearchOutcome {
            found: false,
            states: Vec::new(),
            actions: Vec::new(),
            total_cost: u64::MAX,
            states_expanded,
        }
    }
}

/// Exact order-3 reversible ternary associative embedding `U_R(x, y) = (x, (y + R(x)) mod 3)`
/// supporting arbitrary (including strictly non-injective many-to-one) retrieval tables `R`.
#[derive(Clone, Debug)]
pub struct ReversibleTernaryEmbedding {
    retrieval_table: Vec<Vec<u8>>,
    target_dim: usize,
}

impl ReversibleTernaryEmbedding {
    pub fn new(retrieval_table: Vec<Vec<u8>>, target_dim: usize) -> Self {
        for row in &retrieval_table {
            assert_eq!(row.len(), target_dim, "retrieval output dimension mismatch");
            for &v in row {
                assert!(v < 3, "trit values must lie in {{0, 1, 2}}");
            }
        }
        Self {
            retrieval_table,
            target_dim,
        }
    }

    pub fn forward(&self, x_idx: usize, y: &[u8]) -> (usize, Vec<u8>) {
        assert_eq!(y.len(), self.target_dim);
        let r = &self.retrieval_table[x_idx];
        let y_next = y
            .iter()
            .zip(r.iter())
            .map(|(&yi, &ri)| (yi + ri) % 3)
            .collect();
        (x_idx, y_next)
    }

    pub fn inverse(&self, x_idx: usize, y: &[u8]) -> (usize, Vec<u8>) {
        assert_eq!(y.len(), self.target_dim);
        let r = &self.retrieval_table[x_idx];
        let y_prev = y
            .iter()
            .zip(r.iter())
            .map(|(&yi, &ri)| (yi + (3 - ri)) % 3)
            .collect();
        (x_idx, y_prev)
    }

    pub fn apply_power(&self, x_idx: usize, y: &[u8], power: usize) -> (usize, Vec<u8>) {
        let mut cur_x = x_idx;
        let mut cur_y = y.to_vec();
        for _ in 0..power {
            let (nx, ny) = self.forward(cur_x, &cur_y);
            cur_x = nx;
            cur_y = ny;
        }
        (cur_x, cur_y)
    }
}

/// Deterministic failure-driven CEGAR state abstraction splitter over finite observations.
#[derive(Clone, Debug)]
pub struct CegarSplitter {
    base_channel: usize,
    predicates: Vec<(usize, i32)>,
}

/// Observed concrete transition between raw integer feature vectors.
#[derive(Clone, Debug)]
pub struct FeatureTransition {
    pub before: Vec<i32>,
    pub action: usize,
    pub after: Vec<i32>,
}

impl CegarSplitter {
    pub fn new(base_channel: usize) -> Self {
        Self {
            base_channel,
            predicates: Vec::new(),
        }
    }

    pub fn abstract_class(&self, obs: &[i32]) -> Vec<i32> {
        let mut key = Vec::with_capacity(1 + self.predicates.len());
        key.push(obs[self.base_channel]);
        for &(ch, val) in &self.predicates {
            key.push(if obs[ch] == val { 1 } else { 0 });
        }
        key
    }

    pub fn class_count(&self, transitions: &[FeatureTransition]) -> usize {
        let mut classes = BTreeSet::new();
        for tr in transitions {
            classes.insert(self.abstract_class(&tr.before));
            classes.insert(self.abstract_class(&tr.after));
        }
        classes.len()
    }

    pub fn contradiction_count(&self, transitions: &[FeatureTransition]) -> usize {
        let mut seen: BTreeMap<(Vec<i32>, usize), Vec<i32>> = BTreeMap::new();
        let mut count = 0usize;
        for tr in transitions {
            let src = self.abstract_class(&tr.before);
            let dst = self.abstract_class(&tr.after);
            let k = (src, tr.action);
            if let Some(prev) = seen.get(&k) {
                if prev != &dst {
                    count += 1;
                }
            } else {
                seen.insert(k, dst);
            }
        }
        count
    }

    /// Runs failure-driven splitting until 0 contradictions remain or budget expires.
    /// Returns `(splits_performed, final_contradictions, class_history)`.
    pub fn refine_until_consistent(
        &mut self,
        transitions: &[FeatureTransition],
        max_splits: usize,
    ) -> (usize, usize, Vec<usize>) {
        let mut history = vec![self.class_count(transitions)];
        let mut splits = 0usize;
        let num_channels = transitions.first().map(|t| t.before.len()).unwrap_or(0);

        while splits < max_splits {
            let cur_contradictions = self.contradiction_count(transitions);
            if cur_contradictions == 0 {
                break;
            }

            let mut candidates = BTreeSet::new();
            for tr in transitions {
                for ch in 0..num_channels {
                    candidates.insert((ch, tr.before[ch]));
                }
            }

            let mut best_cand: Option<(usize, i32)> = None;
            let mut best_rem = cur_contradictions;

            for cand in candidates {
                if self.predicates.contains(&cand) {
                    continue;
                }
                self.predicates.push(cand);
                let rem = self.contradiction_count(transitions);
                self.predicates.pop();
                if rem < best_rem {
                    best_rem = rem;
                    best_cand = Some(cand);
                }
            }

            if let Some(pred) = best_cand {
                self.predicates.push(pred);
                splits += 1;
                history.push(self.class_count(transitions));
            } else {
                break;
            }
        }

        let final_c = self.contradiction_count(transitions);
        (splits, final_c, history)
    }

    pub fn predicates(&self) -> &[(usize, i32)] {
        &self.predicates
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_astar_and_bidirectional_three_distances() {
        // 6-state constrained chain mirroring Lean theorem Link.three_distance_strict_separation
        let mut chain = ProblemGraph::new(6);
        for i in 0..5 {
            chain.add_edge(i, i + 1, format!("step_{i}"), 1);
        }
        let astar = chain.astar_search(0, 5, |s| (5 - s) as u64);
        let bidir = chain.bidirectional_search(0, 5);
        assert!(astar.found);
        assert_eq!(astar.total_cost, 5);
        assert_eq!(astar.actions.len(), 5);
        assert!(bidir.found);
        assert_eq!(bidir.actions.len(), 5);

        // Weighted graph: A* with admissible h=0 (Dijkstra) beats higher-cost direct edge
        let mut weighted = ProblemGraph::new(4);
        weighted.add_edge(0, 3, "expensive", 10);
        weighted.add_edge(0, 1, "e01", 2);
        weighted.add_edge(1, 2, "e12", 2);
        weighted.add_edge(2, 3, "e23", 2);
        let opt = weighted.astar_search(0, 3, |_| 0);
        assert!(opt.found);
        assert_eq!(opt.total_cost, 6);
        assert_eq!(opt.states, vec![0, 1, 2, 3]);
    }

    #[test]
    fn test_reversible_ternary_embedding_order_three_and_bijection() {
        // Strictly many-to-one retrieval table on 9 inputs -> 2 trits
        let table = vec![
            vec![1, 0],
            vec![1, 0],
            vec![2, 1],
            vec![1, 0],
            vec![2, 1],
            vec![0, 2],
            vec![2, 1],
            vec![0, 2],
            vec![0, 2],
        ];
        let embed = ReversibleTernaryEmbedding::new(table, 2);
        let mut images = BTreeSet::new();

        for x in 0..9 {
            for y0 in 0..3u8 {
                for y1 in 0..3u8 {
                    let y = vec![y0, y1];
                    let (fx, fy) = embed.forward(x, &y);
                    images.insert((fx, fy.clone()));
                    let (ix, iy) = embed.inverse(fx, &fy);
                    assert_eq!((ix, iy), (x, y.clone()));
                    let (cx, cy) = embed.apply_power(x, &y, 3);
                    assert_eq!((cx, cy), (x, y));
                }
            }
        }
        assert_eq!(images.len(), 81, "U_R must be a strict bijection over all 9*9=81 joint states");
    }

    #[test]
    fn test_cegar_splitter_converges_and_strictly_refines() {
        // Channel 0 = coarse position, Channel 1 = hidden lock status (0=locked, 1=open)
        // Action 0 tries to cross from pos 1 -> pos 2; fails when lock=0, succeeds when lock=1.
        let transitions = vec![
            FeatureTransition {
                before: vec![1, 0],
                action: 0,
                after: vec![1, 0],
            },
            FeatureTransition {
                before: vec![1, 1],
                action: 0,
                after: vec![2, 1],
            },
            FeatureTransition {
                before: vec![0, 0],
                action: 1,
                after: vec![0, 1],
            },
            FeatureTransition {
                before: vec![0, 1],
                action: 0,
                after: vec![1, 1],
            },
        ];

        let mut splitter = CegarSplitter::new(0);
        assert!(splitter.contradiction_count(&transitions) > 0);
        let (splits, final_c, history) = splitter.refine_until_consistent(&transitions, 10);
        assert!(splits >= 1);
        assert_eq!(final_c, 0);
        assert!(history.last().unwrap() > history.first().unwrap());
        assert_eq!(splitter.predicates()[0].0, 1, "CEGAR must discover hidden channel 1");
    }
}
