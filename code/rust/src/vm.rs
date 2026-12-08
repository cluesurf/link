//! Pure-data 19-opcode Register + Linear-Heap Deterministic Bytecode VM and
//! Semantics-Preserving CFG Optimization Passes for `@cluesurf/link`.
//!
//! Hard invariants:
//! - 100% pure discrete checked `i128` integer arithmetic (`MAX_VM_WORD_BITS = 128`).
//! - Zero floating-point types or literals, zero random numbers, zero wall clocks,
//!   zero external dependencies (`BTreeMap`/`BTreeSet` exclusively for canonical ordering).
//! - Fail-closed structural validation and exact metering over:
//!   `(max_instructions, max_mem_words, max_call_depth, max_description_bits)`,
//!   including metering emitted output actions (`SYS_EMIT_ACTION`) against `max_mem_words`.
//! - Self-hosted BFS and heuristic-guided binary-min-heap A* solvers compiled directly into
//!   `VmProgram` bytecode with dynamic `STATE_TABLE_BASE` and `QUEUE_BASE` computed at runtime
//!   from `SYS_STATE_FEAT(start, 4)` so arbitrary state spaces (including `33x33 = 1,089` states)
//!   never suffer table/queue aliasing.

use std::collections::{BTreeMap, BTreeSet};

/// Fixed register file width (16 signed 128-bit integer registers `r0..r15`).
pub const NUM_VM_REGISTERS: usize = 16;

/// Hard maximum machine word width in bits (checked `i128` arithmetic traps overflow cleanly).
pub const MAX_VM_WORD_BITS: u32 = 128;

/// Base address of the path-reconstruction emit scratch buffer.
pub const VM_EMIT_BUF_BASE: i128 = 0;

/// Default base address of the 4-word-per-state record table (`[status, parent, act, g]`).
pub const VM_STATE_TABLE_BASE: i128 = 512;

/// Fixed word stride per state record in the state table.
pub const VM_STATE_RECORD_STRIDE: i128 = 4;

/// Default minimum state-table capacity before dynamic scaling kicks in (`512 + 1024 * 4 = 4608`).
pub const VM_DEFAULT_MIN_STATE_CAP: i128 = 1024;

/// Default queue/heap base address for graphs with at most `1,024` states.
pub const VM_QUEUE_BASE: i128 = 4608;

/// Priority-key tie-break scale for A* (`key = (g + h) * SCALE + h`, `SCALE = 2^48`).
/// Guarantees exact lexicographic `(f, h)` priority ordering with zero `f`-inversion for all
/// `0 <= h < 2^48` and zero signed `i128` overflow for all `f < 2^78`.
pub const VM_PRIORITY_KEY_SCALE: i128 = 1i128 << 48;

// ---------------------------------------------------------------------------
// 1. Exact Checked 128-Bit Integer & Prefix-Free Elias-Gamma Primitives
// ---------------------------------------------------------------------------

/// Exact mathematical floor division `floor(a / b)` toward `-infinity` over checked `i128`.
/// Returns `None` on division by zero or signed overflow (`i128::MIN / -1`).
#[inline]
pub fn checked_div_floor_i128(a: i128, b: i128) -> Option<i128> {
    if b == 0 {
        return None;
    }
    let q = a.checked_div(b)?;
    let r = a.checked_rem(b)?;
    if r != 0 && ((r < 0) != (b < 0)) {
        q.checked_sub(1)
    } else {
        Some(q)
    }
}

/// Exact non-negative remainder modulo `|b|` in `[0, |b| - 1]` over `i128`.
/// Returns `None` if and only if `b == 0`.
#[inline]
pub fn checked_mod_pos_i128(a: i128, b: i128) -> Option<i128> {
    if b == 0 {
        return None;
    }
    let abs_b = b.unsigned_abs();
    if a >= 0 {
        Some(((a as u128) % abs_b) as i128)
    } else {
        let m = a.unsigned_abs() % abs_b;
        if m == 0 {
            Some(0)
        } else {
            Some((abs_b - m) as i128)
        }
    }
}

/// Exact prefix-free Elias-gamma bit length for positive integer `n >= 1`:
/// `2 * floor(log2(n)) + 1`.
#[inline]
pub const fn elias_gamma_bits_u128(n: u128) -> u64 {
    assert!(n >= 1, "elias_gamma_bits_u128 requires n >= 1");
    let floor_log2 = (127 - n.leading_zeros()) as u64;
    2 * floor_log2 + 1
}

/// Exact prefix-free Elias-gamma bit length for non-negative integer `n >= 0` (encodes `n + 1`).
#[inline]
pub const fn elias_gamma_non_neg_bits(n: u128) -> u64 {
    if n == u128::MAX {
        // n + 1 = 2^128 => floor(log2(2^128)) = 128 => 2 * 128 + 1 = 257
        257
    } else {
        elias_gamma_bits_u128(n + 1)
    }
}

/// Exact prefix-free signed integer bit length: `1` sign bit + Elias-gamma(`|v| + 1`).
#[inline]
pub const fn elias_gamma_signed_bits(v: i128) -> u64 {
    1 + elias_gamma_non_neg_bits(v.unsigned_abs())
}

// ---------------------------------------------------------------------------
// 2. Pure-Data 19-Opcode Bytecode ISA, Validation, Prefix-Free B_dl & VM
// ---------------------------------------------------------------------------

/// The 7 host environment syscalls exposed to VM bytecode programs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum VmSyscall {
    StartState,
    IsGoal,
    NumActions,
    Step,
    Heuristic,
    EmitAction,
    StateFeat,
}

impl VmSyscall {
    /// Fixed argument register arity of each syscall.
    #[inline]
    pub const fn arity(self) -> u8 {
        match self {
            Self::StartState | Self::NumActions => 0,
            Self::IsGoal | Self::Heuristic | Self::EmitAction => 1,
            Self::Step | Self::StateFeat => 2,
        }
    }

    /// Canonical symbolic name matching the TypeScript VM ISA.
    #[inline]
    pub const fn name(self) -> &'static str {
        match self {
            Self::StartState => "SYS_START_STATE",
            Self::IsGoal => "SYS_IS_GOAL",
            Self::NumActions => "SYS_NUM_ACTIONS",
            Self::Step => "SYS_STEP",
            Self::Heuristic => "SYS_HEURISTIC",
            Self::EmitAction => "SYS_EMIT_ACTION",
            Self::StateFeat => "SYS_STATE_FEAT",
        }
    }
}

/// Pure-data 19-opcode register + linear-heap bytecode instruction set.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VmInstruction {
    LoadConst {
        dst: u8,
        value: i128,
    },
    Mov {
        dst: u8,
        src: u8,
    },
    Add {
        dst: u8,
        a: u8,
        b: u8,
    },
    Sub {
        dst: u8,
        a: u8,
        b: u8,
    },
    Mul {
        dst: u8,
        a: u8,
        b: u8,
    },
    DivFloor {
        dst: u8,
        a: u8,
        b: u8,
    },
    ModPos {
        dst: u8,
        a: u8,
        b: u8,
    },
    CmpEq {
        dst: u8,
        a: u8,
        b: u8,
    },
    CmpLt {
        dst: u8,
        a: u8,
        b: u8,
    },
    Jmp {
        target: usize,
    },
    Jz {
        cond: u8,
        target: usize,
    },
    Jnz {
        cond: u8,
        target: usize,
    },
    LoadMem {
        dst: u8,
        addr_reg: u8,
    },
    StoreMem {
        addr_reg: u8,
        src: u8,
    },
    Call {
        target: usize,
    },
    Ret,
    Syscall {
        syscall: VmSyscall,
        dst: u8,
        arg0: Option<u8>,
        arg1: Option<u8>,
    },
    Halt {
        code_reg: Option<u8>,
    },
    Nop,
}

/// Inspectable immutable pure-data bytecode program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VmProgram {
    pub id: String,
    pub code: Vec<VmInstruction>,
    pub pass_history: Vec<String>,
}

impl VmProgram {
    pub fn new(id: impl Into<String>, code: Vec<VmInstruction>, pass_history: Vec<String>) -> Self {
        Self {
            id: id.into(),
            code,
            pass_history,
        }
    }
}

/// Exact discrete resource budget for VM execution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VmBudget {
    pub max_instructions: u64,
    pub max_mem_words: u64,
    pub max_call_depth: u64,
    pub max_description_bits: u64,
}

impl Default for VmBudget {
    fn default() -> Self {
        Self {
            max_instructions: 12_000,
            max_mem_words: 16_384,
            max_call_depth: 32,
            max_description_bits: 8_192,
        }
    }
}

/// Host search environment bridged through the 7 VM syscalls.
pub trait VmHostEnv {
    fn start_state(&self) -> i128;
    fn is_goal(&self, state: i128) -> bool;
    fn num_actions(&self) -> i128;
    fn step(&self, state: i128, action: i128) -> i128;

    fn heuristic(&self, _state: i128) -> i128 {
        0
    }

    fn state_feature(&self, _state: i128, _feat_idx: i128) -> i128 {
        0
    }
}

/// Exact terminal halt classification of a VM run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VmHaltReason {
    Halted,
    OutOfInstructions,
    OutOfMemory,
    StackOverflow,
    ArithmeticOverflow,
    InvalidProgram,
}

/// Full metered execution outcome of a `VmProgram`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VmExecutionResult {
    pub halt_reason: VmHaltReason,
    pub exit_code: i128,
    pub emitted_actions: Vec<i128>,
    pub instructions_executed: u64,
    pub peak_mem_words: u64,
    pub high_water_mem_addr: u64,
    pub peak_call_depth: u64,
    pub env_steps_used: u64,
    pub description_bits: u64,
    pub final_registers: [i128; NUM_VM_REGISTERS],
}

/// Fail-closed structural and description-length validation report.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VmValidationResult {
    pub valid: bool,
    pub errors: Vec<String>,
    pub description_bits: u64,
}

#[inline]
const fn is_valid_reg(r: u8) -> bool {
    (r as usize) < NUM_VM_REGISTERS
}

/// Exact prefix-free `B_dl` bit-length encoding of a `VmProgram`:
/// - Header: `elias_gamma_non_neg_bits(code.len())`
/// - Per instruction:
///   - `5`-bit fixed opcode tag (`2^5 = 32 >= 19` opcodes)
///   - `4`-bit fixed register index per register operand (`2^4 = 16` registers)
///   - Signed Elias-gamma for `LoadConst` immediate
///   - Non-negative Elias-gamma for `Jmp`/`Jz`/`Jnz`/`Call` target PCs
///   - `3`-bit fixed syscall tag (`2^3 = 8 >= 7` syscalls) + `4`-bit register indices
pub fn vm_program_description_bits(program: &VmProgram) -> u64 {
    let mut bits = elias_gamma_non_neg_bits(program.code.len() as u128);
    for inst in &program.code {
        bits = bits.saturating_add(5);
        let extra: u64 = match inst {
            VmInstruction::LoadConst { value, .. } => 4 + elias_gamma_signed_bits(*value),
            VmInstruction::Mov { .. }
            | VmInstruction::LoadMem { .. }
            | VmInstruction::StoreMem { .. } => 8,
            VmInstruction::Add { .. }
            | VmInstruction::Sub { .. }
            | VmInstruction::Mul { .. }
            | VmInstruction::DivFloor { .. }
            | VmInstruction::ModPos { .. }
            | VmInstruction::CmpEq { .. }
            | VmInstruction::CmpLt { .. } => 12,
            VmInstruction::Jmp { target } | VmInstruction::Call { target } => {
                elias_gamma_non_neg_bits(*target as u128)
            }
            VmInstruction::Jz { target, .. } | VmInstruction::Jnz { target, .. } => {
                4 + elias_gamma_non_neg_bits(*target as u128)
            }
            VmInstruction::Syscall { syscall, .. } => 3 + 4 + (syscall.arity() as u64) * 4,
            VmInstruction::Halt { code_reg } => 1 + if code_reg.is_some() { 4 } else { 0 },
            VmInstruction::Ret | VmInstruction::Nop => 0,
        };
        bits = bits.saturating_add(extra);
    }
    bits
}

/// Fail-closed structural, register-bounds, jump-bounds, syscall-arity, and `B_dl` validator.
pub fn validate_vm_program(
    program: &VmProgram,
    max_description_bits: Option<u64>,
) -> VmValidationResult {
    let mut errors = Vec::new();
    if program.id.is_empty() {
        errors.push("Program id must be non-empty".to_string());
    }
    if program.code.is_empty() {
        errors.push("Program code must be non-empty".to_string());
        return VmValidationResult {
            valid: false,
            errors,
            description_bits: 0,
        };
    }

    let code_len = program.code.len();
    for (pc, inst) in program.code.iter().enumerate() {
        match inst {
            VmInstruction::LoadConst { dst, .. } => {
                if !is_valid_reg(*dst) {
                    errors.push(format!("pc={pc}: invalid dst register r{dst}"));
                }
            }
            VmInstruction::Mov { dst, src } => {
                if !is_valid_reg(*dst) || !is_valid_reg(*src) {
                    errors.push(format!("pc={pc}: invalid register on MOV"));
                }
            }
            VmInstruction::Add { dst, a, b }
            | VmInstruction::Sub { dst, a, b }
            | VmInstruction::Mul { dst, a, b }
            | VmInstruction::DivFloor { dst, a, b }
            | VmInstruction::ModPos { dst, a, b }
            | VmInstruction::CmpEq { dst, a, b }
            | VmInstruction::CmpLt { dst, a, b } => {
                if !is_valid_reg(*dst) || !is_valid_reg(*a) || !is_valid_reg(*b) {
                    errors.push(format!("pc={pc}: invalid register on binary op"));
                }
            }
            VmInstruction::Jmp { target } | VmInstruction::Call { target } => {
                if *target >= code_len {
                    errors.push(format!(
                        "pc={pc}: target {target} out of range (code_len={code_len})"
                    ));
                }
            }
            VmInstruction::Jz { cond, target } | VmInstruction::Jnz { cond, target } => {
                if !is_valid_reg(*cond) {
                    errors.push(format!("pc={pc}: invalid cond register r{cond}"));
                }
                if *target >= code_len {
                    errors.push(format!(
                        "pc={pc}: target {target} out of range (code_len={code_len})"
                    ));
                }
            }
            VmInstruction::LoadMem { dst, addr_reg } => {
                if !is_valid_reg(*dst) || !is_valid_reg(*addr_reg) {
                    errors.push(format!("pc={pc}: invalid register on LOAD_MEM"));
                }
            }
            VmInstruction::StoreMem { addr_reg, src } => {
                if !is_valid_reg(*addr_reg) || !is_valid_reg(*src) {
                    errors.push(format!("pc={pc}: invalid register on STORE_MEM"));
                }
            }
            VmInstruction::Syscall {
                syscall,
                dst,
                arg0,
                arg1,
            } => {
                if !is_valid_reg(*dst) {
                    errors.push(format!("pc={pc}: invalid dst register on {}", syscall.name()));
                }
                let arity = syscall.arity();
                if arity >= 1 {
                    match arg0 {
                        Some(r) if is_valid_reg(*r) => {}
                        _ => errors.push(format!(
                            "pc={pc}: missing or invalid arg0 on {}",
                            syscall.name()
                        )),
                    }
                } else if arg0.is_some() {
                    errors.push(format!("pc={pc}: unexpected arg0 on {}", syscall.name()));
                }
                if arity >= 2 {
                    match arg1 {
                        Some(r) if is_valid_reg(*r) => {}
                        _ => errors.push(format!(
                            "pc={pc}: missing or invalid arg1 on {}",
                            syscall.name()
                        )),
                    }
                } else if arg1.is_some() {
                    errors.push(format!("pc={pc}: unexpected arg1 on {}", syscall.name()));
                }
            }
            VmInstruction::Halt { code_reg } => {
                if let Some(r) = code_reg {
                    if !is_valid_reg(*r) {
                        errors.push(format!("pc={pc}: invalid code_reg r{r} on HALT"));
                    }
                }
            }
            VmInstruction::Ret | VmInstruction::Nop => {}
        }
    }

    if !errors.is_empty() {
        return VmValidationResult {
            valid: false,
            errors,
            description_bits: 0,
        };
    }

    let bits = vm_program_description_bits(program);
    if let Some(max_bits) = max_description_bits {
        if bits > max_bits {
            errors.push(format!(
                "Description length {bits} bits exceeds budget {max_bits}"
            ));
            return VmValidationResult {
                valid: false,
                errors,
                description_bits: bits,
            };
        }
    }

    VmValidationResult {
        valid: true,
        errors,
        description_bits: bits,
    }
}

/// Formats one instruction into canonical deterministic assembly text.
pub fn format_vm_instruction(inst: &VmInstruction) -> String {
    match inst {
        VmInstruction::LoadConst { dst, value } => format!("LOAD_CONST r{dst},{value}"),
        VmInstruction::Mov { dst, src } => format!("MOV r{dst},r{src}"),
        VmInstruction::Add { dst, a, b } => format!("ADD r{dst},r{a},r{b}"),
        VmInstruction::Sub { dst, a, b } => format!("SUB r{dst},r{a},r{b}"),
        VmInstruction::Mul { dst, a, b } => format!("MUL r{dst},r{a},r{b}"),
        VmInstruction::DivFloor { dst, a, b } => format!("DIV_FLOOR r{dst},r{a},r{b}"),
        VmInstruction::ModPos { dst, a, b } => format!("MOD_POS r{dst},r{a},r{b}"),
        VmInstruction::CmpEq { dst, a, b } => format!("CMP_EQ r{dst},r{a},r{b}"),
        VmInstruction::CmpLt { dst, a, b } => format!("CMP_LT r{dst},r{a},r{b}"),
        VmInstruction::Jmp { target } => format!("JMP {target}"),
        VmInstruction::Jz { cond, target } => format!("JZ r{cond},{target}"),
        VmInstruction::Jnz { cond, target } => format!("JNZ r{cond},{target}"),
        VmInstruction::LoadMem { dst, addr_reg } => format!("LOAD_MEM r{dst},[r{addr_reg}]"),
        VmInstruction::StoreMem { addr_reg, src } => format!("STORE_MEM [r{addr_reg}],r{src}"),
        VmInstruction::Call { target } => format!("CALL {target}"),
        VmInstruction::Ret => "RET".to_string(),
        VmInstruction::Syscall {
            syscall,
            dst,
            arg0,
            arg1,
        } => match (arg0, arg1) {
            (Some(a0), Some(a1)) => format!("SYSCALL {},r{dst},r{a0},r{a1}", syscall.name()),
            (Some(a0), None) => format!("SYSCALL {},r{dst},r{a0}", syscall.name()),
            _ => format!("SYSCALL {},r{dst}", syscall.name()),
        },
        VmInstruction::Halt { code_reg } => match code_reg {
            Some(r) => format!("HALT r{r}"),
            None => "HALT".to_string(),
        },
        VmInstruction::Nop => "NOP".to_string(),
    }
}

/// Canonical deterministic serialization of an entire `VmProgram`.
pub fn serialize_vm_program_canonical(program: &VmProgram) -> String {
    let mut lines = Vec::with_capacity(program.code.len());
    for (pc, inst) in program.code.iter().enumerate() {
        lines.push(format!("{pc}:{}", format_vm_instruction(inst)));
    }
    lines.join("\n")
}

/// Deterministic, hardware-true 19-opcode register + linear-heap bytecode VM interpreter.
///
/// Enforces fail-closed validation and exact metering over:
/// - `instructions_executed <= budget.max_instructions`
/// - `0 <= addr < budget.max_mem_words` AND `live_heap_words + emitted_words <= budget.max_mem_words`
///   (charging both `STORE_MEM` new slots AND `SYS_EMIT_ACTION` output allocations!)
/// - `call_stack.len() <= budget.max_call_depth`
/// - `description_bits <= budget.max_description_bits`
/// - Checked `i128` arithmetic on `ADD`, `SUB`, `MUL`, `DIV_FLOOR`, `MOD_POS` trapping overflow
///   cleanly with `VmHaltReason::ArithmeticOverflow`.
pub fn execute_vm_program(
    program: &VmProgram,
    env: &dyn VmHostEnv,
    budget: &VmBudget,
) -> VmExecutionResult {
    let mut regs = [0i128; NUM_VM_REGISTERS];

    let validation = validate_vm_program(program, Some(budget.max_description_bits));
    if !validation.valid {
        return VmExecutionResult {
            halt_reason: VmHaltReason::InvalidProgram,
            exit_code: -1,
            emitted_actions: Vec::new(),
            instructions_executed: 0,
            peak_mem_words: 0,
            high_water_mem_addr: 0,
            peak_call_depth: 0,
            env_steps_used: 0,
            description_bits: validation.description_bits,
            final_registers: regs,
        };
    }

    let code = &program.code;
    let code_len = code.len();
    let mut mem: BTreeMap<i128, i128> = BTreeMap::new();
    let mut emitted: Vec<i128> = Vec::new();
    let mut call_stack: Vec<usize> = Vec::new();

    let mut pc: usize = 0;
    let mut instructions_executed: u64 = 0;
    let mut peak_mem_words: u64 = 0;
    let mut high_water_mem_addr: u64 = 0;
    let mut peak_call_depth: u64 = 0;
    let mut env_steps_used: u64 = 0;

    let make_result = |halt_reason: VmHaltReason,
                       exit_code: i128,
                       emitted_actions: Vec<i128>,
                       instructions_executed: u64,
                       peak_mem_words: u64,
                       high_water_mem_addr: u64,
                       peak_call_depth: u64,
                       env_steps_used: u64,
                       final_registers: [i128; NUM_VM_REGISTERS]| VmExecutionResult {
        halt_reason,
        exit_code,
        emitted_actions,
        instructions_executed,
        peak_mem_words,
        high_water_mem_addr,
        peak_call_depth,
        env_steps_used,
        description_bits: validation.description_bits,
        final_registers,
    };

    while pc < code_len {
        if instructions_executed >= budget.max_instructions {
            return make_result(
                VmHaltReason::OutOfInstructions,
                -1,
                emitted,
                instructions_executed,
                peak_mem_words,
                high_water_mem_addr,
                peak_call_depth,
                env_steps_used,
                regs,
            );
        }

        let inst = &code[pc];
        pc += 1;
        instructions_executed += 1;

        match inst {
            VmInstruction::Nop => {}
            VmInstruction::LoadConst { dst, value } => {
                regs[*dst as usize] = *value;
            }
            VmInstruction::Mov { dst, src } => {
                regs[*dst as usize] = regs[*src as usize];
            }
            VmInstruction::Add { dst, a, b } => {
                match regs[*a as usize].checked_add(regs[*b as usize]) {
                    Some(v) => regs[*dst as usize] = v,
                    None => {
                        return make_result(
                            VmHaltReason::ArithmeticOverflow,
                            -1,
                            emitted,
                            instructions_executed,
                            peak_mem_words,
                            high_water_mem_addr,
                            peak_call_depth,
                            env_steps_used,
                            regs,
                        );
                    }
                }
            }
            VmInstruction::Sub { dst, a, b } => {
                match regs[*a as usize].checked_sub(regs[*b as usize]) {
                    Some(v) => regs[*dst as usize] = v,
                    None => {
                        return make_result(
                            VmHaltReason::ArithmeticOverflow,
                            -1,
                            emitted,
                            instructions_executed,
                            peak_mem_words,
                            high_water_mem_addr,
                            peak_call_depth,
                            env_steps_used,
                            regs,
                        );
                    }
                }
            }
            VmInstruction::Mul { dst, a, b } => {
                match regs[*a as usize].checked_mul(regs[*b as usize]) {
                    Some(v) => regs[*dst as usize] = v,
                    None => {
                        return make_result(
                            VmHaltReason::ArithmeticOverflow,
                            -1,
                            emitted,
                            instructions_executed,
                            peak_mem_words,
                            high_water_mem_addr,
                            peak_call_depth,
                            env_steps_used,
                            regs,
                        );
                    }
                }
            }
            VmInstruction::DivFloor { dst, a, b } => {
                let denom = regs[*b as usize];
                if denom == 0 {
                    return make_result(
                        VmHaltReason::InvalidProgram,
                        -1,
                        emitted,
                        instructions_executed,
                        peak_mem_words,
                        high_water_mem_addr,
                        peak_call_depth,
                        env_steps_used,
                        regs,
                    );
                }
                match checked_div_floor_i128(regs[*a as usize], denom) {
                    Some(v) => regs[*dst as usize] = v,
                    None => {
                        return make_result(
                            VmHaltReason::ArithmeticOverflow,
                            -1,
                            emitted,
                            instructions_executed,
                            peak_mem_words,
                            high_water_mem_addr,
                            peak_call_depth,
                            env_steps_used,
                            regs,
                        );
                    }
                }
            }
            VmInstruction::ModPos { dst, a, b } => {
                let denom = regs[*b as usize];
                if denom == 0 {
                    return make_result(
                        VmHaltReason::InvalidProgram,
                        -1,
                        emitted,
                        instructions_executed,
                        peak_mem_words,
                        high_water_mem_addr,
                        peak_call_depth,
                        env_steps_used,
                        regs,
                    );
                }
                match checked_mod_pos_i128(regs[*a as usize], denom) {
                    Some(v) => regs[*dst as usize] = v,
                    None => {
                        return make_result(
                            VmHaltReason::ArithmeticOverflow,
                            -1,
                            emitted,
                            instructions_executed,
                            peak_mem_words,
                            high_water_mem_addr,
                            peak_call_depth,
                            env_steps_used,
                            regs,
                        );
                    }
                }
            }
            VmInstruction::CmpEq { dst, a, b } => {
                regs[*dst as usize] = if regs[*a as usize] == regs[*b as usize] {
                    1
                } else {
                    0
                };
            }
            VmInstruction::CmpLt { dst, a, b } => {
                regs[*dst as usize] = if regs[*a as usize] < regs[*b as usize] {
                    1
                } else {
                    0
                };
            }
            VmInstruction::Jmp { target } => {
                pc = *target;
            }
            VmInstruction::Jz { cond, target } => {
                if regs[*cond as usize] == 0 {
                    pc = *target;
                }
            }
            VmInstruction::Jnz { cond, target } => {
                if regs[*cond as usize] != 0 {
                    pc = *target;
                }
            }
            VmInstruction::LoadMem { dst, addr_reg } => {
                let addr = regs[*addr_reg as usize];
                if addr < 0 || (addr as u128) >= (budget.max_mem_words as u128) {
                    return make_result(
                        VmHaltReason::OutOfMemory,
                        -1,
                        emitted,
                        instructions_executed,
                        peak_mem_words,
                        high_water_mem_addr,
                        peak_call_depth,
                        env_steps_used,
                        regs,
                    );
                }
                let hi = (addr as u64).saturating_add(1);
                if hi > high_water_mem_addr {
                    high_water_mem_addr = hi;
                }
                regs[*dst as usize] = *mem.get(&addr).unwrap_or(&0);
            }
            VmInstruction::StoreMem { addr_reg, src } => {
                let addr = regs[*addr_reg as usize];
                if addr < 0 || (addr as u128) >= (budget.max_mem_words as u128) {
                    return make_result(
                        VmHaltReason::OutOfMemory,
                        -1,
                        emitted,
                        instructions_executed,
                        peak_mem_words,
                        high_water_mem_addr,
                        peak_call_depth,
                        env_steps_used,
                        regs,
                    );
                }
                if !mem.contains_key(&addr) {
                    let next_live = (mem.len() as u64)
                        .saturating_add(emitted.len() as u64)
                        .saturating_add(1);
                    if next_live > budget.max_mem_words {
                        return make_result(
                            VmHaltReason::OutOfMemory,
                            -1,
                            emitted,
                            instructions_executed,
                            peak_mem_words,
                            high_water_mem_addr,
                            peak_call_depth,
                            env_steps_used,
                            regs,
                        );
                    }
                    if next_live > peak_mem_words {
                        peak_mem_words = next_live;
                    }
                }
                let hi = (addr as u64).saturating_add(1);
                if hi > high_water_mem_addr {
                    high_water_mem_addr = hi;
                }
                mem.insert(addr, regs[*src as usize]);
            }
            VmInstruction::Call { target } => {
                if (call_stack.len() as u64) >= budget.max_call_depth {
                    return make_result(
                        VmHaltReason::StackOverflow,
                        -1,
                        emitted,
                        instructions_executed,
                        peak_mem_words,
                        high_water_mem_addr,
                        peak_call_depth,
                        env_steps_used,
                        regs,
                    );
                }
                call_stack.push(pc);
                let depth = call_stack.len() as u64;
                if depth > peak_call_depth {
                    peak_call_depth = depth;
                }
                pc = *target;
            }
            VmInstruction::Ret => match call_stack.pop() {
                Some(ret_pc) => pc = ret_pc,
                None => {
                    return make_result(
                        VmHaltReason::InvalidProgram,
                        -1,
                        emitted,
                        instructions_executed,
                        peak_mem_words,
                        high_water_mem_addr,
                        peak_call_depth,
                        env_steps_used,
                        regs,
                    );
                }
            },
            VmInstruction::Syscall {
                syscall,
                dst,
                arg0,
                arg1,
            } => match syscall {
                VmSyscall::StartState => {
                    regs[*dst as usize] = env.start_state();
                }
                VmSyscall::IsGoal => {
                    let s = regs[arg0.expect("validated arg0") as usize];
                    regs[*dst as usize] = if env.is_goal(s) { 1 } else { 0 };
                }
                VmSyscall::NumActions => {
                    regs[*dst as usize] = env.num_actions();
                }
                VmSyscall::Step => {
                    env_steps_used += 1;
                    let s = regs[arg0.expect("validated arg0") as usize];
                    let a = regs[arg1.expect("validated arg1") as usize];
                    regs[*dst as usize] = env.step(s, a);
                }
                VmSyscall::Heuristic => {
                    let s = regs[arg0.expect("validated arg0") as usize];
                    regs[*dst as usize] = env.heuristic(s);
                }
                VmSyscall::EmitAction => {
                    // Charge emitted output words against `budget.max_mem_words` so
                    // adversarial output loops cannot bypass memory metering!
                    let next_live = (mem.len() as u64)
                        .saturating_add(emitted.len() as u64)
                        .saturating_add(1);
                    if next_live > budget.max_mem_words {
                        return make_result(
                            VmHaltReason::OutOfMemory,
                            -1,
                            emitted,
                            instructions_executed,
                            peak_mem_words,
                            high_water_mem_addr,
                            peak_call_depth,
                            env_steps_used,
                            regs,
                        );
                    }
                    if next_live > peak_mem_words {
                        peak_mem_words = next_live;
                    }
                    let act = regs[arg0.expect("validated arg0") as usize];
                    emitted.push(act);
                    regs[*dst as usize] = emitted.len() as i128;
                }
                VmSyscall::StateFeat => {
                    let s = regs[arg0.expect("validated arg0") as usize];
                    let idx = regs[arg1.expect("validated arg1") as usize];
                    regs[*dst as usize] = env.state_feature(s, idx);
                }
            },
            VmInstruction::Halt { code_reg } => {
                let code_val = code_reg.map(|r| regs[r as usize]).unwrap_or(0);
                return make_result(
                    VmHaltReason::Halted,
                    code_val,
                    emitted,
                    instructions_executed,
                    peak_mem_words,
                    high_water_mem_addr,
                    peak_call_depth,
                    env_steps_used,
                    regs,
                );
            }
        }
    }

    make_result(
        VmHaltReason::Halted,
        0,
        emitted,
        instructions_executed,
        peak_mem_words,
        high_water_mem_addr,
        peak_call_depth,
        env_steps_used,
        regs,
    )
}

// ---------------------------------------------------------------------------
// 3. Symbolic Label-Resolving Assembler
// ---------------------------------------------------------------------------

enum PendingAsmInst {
    Raw(VmInstruction),
    Jmp(String),
    Jz(u8, String),
    Jnz(u8, String),
    Call(String),
}

/// Deterministic label-resolving assembler producing validated flat `VmProgram` bytecode.
#[derive(Default)]
pub struct VmAssembler {
    items: Vec<PendingAsmInst>,
    labels: BTreeMap<String, usize>,
}

impl VmAssembler {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn label(&mut self, name: &str) -> &mut Self {
        let prev = self.labels.insert(name.to_string(), self.items.len());
        assert!(prev.is_none(), "Duplicate VM label '{name}'");
        self
    }

    pub fn nop(&mut self) -> &mut Self {
        self.items.push(PendingAsmInst::Raw(VmInstruction::Nop));
        self
    }

    pub fn load_const(&mut self, dst: u8, value: i128) -> &mut Self {
        self.items
            .push(PendingAsmInst::Raw(VmInstruction::LoadConst { dst, value }));
        self
    }

    pub fn mov(&mut self, dst: u8, src: u8) -> &mut Self {
        self.items
            .push(PendingAsmInst::Raw(VmInstruction::Mov { dst, src }));
        self
    }

    pub fn add(&mut self, dst: u8, a: u8, b: u8) -> &mut Self {
        self.items
            .push(PendingAsmInst::Raw(VmInstruction::Add { dst, a, b }));
        self
    }

    pub fn sub(&mut self, dst: u8, a: u8, b: u8) -> &mut Self {
        self.items
            .push(PendingAsmInst::Raw(VmInstruction::Sub { dst, a, b }));
        self
    }

    pub fn mul(&mut self, dst: u8, a: u8, b: u8) -> &mut Self {
        self.items
            .push(PendingAsmInst::Raw(VmInstruction::Mul { dst, a, b }));
        self
    }

    pub fn div_floor(&mut self, dst: u8, a: u8, b: u8) -> &mut Self {
        self.items
            .push(PendingAsmInst::Raw(VmInstruction::DivFloor { dst, a, b }));
        self
    }

    pub fn mod_pos(&mut self, dst: u8, a: u8, b: u8) -> &mut Self {
        self.items
            .push(PendingAsmInst::Raw(VmInstruction::ModPos { dst, a, b }));
        self
    }

    pub fn cmp_eq(&mut self, dst: u8, a: u8, b: u8) -> &mut Self {
        self.items
            .push(PendingAsmInst::Raw(VmInstruction::CmpEq { dst, a, b }));
        self
    }

    pub fn cmp_lt(&mut self, dst: u8, a: u8, b: u8) -> &mut Self {
        self.items
            .push(PendingAsmInst::Raw(VmInstruction::CmpLt { dst, a, b }));
        self
    }

    pub fn jmp(&mut self, label: &str) -> &mut Self {
        self.items.push(PendingAsmInst::Jmp(label.to_string()));
        self
    }

    pub fn jz(&mut self, cond: u8, label: &str) -> &mut Self {
        self.items
            .push(PendingAsmInst::Jz(cond, label.to_string()));
        self
    }

    pub fn jnz(&mut self, cond: u8, label: &str) -> &mut Self {
        self.items
            .push(PendingAsmInst::Jnz(cond, label.to_string()));
        self
    }

    pub fn load_mem(&mut self, dst: u8, addr_reg: u8) -> &mut Self {
        self.items
            .push(PendingAsmInst::Raw(VmInstruction::LoadMem { dst, addr_reg }));
        self
    }

    pub fn store_mem(&mut self, addr_reg: u8, src: u8) -> &mut Self {
        self.items
            .push(PendingAsmInst::Raw(VmInstruction::StoreMem { addr_reg, src }));
        self
    }

    pub fn call(&mut self, label: &str) -> &mut Self {
        self.items.push(PendingAsmInst::Call(label.to_string()));
        self
    }

    pub fn ret(&mut self) -> &mut Self {
        self.items.push(PendingAsmInst::Raw(VmInstruction::Ret));
        self
    }

    pub fn syscall(
        &mut self,
        syscall: VmSyscall,
        dst: u8,
        arg0: Option<u8>,
        arg1: Option<u8>,
    ) -> &mut Self {
        self.items.push(PendingAsmInst::Raw(VmInstruction::Syscall {
            syscall,
            dst,
            arg0,
            arg1,
        }));
        self
    }

    pub fn halt(&mut self, code_reg: Option<u8>) -> &mut Self {
        self.items
            .push(PendingAsmInst::Raw(VmInstruction::Halt { code_reg }));
        self
    }

    pub fn build(self, id: &str, pass_history: Vec<String>) -> VmProgram {
        let mut resolved = Vec::with_capacity(self.items.len());
        for item in self.items {
            match item {
                PendingAsmInst::Raw(inst) => resolved.push(inst),
                PendingAsmInst::Jmp(lbl) => {
                    let target = *self
                        .labels
                        .get(&lbl)
                        .unwrap_or_else(|| panic!("Unresolved VM label '{lbl}'"));
                    resolved.push(VmInstruction::Jmp { target });
                }
                PendingAsmInst::Jz(cond, lbl) => {
                    let target = *self
                        .labels
                        .get(&lbl)
                        .unwrap_or_else(|| panic!("Unresolved VM label '{lbl}'"));
                    resolved.push(VmInstruction::Jz { cond, target });
                }
                PendingAsmInst::Jnz(cond, lbl) => {
                    let target = *self
                        .labels
                        .get(&lbl)
                        .unwrap_or_else(|| panic!("Unresolved VM label '{lbl}'"));
                    resolved.push(VmInstruction::Jnz { cond, target });
                }
                PendingAsmInst::Call(lbl) => {
                    let target = *self
                        .labels
                        .get(&lbl)
                        .unwrap_or_else(|| panic!("Unresolved VM label '{lbl}'"));
                    resolved.push(VmInstruction::Call { target });
                }
            }
        }
        let program = VmProgram::new(id, resolved, pass_history);
        let check = validate_vm_program(&program, None);
        assert!(
            check.valid,
            "Assembled invalid VM program '{id}': {}",
            check.errors.join("; ")
        );
        program
    }
}

fn append_emit_path_subroutine(asm: &mut VmAssembler) {
    // Assumes: r0 = start_state, r4 = goal_state, r7 = STATE_TABLE_BASE, r9 = 1.
    // Uses scratch registers r10..r15 only; preserves r0..r9.
    asm.label("emit_path")
        .load_const(12, 0) // r12 = path_len
        .mov(10, 4) // r10 = walk_state = goal_state
        .label("emit_backtrack")
        .cmp_eq(14, 10, 0) // walk_state == start_state?
        .jnz(14, "emit_forward")
        .load_const(15, VM_STATE_RECORD_STRIDE)
        .mul(14, 10, 15)
        .add(14, 14, 7) // base = STATE_TABLE_BASE + walk_state * 4
        .add(11, 14, 9) // base + 1 (parent)
        .load_mem(13, 11) // r13 = parent
        .add(11, 11, 9) // base + 2 (parent_action)
        .load_mem(14, 11) // r14 = act
        .cmp_lt(15, 12, 7) // R5-CRITICAL-2: guard path_len < STATE_TABLE_BASE so EMIT_BUF never spills into STATE_TABLE
        .jz(15, "emit_done")
        .store_mem(12, 14) // EMIT_BUF[path_len] = act
        .add(12, 12, 9) // path_len += 1
        .mov(10, 13) // walk_state = parent
        .jmp("emit_backtrack")
        .label("emit_forward")
        .jz(12, "emit_done")
        .sub(12, 12, 9) // path_len -= 1
        .load_mem(14, 12) // act = EMIT_BUF[path_len]
        .syscall(VmSyscall::EmitAction, 15, Some(14), None)
        .jmp("emit_forward")
        .label("emit_done")
        .ret();
}

/// Emits dynamic `STATE_TABLE_BASE` (`r7`) and `QUEUE_BASE` (`r8`) computation from
/// `SYS_STATE_FEAT(start_state, 4)` (`num_states`, or `0` if omitted by host):
/// - `r7 = max(VM_STATE_TABLE_BASE, num_states)` (guarantees emit buffer never collides with state table)
/// - `cap = max(VM_DEFAULT_MIN_STATE_CAP, num_states)`
/// - `r8 = r7 + cap * VM_STATE_RECORD_STRIDE` (guarantees state table never collides with queue/heap)
fn append_dynamic_memory_layout(asm: &mut VmAssembler) {
    asm.load_const(14, 4)
        .syscall(VmSyscall::StateFeat, 14, Some(0), Some(14)) // r14 = num_states (or 0)
        .load_const(7, VM_STATE_TABLE_BASE)
        .cmp_lt(13, 7, 14) // 512 < num_states?
        .jz(13, "keep_state_base")
        .mov(7, 14)
        .label("keep_state_base")
        .load_const(12, VM_DEFAULT_MIN_STATE_CAP)
        .cmp_lt(13, 12, 14) // 1024 < num_states?
        .jz(13, "keep_state_cap")
        .mov(12, 14)
        .label("keep_state_cap")
        .load_const(15, VM_STATE_RECORD_STRIDE)
        .mul(8, 12, 15)
        .add(8, 8, 7);
}

// ---------------------------------------------------------------------------
// 4. Self-Hosted Solver Programs Written Directly Inside VmProgram Bytecode
// ---------------------------------------------------------------------------

/// Unoptimized baseline self-hosted solver `A_0` written directly in `VmProgram` bytecode.
/// Retains authentic compiler and algorithmic inefficiencies (dead NOPs, self-MOVs, unreachable
/// post-HALT block, unfolded constants `256+256`, `512+512`, `2*2`, identity `+0`/`*1`, unhoisted
/// loop invariants, and lazy 3-word BFS queue) while also scaling `STATE_TABLE_BASE`
/// (`r7 = max(512, num_states)`) and `QUEUE_BASE` (`r8 = r7 + max(1024, num_states) * 4`)
/// dynamically from `SYS_STATE_FEAT(start, 4)` so graphs with `513..=1024` or `> 1024` states
/// never suffer emit-buffer/state-table or state-table/queue aliasing.
pub fn build_baseline_self_hosted_solver_program(id: &str) -> VmProgram {
    let mut asm = VmAssembler::new();
    asm.nop()
        .load_const(14, 0)
        .load_const(15, 1)
        .syscall(VmSyscall::StartState, 0, None, None) // r0 = start_state
        .add(0, 0, 14) // identity +0 (folded by Pass 2)
        .mul(0, 0, 15) // identity *1 (folded by Pass 2)
        .mov(0, 0) // self-move (stripped by Pass 1)
        // Unfolded STATE_BASE = 256 + 256 = 512 (folded by Pass 2)
        .load_const(14, 256)
        .load_const(15, 256)
        .add(7, 14, 15)
        // Unfolded MIN_STATE_CAP = 512 + 512 = 1024 (folded by Pass 2)
        .load_const(14, 512)
        .load_const(15, 512)
        .add(12, 14, 15)
        // Dynamic layout matching append_dynamic_memory_layout:
        // r7 = max(512, num_states), r12 = max(1024, num_states), r8 = r7 + r12 * 4
        .load_const(14, 4)
        .syscall(VmSyscall::StateFeat, 14, Some(0), Some(14))
        .cmp_lt(13, 7, 14) // 512 < num_states?
        .jz(13, "keep_state_base")
        .mov(7, 14)
        .label("keep_state_base")
        .cmp_lt(13, 12, 14) // 1024 < num_states?
        .jz(13, "keep_state_cap")
        .mov(12, 14)
        .label("keep_state_cap")
        // Unfolded STATE_STRIDE = 2 * 2 = 4 (folded by Pass 2)
        .load_const(14, 2)
        .load_const(15, 2)
        .mul(15, 14, 15)
        .mul(8, 12, 15)
        .add(8, 8, 7)
        .load_const(9, 1)
        .load_const(2, 0) // r2 = q_head = 0
        // Enqueue initial 3-word entry (start_state, -1, -1) at QUEUE_BASE + 0
        .store_mem(8, 0)
        .add(14, 8, 9)
        .load_const(15, -1)
        .store_mem(14, 15)
        .add(14, 14, 9)
        .store_mem(14, 15)
        .load_const(3, 1) // r3 = q_tail = 1
        .label("outer_loop")
        .nop()
        .cmp_lt(14, 2, 3) // q_head < q_tail?
        .jz(14, "search_failed")
        // Unhoisted Q_STRIDE = 3 in outer loop (hoisted by Pass 3)
        .load_const(13, 3)
        .mul(14, 2, 13)
        .add(14, 14, 8)
        .load_mem(4, 14) // r4 = cur
        .mov(4, 4) // self-move (stripped by Pass 1)
        .add(14, 14, 9)
        .load_mem(10, 14) // r10 = popped_parent
        .add(14, 14, 9)
        .load_mem(11, 14) // r11 = popped_act
        .add(2, 2, 9) // q_head += 1
        // Unhoisted STATE_STRIDE = 4 in outer loop (hoisted by Pass 3)
        .load_const(15, VM_STATE_RECORD_STRIDE)
        .mul(12, 4, 15)
        .add(12, 12, 7) // r12 = STATE_BASE + cur * 4
        .cmp_lt(14, 12, 8) // bounds check: STATE_BASE + cur * 4 < QUEUE_BASE
        .jz(14, "outer_loop")
        .load_mem(14, 12) // visited[cur]
        .jnz(14, "outer_loop") // lazy skip if already visited
        // Commit visited[cur] = 1, parent[cur] = r10, act[cur] = r11
        .store_mem(12, 9)
        .add(14, 12, 9)
        .store_mem(14, 10)
        .add(14, 14, 9)
        .store_mem(14, 11)
        .syscall(VmSyscall::IsGoal, 14, Some(4), None)
        .jnz(14, "goal_found")
        .load_const(5, 0) // r5 = act = 0
        .label("inner_loop")
        // Unhoisted SYS_NUM_ACTIONS and Q_STRIDE inside inner neighbor loop (hoisted by Pass 3)
        .syscall(VmSyscall::NumActions, 1, None, None)
        .load_const(13, 3)
        .cmp_lt(14, 5, 1) // act < num_actions?
        .jz(14, "outer_loop")
        .syscall(VmSyscall::Step, 6, Some(4), Some(5)) // r6 = next
        .load_const(14, 0)
        .cmp_lt(14, 6, 14) // next < 0?
        .jnz(14, "next_action")
        // Lazy enqueue (next, cur, act) without self-loop or visited[next] pruning
        .mul(14, 3, 13)
        .add(14, 14, 8)
        .store_mem(14, 6)
        .add(14, 14, 9)
        .store_mem(14, 4)
        .add(14, 14, 9)
        .store_mem(14, 5)
        .add(3, 3, 9) // q_tail += 1
        .label("next_action")
        .add(5, 5, 9)
        .jmp("inner_loop")
        .label("goal_found")
        .call("emit_path")
        .load_const(14, 0)
        .halt(Some(14))
        .label("search_failed")
        .load_const(14, 1)
        .halt(Some(14))
        // Unreachable dead block after HALT (stripped by Pass 1)
        .nop()
        .load_const(14, 999)
        .add(14, 14, 9)
        .halt(Some(14));

    append_emit_path_subroutine(&mut asm);
    asm.build(id, vec!["baseline".to_string()])
}

/// Clean eager-pruned self-hosted BFS solver written directly in `VmProgram` bytecode
/// with dynamic `STATE_TABLE_BASE` and `QUEUE_BASE` sizing (`SYS_STATE_FEAT(start, 4)`).
pub fn build_self_hosted_bfs_solver_program(id: &str, pass_history: Vec<String>) -> VmProgram {
    let mut asm = VmAssembler::new();
    asm.syscall(VmSyscall::StartState, 0, None, None) // r0 = start_state
        .syscall(VmSyscall::NumActions, 1, None, None); // r1 = num_actions
    append_dynamic_memory_layout(&mut asm);
    asm.load_const(9, 1) // r9 = 1
        .load_const(15, VM_STATE_RECORD_STRIDE) // r15 = 4
        .load_const(13, 0) // r13 = 0
        // Reject negative or out-of-bounds start_state before writing state table
        .cmp_lt(14, 0, 13)
        .jnz(14, "search_failed")
        // Mark start_state visited: visited=1, parent=-1, act=-1, g=0
        .mul(12, 0, 15)
        .add(12, 12, 7)
        .cmp_lt(14, 12, 8) // bounds check: STATE_BASE + start * 4 < QUEUE_BASE
        .jz(14, "search_failed")
        .store_mem(12, 9) // visited[start] = 1
        .add(14, 12, 9)
        .load_const(11, -1)
        .store_mem(14, 11) // parent[start] = -1
        .add(14, 14, 9)
        .store_mem(14, 11) // act[start] = -1
        .add(14, 14, 9)
        .store_mem(14, 13) // g[start] = 0
        // Enqueue 1-word start_state at QUEUE_BASE + 0
        .store_mem(8, 0)
        .load_const(2, 0) // r2 = q_head = 0
        .load_const(3, 1) // r3 = q_tail = 1
        .label("outer_loop")
        .cmp_lt(14, 2, 3) // q_head < q_tail?
        .jz(14, "search_failed")
        .add(14, 8, 2)
        .load_mem(4, 14) // r4 = cur
        .add(2, 2, 9) // q_head += 1
        .syscall(VmSyscall::IsGoal, 14, Some(4), None)
        .jnz(14, "goal_found")
        // Load cur_g into r10 for next_g = cur_g + 1
        .mul(12, 4, 15)
        .add(12, 12, 7)
        .cmp_lt(14, 12, 8) // bounds check: STATE_BASE + cur * 4 < QUEUE_BASE
        .jz(14, "outer_loop")
        .load_const(11, 3)
        .add(12, 12, 11)
        .load_mem(10, 12)
        .add(10, 10, 9) // r10 = next_g = g[cur] + 1
        .load_const(5, 0) // r5 = act = 0
        .label("inner_loop")
        .cmp_lt(14, 5, 1) // act < num_actions?
        .jz(14, "outer_loop")
        .syscall(VmSyscall::Step, 6, Some(4), Some(5)) // r6 = next
        .cmp_lt(14, 6, 13) // next < 0?
        .jnz(14, "next_action")
        // Early self-loop prune: next == cur?
        .cmp_eq(14, 6, 4)
        .jnz(14, "next_action")
        // Early visited prune: bounds check + visited[next] != 0?
        .mul(12, 6, 15)
        .add(12, 12, 7)
        .cmp_lt(14, 12, 8) // bounds check: STATE_BASE + next * 4 < QUEUE_BASE
        .jz(14, "next_action")
        .load_mem(14, 12)
        .jnz(14, "next_action")
        // Commit state record on discovery: visited=1, parent=cur, act=r5, g=r10
        .store_mem(12, 9)
        .add(14, 12, 9)
        .store_mem(14, 4)
        .add(14, 14, 9)
        .store_mem(14, 5)
        .add(14, 14, 9)
        .store_mem(14, 10)
        // Enqueue 1-word next at QUEUE_BASE + q_tail
        .add(14, 8, 3)
        .store_mem(14, 6)
        .add(3, 3, 9) // q_tail += 1
        .label("next_action")
        .add(5, 5, 9)
        .jmp("inner_loop")
        .label("goal_found")
        .call("emit_path")
        .load_const(14, 0)
        .halt(Some(14))
        .label("search_failed")
        .load_const(14, 1)
        .halt(Some(14));

    append_emit_path_subroutine(&mut asm);
    asm.build(id, pass_history)
}

/// Heuristic-guided binary-min-heap A* solver written directly in `VmProgram` bytecode
/// with dynamic `STATE_TABLE_BASE` and `QUEUE_BASE` sizing (`SYS_STATE_FEAT(start, 4)`).
///
/// Priority key: `key(s) = (g(s) + h(s)) * VM_PRIORITY_KEY_SCALE + h(s)` (`VM_PRIORITY_KEY_SCALE = 2^48`),
/// providing exact lexicographic `(f, h)` ordering without `f`-inversion for `0 <= h < 2^48`.
/// Re-opens closed states whenever a strictly smaller `g`-cost is discovered (`next_g < old_g`),
/// guaranteeing exact shortest-path optimality even for admissible-but-inconsistent heuristics.
pub fn build_self_hosted_guided_solver_program(id: &str, pass_history: Vec<String>) -> VmProgram {
    let mut asm = VmAssembler::new();
    asm.syscall(VmSyscall::StartState, 0, None, None) // r0 = start_state
        .syscall(VmSyscall::NumActions, 1, None, None); // r1 = num_actions
    append_dynamic_memory_layout(&mut asm);
    asm.load_const(2, 0) // r2 = heap_size = 0
        .load_const(9, 1) // r9 = 1
        // Reject negative or out-of-bounds start_state before writing state table
        .cmp_lt(14, 0, 2)
        .jnz(14, "search_failed")
        // Initialize start state record: status=1 (open), parent=-1, act=-1, g=0
        .load_const(15, VM_STATE_RECORD_STRIDE)
        .mul(12, 0, 15)
        .add(12, 12, 7)
        .cmp_lt(14, 12, 8) // bounds check: STATE_BASE + start * 4 < HEAP_BASE
        .jz(14, "search_failed")
        .store_mem(12, 9) // status[start] = 1
        .add(14, 12, 9)
        .load_const(15, -1)
        .store_mem(14, 15) // parent[start] = -1
        .add(14, 14, 9)
        .store_mem(14, 15) // act[start] = -1
        .add(14, 14, 9)
        .load_const(15, 0)
        .store_mem(14, 15) // g[start] = 0
        // Push (start, key = h(start) * SCALE + h(start)) onto binary min-heap
        .mov(10, 0)
        .syscall(VmSyscall::Heuristic, 14, Some(0), None)
        .load_const(15, VM_PRIORITY_KEY_SCALE)
        .mul(11, 14, 15)
        .add(11, 11, 14)
        .call("heap_push")
        .label("main_loop")
        .jz(2, "search_failed") // heap_size == 0 -> no solution
        .call("heap_pop") // pops min-key state into r4 (cur)
        // Load status[cur]; skip if out-of-bounds or already closed (status == 2)
        .load_const(15, VM_STATE_RECORD_STRIDE)
        .mul(12, 4, 15)
        .add(12, 12, 7) // r12 = base(cur)
        .cmp_lt(14, 12, 8) // bounds check: base(cur) < HEAP_BASE
        .jz(14, "main_loop")
        .load_mem(14, 12) // status[cur]
        .load_const(15, 2)
        .cmp_eq(14, 14, 15)
        .jnz(14, "main_loop")
        // Mark cur closed (status = 2)
        .store_mem(12, 15)
        // Check goal
        .syscall(VmSyscall::IsGoal, 14, Some(4), None)
        .jnz(14, "goal_found")
        // r3 = next_g = g[cur] + 1
        .load_const(15, 3)
        .add(14, 12, 15)
        .load_mem(3, 14)
        .add(3, 3, 9)
        .load_const(5, 0) // r5 = act = 0
        .label("inner_loop")
        .cmp_lt(14, 5, 1) // act < num_actions?
        .jz(14, "main_loop")
        .syscall(VmSyscall::Step, 6, Some(4), Some(5)) // r6 = next
        .load_const(14, 0)
        .cmp_lt(14, 6, 14) // next < 0?
        .jnz(14, "next_action")
        // Self-loop prune
        .cmp_eq(14, 6, 4)
        .jnz(14, "next_action")
        // Bounds check + load status[next] and g[next]
        .load_const(15, VM_STATE_RECORD_STRIDE)
        .mul(12, 6, 15)
        .add(12, 12, 7) // r12 = base(next)
        .cmp_lt(14, 12, 8) // bounds check: base(next) < HEAP_BASE
        .jz(14, "next_action")
        .load_mem(14, 12) // status[next]
        .jz(14, "relax_neighbor") // status == 0 (unseen) -> relax & push
        // Status == 1 (open) OR 2 (closed): relax (and re-open if closed) whenever next_g < g[next]
        // so admissible-but-inconsistent heuristics preserve exact A* shortest-path optimality.
        .load_const(15, 3)
        .add(14, 12, 15)
        .load_mem(14, 14) // old_g = g[next]
        .cmp_lt(14, 3, 14) // next_g < old_g?
        .jz(14, "next_action")
        .label("relax_neighbor")
        // Store status=1, parent=cur, act=r5, g=next_g(r3)
        .store_mem(12, 9)
        .add(14, 12, 9)
        .store_mem(14, 4)
        .add(14, 14, 9)
        .store_mem(14, 5)
        .add(14, 14, 9)
        .store_mem(14, 3)
        // Compute priority key = (next_g + h(next)) * SCALE + h(next)
        .syscall(VmSyscall::Heuristic, 14, Some(6), None)
        .add(11, 3, 14) // f = next_g + h
        .load_const(15, VM_PRIORITY_KEY_SCALE)
        .mul(11, 11, 15)
        .add(11, 11, 14) // key = f * SCALE + h
        .mov(10, 6) // arg0 = next
        .call("heap_push")
        .label("next_action")
        .add(5, 5, 9)
        .jmp("inner_loop")
        .label("goal_found")
        .call("emit_path")
        .load_const(14, 0)
        .halt(Some(14))
        .label("search_failed")
        .load_const(14, 1)
        .halt(Some(14))
        // --- Hole-sifting Binary Min-Heap Push: args (r10=state, r11=key), uses r10..r15 ---
        .label("heap_push")
        .mov(12, 2) // r12 = hole = heap_size
        .add(2, 2, 9) // heap_size += 1
        .label("heap_sift_up")
        .jz(12, "heap_push_place")
        .sub(13, 12, 9)
        .load_const(15, 2)
        .div_floor(13, 13, 15) // r13 = parent = (hole - 1) / 2
        .mul(14, 13, 15)
        .add(14, 14, 8) // r14 = p_addr = HEAP_BASE + parent * 2
        .add(15, 14, 9)
        .load_mem(15, 15) // p_key = mem[p_addr + 1]
        .cmp_lt(15, 11, 15) // cur_key < p_key?
        .jz(15, "heap_push_place")
        // Move parent into hole
        .load_const(15, 2)
        .mul(12, 12, 15)
        .add(12, 12, 8) // r12 = hole_addr
        .load_mem(15, 14) // p_state
        .store_mem(12, 15)
        .add(14, 14, 9)
        .load_mem(15, 14) // p_key
        .add(12, 12, 9)
        .store_mem(12, 15)
        .mov(12, 13) // hole = parent
        .jmp("heap_sift_up")
        .label("heap_push_place")
        .load_const(15, 2)
        .mul(14, 12, 15)
        .add(14, 14, 8)
        .store_mem(14, 10)
        .add(14, 14, 9)
        .store_mem(14, 11)
        .ret()
        // --- Hole-sifting Binary Min-Heap Pop: returns min state in r4; uses r5, r6, r10..r15 ---
        .label("heap_pop")
        .load_mem(4, 8) // r4 = top_state = mem[HEAP_BASE]
        .sub(2, 2, 9) // heap_size -= 1
        .jz(2, "heap_pop_done")
        .load_const(15, 2)
        .mul(14, 2, 15)
        .add(14, 14, 8) // last_addr = HEAP_BASE + heap_size * 2
        .load_mem(10, 14) // r10 = last_state
        .add(14, 14, 9)
        .load_mem(11, 14) // r11 = last_key
        .load_const(12, 0) // r12 = hole = 0
        .label("heap_sift_down")
        .load_const(15, 2)
        .mul(13, 12, 15)
        .add(13, 13, 9) // r13 = left = 2 * hole + 1
        .cmp_lt(14, 13, 2) // left < heap_size?
        .jz(14, "heap_pop_place")
        .mul(14, 13, 15)
        .add(14, 14, 8)
        .add(14, 14, 9)
        .load_mem(5, 14) // r5 = best_key = left_key
        .add(6, 13, 9) // r6 = right = left + 1
        .cmp_lt(14, 6, 2) // right < heap_size?
        .jz(14, "heap_check_last")
        .mul(14, 6, 15)
        .add(14, 14, 8)
        .add(14, 14, 9)
        .load_mem(14, 14) // right_key
        .cmp_lt(15, 14, 5) // right_key < best_key?
        .jz(15, "heap_check_last")
        .mov(13, 6) // best_idx = right
        .mov(5, 14) // best_key = right_key
        .label("heap_check_last")
        .cmp_lt(14, 5, 11) // best_key < last_key?
        .jz(14, "heap_pop_place")
        .load_const(15, 2)
        .mul(14, 13, 15)
        .add(14, 14, 8)
        .load_mem(6, 14) // r6 = best_state
        .mul(14, 12, 15)
        .add(14, 14, 8)
        .store_mem(14, 6)
        .add(14, 14, 9)
        .store_mem(14, 5)
        .mov(12, 13) // hole = best_idx
        .jmp("heap_sift_down")
        .label("heap_pop_place")
        .load_const(15, 2)
        .mul(14, 12, 15)
        .add(14, 14, 8)
        .store_mem(14, 10)
        .add(14, 14, 9)
        .store_mem(14, 11)
        .label("heap_pop_done")
        .ret();

    append_emit_path_subroutine(&mut asm);
    asm.build(id, pass_history)
}

// ---------------------------------------------------------------------------
// 5. Reflective CFG Analysis & Bytecode-to-Bytecode Optimization Passes
// ---------------------------------------------------------------------------

/// Exact 16-bit backward register liveness masks at every instruction PC.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VmRegisterLiveness {
    pub live_in: Vec<u16>,
    pub live_out: Vec<u16>,
}

/// Single-entry natural loop identified in bytecode CFG.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VmNaturalLoop {
    pub header: usize,
    pub latch: usize,
    pub body: BTreeSet<usize>,
}

/// Slot-level instruction rewrite specification with preheader (`before`) and body slots.
#[derive(Clone, Debug)]
pub struct VmInstructionSlotRewrite {
    pub before: Vec<VmInstruction>,
    pub body: Vec<VmInstruction>,
}

fn instruction_reads_mask(inst: &VmInstruction) -> u16 {
    match inst {
        VmInstruction::LoadConst { .. }
        | VmInstruction::Jmp { .. }
        | VmInstruction::Call { .. }
        | VmInstruction::Ret
        | VmInstruction::Nop => 0,
        VmInstruction::Mov { src, .. } => 1u16 << *src,
        VmInstruction::Add { a, b, .. }
        | VmInstruction::Sub { a, b, .. }
        | VmInstruction::Mul { a, b, .. }
        | VmInstruction::DivFloor { a, b, .. }
        | VmInstruction::ModPos { a, b, .. }
        | VmInstruction::CmpEq { a, b, .. }
        | VmInstruction::CmpLt { a, b, .. } => (1u16 << *a) | (1u16 << *b),
        VmInstruction::Jz { cond, .. } | VmInstruction::Jnz { cond, .. } => 1u16 << *cond,
        VmInstruction::LoadMem { addr_reg, .. } => 1u16 << *addr_reg,
        VmInstruction::StoreMem { addr_reg, src } => (1u16 << *addr_reg) | (1u16 << *src),
        VmInstruction::Syscall { arg0, arg1, .. } => {
            let mut mask = 0u16;
            if let Some(a0) = arg0 {
                mask |= 1u16 << *a0;
            }
            if let Some(a1) = arg1 {
                mask |= 1u16 << *a1;
            }
            mask
        }
        VmInstruction::Halt { code_reg } => code_reg.map(|r| 1u16 << r).unwrap_or(0),
    }
}

fn instruction_write_reg(inst: &VmInstruction) -> Option<u8> {
    match inst {
        VmInstruction::LoadConst { dst, .. }
        | VmInstruction::Mov { dst, .. }
        | VmInstruction::Add { dst, .. }
        | VmInstruction::Sub { dst, .. }
        | VmInstruction::Mul { dst, .. }
        | VmInstruction::DivFloor { dst, .. }
        | VmInstruction::ModPos { dst, .. }
        | VmInstruction::CmpEq { dst, .. }
        | VmInstruction::CmpLt { dst, .. }
        | VmInstruction::LoadMem { dst, .. }
        | VmInstruction::Syscall { dst, .. } => Some(*dst),
        VmInstruction::Jmp { .. }
        | VmInstruction::Jz { .. }
        | VmInstruction::Jnz { .. }
        | VmInstruction::StoreMem { .. }
        | VmInstruction::Call { .. }
        | VmInstruction::Ret
        | VmInstruction::Halt { .. }
        | VmInstruction::Nop => None,
    }
}

/// Returns true iff the instruction writes a register and can NEVER trap or cause side effects.
/// Restricting DCE to non-trapping pure writes guarantees checked-overflow instructions are never
/// silently dropped.
fn is_non_trapping_pure_write(inst: &VmInstruction) -> bool {
    matches!(
        inst,
        VmInstruction::LoadConst { .. }
            | VmInstruction::Mov { .. }
            | VmInstruction::CmpEq { .. }
            | VmInstruction::CmpLt { .. }
    )
}

fn instruction_cfg_successors(code: &[VmInstruction], pc: usize) -> Vec<usize> {
    let next = if pc + 1 < code.len() {
        Some(pc + 1)
    } else {
        None
    };
    match &code[pc] {
        VmInstruction::Halt { .. } | VmInstruction::Ret => Vec::new(),
        VmInstruction::Jmp { target } => vec![*target],
        VmInstruction::Jz { target, .. }
        | VmInstruction::Jnz { target, .. }
        | VmInstruction::Call { target } => {
            let mut v = vec![*target];
            if let Some(n) = next {
                v.push(n);
            }
            v
        }
        _ => next.into_iter().collect(),
    }
}

/// Exact BFS reachability from `pc = 0` over the bytecode control-flow graph.
pub fn compute_reachable_pcs(code: &[VmInstruction]) -> BTreeSet<usize> {
    let mut visited = BTreeSet::new();
    if code.is_empty() {
        return visited;
    }
    let mut queue = vec![0usize];
    visited.insert(0);
    let mut head = 0usize;
    while head < queue.len() {
        let pc = queue[head];
        head += 1;
        for nxt in instruction_cfg_successors(code, pc) {
            if visited.insert(nxt) {
                queue.push(nxt);
            }
        }
    }
    visited
}

/// Exact backward dataflow register liveness analysis (16-bit masks) across the full CFG.
pub fn compute_register_liveness(code: &[VmInstruction]) -> VmRegisterLiveness {
    let n = code.len();
    let mut live_in = vec![0u16; n];
    let mut live_out = vec![0u16; n];

    let mut call_continuations = Vec::new();
    for (pc, inst) in code.iter().enumerate() {
        if matches!(inst, VmInstruction::Call { .. }) && pc + 1 < n {
            call_continuations.push(pc + 1);
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        for pc in (0..n).rev() {
            let inst = &code[pc];
            let mut out_mask = 0u16;
            if matches!(inst, VmInstruction::Ret) {
                for &cont in &call_continuations {
                    out_mask |= live_in[cont];
                }
            } else {
                for succ in instruction_cfg_successors(code, pc) {
                    out_mask |= live_in[succ];
                }
            }
            let def_mask = instruction_write_reg(inst).map(|r| 1u16 << r).unwrap_or(0);
            let use_mask = instruction_reads_mask(inst);
            let in_mask = use_mask | (out_mask & !def_mask);
            if out_mask != live_out[pc] || in_mask != live_in[pc] {
                live_out[pc] = out_mask;
                live_in[pc] = in_mask;
                changed = true;
            }
        }
    }

    VmRegisterLiveness { live_in, live_out }
}

/// Detects single-entry natural loops from back-edges `latch -> header` (`header <= latch`).
pub fn detect_natural_loops(code: &[VmInstruction]) -> Vec<VmNaturalLoop> {
    let n = code.len();
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut back_edges: Vec<(usize, usize)> = Vec::new();

    for pc in 0..n {
        let is_call = matches!(code[pc], VmInstruction::Call { .. });
        for s in instruction_cfg_successors(code, pc) {
            preds[s].push(pc);
            if !is_call && s <= pc {
                back_edges.push((s, pc));
            }
        }
    }

    let mut by_header: BTreeMap<usize, (usize, BTreeSet<usize>)> = BTreeMap::new();
    for (header, latch) in back_edges {
        let entry = by_header.entry(header).or_insert_with(|| {
            let mut set = BTreeSet::new();
            set.insert(header);
            (latch, set)
        });
        if latch > entry.0 {
            entry.0 = latch;
        }
        let mut work = Vec::new();
        if entry.1.insert(latch) {
            work.push(latch);
        }
        while let Some(cur) = work.pop() {
            if cur == header {
                continue;
            }
            for &p in &preds[cur] {
                if p >= header && entry.1.insert(p) {
                    work.push(p);
                }
            }
        }
    }

    let mut loops = Vec::new();
    for (header, (latch_max, body)) in by_header {
        let mut single_entry = header > 0;
        if single_entry {
            let prev = &code[header - 1];
            if matches!(
                prev,
                VmInstruction::Jmp { .. } | VmInstruction::Halt { .. } | VmInstruction::Ret
            ) {
                single_entry = false;
            }
        }
        if single_entry {
            for (pc, inst) in code.iter().enumerate() {
                if body.contains(&pc) {
                    continue;
                }
                let target_opt = match inst {
                    VmInstruction::Jmp { target }
                    | VmInstruction::Jz { target, .. }
                    | VmInstruction::Jnz { target, .. }
                    | VmInstruction::Call { target } => Some(*target),
                    _ => None,
                };
                if let Some(t) = target_opt {
                    if body.contains(&t) {
                        single_entry = false;
                        break;
                    }
                }
            }
        }
        if single_entry {
            loops.push(VmNaturalLoop {
                header,
                latch: latch_max,
                body,
            });
        }
    }

    loops.sort_by(|a, b| {
        a.body
            .len()
            .cmp(&b.body.len())
            .then_with(|| b.header.cmp(&a.header))
    });
    loops
}

/// Computes, for every `Call` target PC in `code`, the transitive 16-bit register bitmask
/// of every register written anywhere reachable during `Call target` (including nested `Call`s,
/// conditional branches, and tail jumps up to `Ret`/`Halt`/fallthrough end).
pub fn compute_call_clobbered_registers(code: &[VmInstruction]) -> BTreeMap<usize, u16> {
    let mut call_targets = BTreeSet::new();
    for inst in code {
        if let VmInstruction::Call { target } = inst {
            call_targets.insert(*target);
        }
    }

    let mut result = BTreeMap::new();
    for target in call_targets {
        let mut visited = BTreeSet::new();
        let mut queue = Vec::new();
        if target < code.len() && visited.insert(target) {
            queue.push(target);
        }
        let mut head = 0usize;
        let mut mask = 0u16;
        while head < queue.len() {
            let pc = queue[head];
            head += 1;
            if let Some(w) = instruction_write_reg(&code[pc]) {
                mask |= 1u16 << w;
            }
            for nxt in instruction_cfg_successors(code, pc) {
                if nxt < code.len() && visited.insert(nxt) {
                    queue.push(nxt);
                }
            }
        }
        result.insert(target, mask);
    }
    result
}

/// Exact jump- and call-target remapper for slot-level bytecode rewrites.
///
/// Preserves fall-off-end (`Halted, exit_code = 0`) semantics bit-for-bit:
/// - If all instructions were deleted (`out.is_empty()`), emits `[Halt { code_reg: None }]`.
/// - If any jump/call target resolves to `mapped >= orig_out_len` (including `old_target == old_code.len()`
///   or trailing deleted instructions), routes it to a terminal `Halt { code_reg: None }` (reusing
///   an existing final `Halt { code_reg: None }` if present, otherwise appending one at `orig_out_len`)
///   rather than clamping backward into the last surviving instruction.
pub fn remap_program_instructions(
    old_code: &[VmInstruction],
    slots: &[VmInstructionSlotRewrite],
) -> Vec<VmInstruction> {
    let n = old_code.len();
    assert_eq!(slots.len(), n, "Slot rewrite length mismatch");

    let mut out = Vec::new();
    let mut body_start = vec![0usize; n + 1];
    for p in 0..n {
        for inst in &slots[p].before {
            out.push(inst.clone());
        }
        body_start[p] = out.len();
        for inst in &slots[p].body {
            out.push(inst.clone());
        }
    }
    body_start[n] = out.len();

    if out.is_empty() {
        return vec![VmInstruction::Halt { code_reg: None }];
    }

    let orig_out_len = out.len();
    let can_reuse_last_halt = matches!(out.last(), Some(VmInstruction::Halt { code_reg: None }));
    let mut needs_terminal_halt = false;
    let terminal_halt_pc = orig_out_len;

    let mut resolve_old_target = |old_target: usize| -> usize {
        let mapped = body_start.get(old_target).copied().unwrap_or(orig_out_len);
        if mapped < orig_out_len {
            mapped
        } else if can_reuse_last_halt {
            orig_out_len - 1
        } else {
            needs_terminal_halt = true;
            terminal_halt_pc
        }
    };

    let mut remapped: Vec<VmInstruction> = out
        .into_iter()
        .map(|inst| match inst {
            VmInstruction::Jmp { target } => VmInstruction::Jmp {
                target: resolve_old_target(target),
            },
            VmInstruction::Jz { cond, target } => VmInstruction::Jz {
                cond,
                target: resolve_old_target(target),
            },
            VmInstruction::Jnz { cond, target } => VmInstruction::Jnz {
                cond,
                target: resolve_old_target(target),
            },
            VmInstruction::Call { target } => VmInstruction::Call {
                target: resolve_old_target(target),
            },
            other => other,
        })
        .collect();

    if needs_terminal_halt {
        remapped.push(VmInstruction::Halt { code_reg: None });
    }
    remapped
}

fn collect_jump_targets(code: &[VmInstruction]) -> BTreeSet<usize> {
    let mut targets = BTreeSet::new();
    targets.insert(0);
    for inst in code {
        match inst {
            VmInstruction::Jmp { target }
            | VmInstruction::Jz { target, .. }
            | VmInstruction::Jnz { target, .. }
            | VmInstruction::Call { target } => {
                targets.insert(*target);
            }
            _ => {}
        }
    }
    targets
}

/// Reflective bytecode-to-bytecode optimization passes mirroring `self-hosting-vm.ts`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReflectivePassKind {
    EliminateDeadNopsAndDeadMoves,
    FoldConstantsAndIdentities,
    HoistLoopInvariants,
    InjectSelfLoopAndVisitedEarlyPrune,
    SynthesizeHeuristicGuidedPriorityRewrite,
}

impl ReflectivePassKind {
    pub const fn semantics_preserving(self) -> bool {
        !matches!(self, Self::SynthesizeHeuristicGuidedPriorityRewrite)
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::EliminateDeadNopsAndDeadMoves => "eliminate_dead_nops_and_dead_moves",
            Self::FoldConstantsAndIdentities => "fold_constants_and_identities",
            Self::HoistLoopInvariants => "hoist_loop_invariants",
            Self::InjectSelfLoopAndVisitedEarlyPrune => "inject_self_loop_and_visited_early_prune",
            Self::SynthesizeHeuristicGuidedPriorityRewrite => {
                "synthesize_heuristic_guided_priority_rewrite"
            }
        }
    }
}

/// Outcome of a single bytecode-to-bytecode reflective pass.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReflectiveRewriteResult {
    pub pass: ReflectivePassKind,
    pub changed: bool,
    pub semantics_preserving: bool,
    pub before_bits: u64,
    pub after_bits: u64,
    pub before_inst_count: usize,
    pub after_inst_count: usize,
    pub summary: String,
    pub program: VmProgram,
}

fn run_pass_eliminate_dead_nops_and_moves(code: &[VmInstruction]) -> (Vec<VmInstruction>, String) {
    let mut cur = code.to_vec();
    let mut total_removed = 0usize;
    let mut total_unreachable = 0usize;

    for _ in 0..8 {
        let reachable = compute_reachable_pcs(&cur);
        let jump_targets = collect_jump_targets(&cur);
        let mut slots = Vec::with_capacity(cur.len());
        let mut removed_this_iter = 0usize;

        for pc in 0..cur.len() {
            let inst = &cur[pc];
            if !reachable.contains(&pc) {
                slots.push(VmInstructionSlotRewrite {
                    before: Vec::new(),
                    body: Vec::new(),
                });
                removed_this_iter += 1;
                total_unreachable += 1;
                continue;
            }
            if matches!(inst, VmInstruction::Nop) {
                slots.push(VmInstructionSlotRewrite {
                    before: Vec::new(),
                    body: Vec::new(),
                });
                removed_this_iter += 1;
                total_removed += 1;
                continue;
            }
            if let VmInstruction::Mov { dst, src } = inst {
                if dst == src {
                    slots.push(VmInstructionSlotRewrite {
                        before: Vec::new(),
                        body: Vec::new(),
                    });
                    removed_this_iter += 1;
                    total_removed += 1;
                    continue;
                }
            }
            if let Some(w) = instruction_write_reg(inst) {
                if is_non_trapping_pure_write(inst)
                    && pc + 1 < cur.len()
                    && !jump_targets.contains(&(pc + 1))
                {
                    if let VmInstruction::LoadConst { dst, .. } = &cur[pc + 1] {
                        if *dst == w {
                            slots.push(VmInstructionSlotRewrite {
                                before: Vec::new(),
                                body: Vec::new(),
                            });
                            removed_this_iter += 1;
                            total_removed += 1;
                            continue;
                        }
                    }
                }
            }
            slots.push(VmInstructionSlotRewrite {
                before: Vec::new(),
                body: vec![inst.clone()],
            });
        }

        if removed_this_iter == 0 {
            break;
        }
        cur = remap_program_instructions(&cur, &slots);
    }

    (
        cur,
        format!(
            "Removed {total_removed} dead NOP/MOV/overwrite ops and {total_unreachable} unreachable instructions"
        ),
    )
}

fn run_pass_fold_constants_and_identities(code: &[VmInstruction]) -> (Vec<VmInstruction>, String) {
    let mut cur = code.to_vec();
    let mut folded_count = 0usize;
    let mut dce_count = 0usize;

    for _ in 0..8 {
        let jump_targets = collect_jump_targets(&cur);
        let mut const_env: BTreeMap<u8, i128> = BTreeMap::new();
        let mut slots = Vec::with_capacity(cur.len());
        let mut changed_this_iter = false;

        for (pc, inst) in cur.iter().enumerate() {
            if jump_targets.contains(&pc) {
                const_env.clear();
            }
            let body = match inst {
                VmInstruction::LoadConst { dst, value } => {
                    if const_env.get(dst) == Some(value) {
                        folded_count += 1;
                        changed_this_iter = true;
                        Vec::new()
                    } else {
                        const_env.insert(*dst, *value);
                        vec![inst.clone()]
                    }
                }
                VmInstruction::Mov { dst, src } => {
                    if dst == src {
                        folded_count += 1;
                        changed_this_iter = true;
                        Vec::new()
                    } else if let Some(&c) = const_env.get(src) {
                        const_env.insert(*dst, c);
                        folded_count += 1;
                        changed_this_iter = true;
                        vec![VmInstruction::LoadConst {
                            dst: *dst,
                            value: c,
                        }]
                    } else {
                        const_env.remove(dst);
                        vec![inst.clone()]
                    }
                }
                VmInstruction::Add { dst, a, b } => {
                    let va = const_env.get(a).copied();
                    let vb = const_env.get(b).copied();
                    if let (Some(x), Some(y)) = (va, vb) {
                        if let Some(sum) = x.checked_add(y) {
                            const_env.insert(*dst, sum);
                            folded_count += 1;
                            changed_this_iter = true;
                            vec![VmInstruction::LoadConst {
                                dst: *dst,
                                value: sum,
                            }]
                        } else {
                            const_env.remove(dst);
                            vec![inst.clone()]
                        }
                    } else if vb == Some(0) {
                        const_env.remove(dst);
                        folded_count += 1;
                        changed_this_iter = true;
                        if dst == a {
                            Vec::new()
                        } else {
                            vec![VmInstruction::Mov { dst: *dst, src: *a }]
                        }
                    } else if va == Some(0) {
                        const_env.remove(dst);
                        folded_count += 1;
                        changed_this_iter = true;
                        if dst == b {
                            Vec::new()
                        } else {
                            vec![VmInstruction::Mov { dst: *dst, src: *b }]
                        }
                    } else {
                        const_env.remove(dst);
                        vec![inst.clone()]
                    }
                }
                VmInstruction::Sub { dst, a, b } => {
                    let va = const_env.get(a).copied();
                    let vb = const_env.get(b).copied();
                    if let (Some(x), Some(y)) = (va, vb) {
                        if let Some(diff) = x.checked_sub(y) {
                            const_env.insert(*dst, diff);
                            folded_count += 1;
                            changed_this_iter = true;
                            vec![VmInstruction::LoadConst {
                                dst: *dst,
                                value: diff,
                            }]
                        } else {
                            const_env.remove(dst);
                            vec![inst.clone()]
                        }
                    } else if vb == Some(0) {
                        const_env.remove(dst);
                        folded_count += 1;
                        changed_this_iter = true;
                        if dst == a {
                            Vec::new()
                        } else {
                            vec![VmInstruction::Mov { dst: *dst, src: *a }]
                        }
                    } else if a == b {
                        const_env.insert(*dst, 0);
                        folded_count += 1;
                        changed_this_iter = true;
                        vec![VmInstruction::LoadConst {
                            dst: *dst,
                            value: 0,
                        }]
                    } else {
                        const_env.remove(dst);
                        vec![inst.clone()]
                    }
                }
                VmInstruction::Mul { dst, a, b } => {
                    let va = const_env.get(a).copied();
                    let vb = const_env.get(b).copied();
                    if let (Some(x), Some(y)) = (va, vb) {
                        if let Some(prod) = x.checked_mul(y) {
                            const_env.insert(*dst, prod);
                            folded_count += 1;
                            changed_this_iter = true;
                            vec![VmInstruction::LoadConst {
                                dst: *dst,
                                value: prod,
                            }]
                        } else {
                            const_env.remove(dst);
                            vec![inst.clone()]
                        }
                    } else if va == Some(0) || vb == Some(0) {
                        const_env.insert(*dst, 0);
                        folded_count += 1;
                        changed_this_iter = true;
                        vec![VmInstruction::LoadConst {
                            dst: *dst,
                            value: 0,
                        }]
                    } else if vb == Some(1) {
                        const_env.remove(dst);
                        folded_count += 1;
                        changed_this_iter = true;
                        if dst == a {
                            Vec::new()
                        } else {
                            vec![VmInstruction::Mov { dst: *dst, src: *a }]
                        }
                    } else if va == Some(1) {
                        const_env.remove(dst);
                        folded_count += 1;
                        changed_this_iter = true;
                        if dst == b {
                            Vec::new()
                        } else {
                            vec![VmInstruction::Mov { dst: *dst, src: *b }]
                        }
                    } else {
                        const_env.remove(dst);
                        vec![inst.clone()]
                    }
                }
                VmInstruction::DivFloor { dst, a, b } => {
                    let va = const_env.get(a).copied();
                    let vb = const_env.get(b).copied();
                    if let (Some(x), Some(y)) = (va, vb) {
                        if let Some(q) = checked_div_floor_i128(x, y) {
                            const_env.insert(*dst, q);
                            folded_count += 1;
                            changed_this_iter = true;
                            vec![VmInstruction::LoadConst {
                                dst: *dst,
                                value: q,
                            }]
                        } else {
                            const_env.remove(dst);
                            vec![inst.clone()]
                        }
                    } else if vb == Some(1) {
                        const_env.remove(dst);
                        folded_count += 1;
                        changed_this_iter = true;
                        if dst == a {
                            Vec::new()
                        } else {
                            vec![VmInstruction::Mov { dst: *dst, src: *a }]
                        }
                    } else {
                        const_env.remove(dst);
                        vec![inst.clone()]
                    }
                }
                VmInstruction::ModPos { dst, a, b } => {
                    let va = const_env.get(a).copied();
                    let vb = const_env.get(b).copied();
                    if let (Some(x), Some(y)) = (va, vb) {
                        if let Some(r) = checked_mod_pos_i128(x, y) {
                            const_env.insert(*dst, r);
                            folded_count += 1;
                            changed_this_iter = true;
                            vec![VmInstruction::LoadConst {
                                dst: *dst,
                                value: r,
                            }]
                        } else {
                            const_env.remove(dst);
                            vec![inst.clone()]
                        }
                    } else {
                        const_env.remove(dst);
                        vec![inst.clone()]
                    }
                }
                VmInstruction::CmpEq { dst, a, b } => {
                    if let (Some(&x), Some(&y)) = (const_env.get(a), const_env.get(b)) {
                        let res = if x == y { 1 } else { 0 };
                        const_env.insert(*dst, res);
                        folded_count += 1;
                        changed_this_iter = true;
                        vec![VmInstruction::LoadConst {
                            dst: *dst,
                            value: res,
                        }]
                    } else {
                        const_env.remove(dst);
                        vec![inst.clone()]
                    }
                }
                VmInstruction::CmpLt { dst, a, b } => {
                    if let (Some(&x), Some(&y)) = (const_env.get(a), const_env.get(b)) {
                        let res = if x < y { 1 } else { 0 };
                        const_env.insert(*dst, res);
                        folded_count += 1;
                        changed_this_iter = true;
                        vec![VmInstruction::LoadConst {
                            dst: *dst,
                            value: res,
                        }]
                    } else {
                        const_env.remove(dst);
                        vec![inst.clone()]
                    }
                }
                VmInstruction::Jz { cond, target } => match const_env.get(cond).copied() {
                    Some(0) => {
                        folded_count += 1;
                        changed_this_iter = true;
                        vec![VmInstruction::Jmp { target: *target }]
                    }
                    Some(_) => {
                        folded_count += 1;
                        changed_this_iter = true;
                        Vec::new()
                    }
                    None => vec![inst.clone()],
                },
                VmInstruction::Jnz { cond, target } => match const_env.get(cond).copied() {
                    Some(v) if v != 0 => {
                        folded_count += 1;
                        changed_this_iter = true;
                        vec![VmInstruction::Jmp { target: *target }]
                    }
                    Some(_) => {
                        folded_count += 1;
                        changed_this_iter = true;
                        Vec::new()
                    }
                    None => vec![inst.clone()],
                },
                VmInstruction::Call { .. } => {
                    const_env.clear();
                    vec![inst.clone()]
                }
                _ => {
                    if let Some(w) = instruction_write_reg(inst) {
                        const_env.remove(&w);
                    }
                    vec![inst.clone()]
                }
            };
            slots.push(VmInstructionSlotRewrite {
                before: Vec::new(),
                body,
            });
        }

        if changed_this_iter {
            cur = remap_program_instructions(&cur, &slots);
        }

        let liveness = compute_register_liveness(&cur);
        let mut dce_slots = Vec::with_capacity(cur.len());
        let mut dce_changed = false;
        for (pc, inst) in cur.iter().enumerate() {
            if let Some(w) = instruction_write_reg(inst) {
                if is_non_trapping_pure_write(inst) && (liveness.live_out[pc] & (1u16 << w)) == 0 {
                    dce_slots.push(VmInstructionSlotRewrite {
                        before: Vec::new(),
                        body: Vec::new(),
                    });
                    dce_count += 1;
                    dce_changed = true;
                    continue;
                }
            }
            dce_slots.push(VmInstructionSlotRewrite {
                before: Vec::new(),
                body: vec![inst.clone()],
            });
        }

        if dce_changed {
            cur = remap_program_instructions(&cur, &dce_slots);
        }

        if !changed_this_iter && !dce_changed {
            break;
        }
    }

    (
        cur,
        format!("Folded {folded_count} constant/identity ops and eliminated {dce_count} dead pure definitions"),
    )
}

fn is_loop_invariant_instruction(inst: &VmInstruction) -> bool {
    matches!(
        inst,
        VmInstruction::LoadConst { .. }
            | VmInstruction::Syscall {
                syscall: VmSyscall::NumActions,
                ..
            }
    )
}

fn run_pass_hoist_loop_invariants(code: &[VmInstruction]) -> (Vec<VmInstruction>, String) {
    let mut cur = code.to_vec();
    let mut total_hoisted = 0usize;
    let mut total_deduplicated = 0usize;

    for _ in 0..8 {
        let mut loops = detect_natural_loops(&cur);
        if loops.is_empty() {
            break;
        }
        loops.sort_by(|a, b| {
            b.body
                .len()
                .cmp(&a.body.len())
                .then_with(|| a.header.cmp(&b.header))
        });

        let liveness = compute_register_liveness(&cur);
        let call_clobbers = compute_call_clobbered_registers(&cur);
        let mut hoisted_this_iter = false;

        for lp in &loops {
            let header_live_in = liveness.live_in[lp.header];
            // Union transitive CALL-clobbered registers across every CALL inside lp.body
            // so any register written by a reachable callee is never hoisted as loop-invariant.
            let mut loop_call_clobber_mask = 0u16;
            let mut writes_by_reg: BTreeMap<u8, Vec<usize>> = BTreeMap::new();
            for &pc in &lp.body {
                if let VmInstruction::Call { target } = cur[pc] {
                    loop_call_clobber_mask |= call_clobbers.get(&target).copied().unwrap_or(0);
                }
                if let Some(w) = instruction_write_reg(&cur[pc]) {
                    writes_by_reg.entry(w).or_default().push(pc);
                }
            }

            let mut hoist_instructions = Vec::new();
            let mut delete_pcs = BTreeSet::new();

            for reg in 0..(NUM_VM_REGISTERS as u8) {
                let Some(pcs) = writes_by_reg.get(&reg) else {
                    continue;
                };
                if pcs.is_empty()
                    || (header_live_in & (1u16 << reg)) != 0
                    || (loop_call_clobber_mask & (1u16 << reg)) != 0
                {
                    continue;
                }
                let first_inst = &cur[pcs[0]];
                if !is_loop_invariant_instruction(first_inst) {
                    continue;
                }
                if pcs.iter().skip(1).any(|&p| &cur[p] != first_inst) {
                    continue;
                }
                hoist_instructions.push(first_inst.clone());
                for &p in pcs {
                    delete_pcs.insert(p);
                }
                total_hoisted += 1;
                if pcs.len() > 1 {
                    total_deduplicated += pcs.len() - 1;
                }
            }

            if !hoist_instructions.is_empty() {
                let mut slots = Vec::with_capacity(cur.len());
                for (pc, inst) in cur.iter().enumerate() {
                    let body = if delete_pcs.contains(&pc) {
                        Vec::new()
                    } else {
                        vec![inst.clone()]
                    };
                    let before = if pc == lp.header {
                        hoist_instructions.clone()
                    } else {
                        Vec::new()
                    };
                    slots.push(VmInstructionSlotRewrite { before, body });
                }
                cur = remap_program_instructions(&cur, &slots);
                hoisted_this_iter = true;
                break;
            }
        }

        if !hoisted_this_iter {
            break;
        }
    }

    (
        cur,
        format!(
            "Hoisted {total_hoisted} loop-invariant definitions ({total_deduplicated} duplicate loads eliminated)"
        ),
    )
}

#[derive(Clone, Copy, Debug)]
enum VisitedBase {
    Reg(u8),
    Const(i128),
}

#[derive(Clone, Copy, Debug)]
enum VisitedStride {
    One,
    Reg(u8),
    Const(i128),
}

#[derive(Clone, Debug)]
struct VisitedTableLayout {
    base: VisitedBase,
    stride: VisitedStride,
    stride_val: Option<i128>,
    bound_reg: Option<u8>,
    bound_guard_pc: Option<usize>,
    addr_r: u8,
    check_pc: usize,
    after_check_pc: usize,
    mark_pc: usize,
    check_flag_mask: u16,
    disjoint_bound_regs: BTreeSet<u8>,
    table_record_aligned: bool,
    visited_stores_disjoint: bool,
    store_addr_domains: BTreeMap<usize, MemAddrDomain>,
    load_addr_domains: BTreeMap<usize, MemAddrDomain>,
}

/// Returns `true` iff any instruction CFG-reachable from `target` (including nested `Call`s,
/// conditional branches, and tail jumps up to `Ret`/`Halt`) executes a `StoreMem`.
pub fn call_transitively_stores_memory(code: &[VmInstruction], target: usize) -> bool {
    let mut visited = BTreeSet::new();
    let mut queue = Vec::new();
    if target < code.len() && visited.insert(target) {
        queue.push(target);
    }
    let mut head = 0usize;
    while head < queue.len() {
        let pc = queue[head];
        head += 1;
        if matches!(code[pc], VmInstruction::StoreMem { .. }) {
            return true;
        }
        for nxt in instruction_cfg_successors(code, pc) {
            if nxt < code.len() && visited.insert(nxt) {
                queue.push(nxt);
            }
        }
    }
    false
}

/// Four-element prologue value lattice (`Const(v) < Pos < NonNeg < Unknown`) for proving
/// `base >= 0`, `bound >= 0`, `stride >= 1`, and constant loop-entry values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EntryDomain {
    Const(i128),
    Pos,
    NonNeg,
    Unknown,
}

impl EntryDomain {
    fn join(self, other: Self) -> Self {
        if self == other {
            return self;
        }
        if self.is_pos() && other.is_pos() {
            return Self::Pos;
        }
        if self.is_non_neg() && other.is_non_neg() {
            return Self::NonNeg;
        }
        Self::Unknown
    }

    fn is_pos(self) -> bool {
        matches!(self, Self::Pos) || matches!(self, Self::Const(v) if v >= 1)
    }

    fn is_non_neg(self) -> bool {
        matches!(self, Self::Pos | Self::NonNeg) || matches!(self, Self::Const(v) if v >= 0)
    }
}

struct LoopEntryFacts {
    domain: [EntryDomain; NUM_VM_REGISTERS],
    consts: BTreeMap<u8, i128>,
    /// Bitmask of registers proved `0 <= r < budget.max_mem_words` by executing `LoadMem` or
    /// `StoreMem` on `r` along EVERY control-flow path from `pc = 0` to `outer_loop.header`
    /// without subsequently overwriting `r`.
    in_bounds_mask: u16,
    /// Bitmask of registers guaranteed to hold `SYS_START_STATE` along EVERY control-flow path
    /// from `pc = 0` to `outer_loop.header` (used by `R6-CRITICAL-1` to verify `walk != start`).
    start_mask: u16,
    /// Bitmask of registers `r` where `StoreMem [r], start_state` MUST have executed on EVERY
    /// control-flow path from `pc = 0` to `outer_loop.header` without modifying `r` or clobbering
    /// `mem[r]` with any non-start store (proving `q[0] == start_state` on loop entry for `7C`).
    must_stored_start_regs: u16,
    /// `true` iff EVERY CFG-reachable `StoreMem` before `outer_loop.header` (including out-of-order
    /// prologue blocks and calls) writes either `start_state` or a strictly negative constant `< 0`
    /// (preventing prologue poisoning of `parent[start_state]` for `7C`).
    prologue_only_start_or_neg_stores: bool,
    /// If `aligned_with[r] == Some((base_r, m))` (`m >= 1`), then along every path to
    /// `outer_loop.header`, `r == base_r + k * m` for some integer `k`, proving state-table
    /// record offsets `0..m` never spill across `r` when `base_r + s * m < r`.
    aligned_with: [Option<(u8, i128)>; NUM_VM_REGISTERS],
}

#[derive(Clone, Copy)]
struct EntryAbsState {
    dom: [EntryDomain; NUM_VM_REGISTERS],
    ib: u16,
    start_mask: u16,
    must_stored_start: u16,
    prologue_only_start_or_neg_stores: bool,
    mul_of: [Option<i128>; NUM_VM_REGISTERS],
    aligned: [Option<(u8, i128)>; NUM_VM_REGISTERS],
    /// If `offset_from[r] == Some((base_r, off))`, then `r == base_r + off` (exact offset for
    /// proving prologue `StoreMem [q_base + 1], -1` cannot clobber `q_base + 0`).
    offset_from: [Option<(u8, i128)>; NUM_VM_REGISTERS],
}

/// Branch-sensitive forward abstract interpretation from `pc = 0` to `outer_loop.header`
/// (outside `outer_loop.body`), computing exact constants, non-negativity (`>= 0`), positivity
/// (`>= 1`), stride-alignment, `must_stored_start_regs`, and memory-dereference in-bounds proofs.
fn compute_loop_entry_facts(
    code: &[VmInstruction],
    outer_loop: &VmNaturalLoop,
    call_clobbers: &BTreeMap<usize, u16>,
) -> LoopEntryFacts {
    let n = code.len();
    if outer_loop.header == 0 {
        let mut consts = BTreeMap::new();
        for r in 0..(NUM_VM_REGISTERS as u8) {
            consts.insert(r, 0);
        }
        return LoopEntryFacts {
            domain: [EntryDomain::Const(0); NUM_VM_REGISTERS],
            consts,
            in_bounds_mask: 0,
            start_mask: 0,
            must_stored_start_regs: 0,
            prologue_only_start_or_neg_stores: true,
            aligned_with: [None; NUM_VM_REGISTERS],
        };
    }

    let jump_targets = collect_jump_targets(code);
    let mut state_in: Vec<Option<EntryAbsState>> = vec![None; n];
    state_in[0] = Some(EntryAbsState {
        dom: [EntryDomain::Const(0); NUM_VM_REGISTERS],
        ib: 0u16,
        start_mask: 0u16,
        must_stored_start: 0u16,
        prologue_only_start_or_neg_stores: true,
        mul_of: [None; NUM_VM_REGISTERS],
        aligned: [None; NUM_VM_REGISTERS],
        offset_from: [None; NUM_VM_REGISTERS],
    });

    let mut work = std::collections::VecDeque::new();
    let mut in_work = BTreeSet::new();
    work.push_back(0usize);
    in_work.insert(0usize);

    let merge_into =
        |state_in: &mut [Option<EntryAbsState>], target_idx: usize, inc: &EntryAbsState| -> bool {
            match &mut state_in[target_idx] {
                None => {
                    state_in[target_idx] = Some(*inc);
                    true
                }
                Some(existing) => {
                    let mut changed = false;
                    for r in 0..NUM_VM_REGISTERS {
                        let joined = existing.dom[r].join(inc.dom[r]);
                        if joined != existing.dom[r] {
                            existing.dom[r] = joined;
                            changed = true;
                        }
                        let jm = if existing.mul_of[r] == inc.mul_of[r] {
                            existing.mul_of[r]
                        } else {
                            None
                        };
                        if jm != existing.mul_of[r] {
                            existing.mul_of[r] = jm;
                            changed = true;
                        }
                        let ja = if existing.aligned[r] == inc.aligned[r] {
                            existing.aligned[r]
                        } else {
                            None
                        };
                        if ja != existing.aligned[r] {
                            existing.aligned[r] = ja;
                            changed = true;
                        }
                        let jo = if existing.offset_from[r] == inc.offset_from[r] {
                            existing.offset_from[r]
                        } else {
                            None
                        };
                        if jo != existing.offset_from[r] {
                            existing.offset_from[r] = jo;
                            changed = true;
                        }
                    }
                    let next_ib = existing.ib & inc.ib;
                    if next_ib != existing.ib {
                        existing.ib = next_ib;
                        changed = true;
                    }
                    let next_sm = existing.start_mask & inc.start_mask;
                    if next_sm != existing.start_mask {
                        existing.start_mask = next_sm;
                        changed = true;
                    }
                    let next_mss = existing.must_stored_start & inc.must_stored_start;
                    if next_mss != existing.must_stored_start {
                        existing.must_stored_start = next_mss;
                        changed = true;
                    }
                    let next_ps = existing.prologue_only_start_or_neg_stores
                        && inc.prologue_only_start_or_neg_stores;
                    if next_ps != existing.prologue_only_start_or_neg_stores {
                        existing.prologue_only_start_or_neg_stores = next_ps;
                        changed = true;
                    }
                    changed
                }
            }
        };

    while let Some(pc) = work.pop_front() {
        in_work.remove(&pc);
        if pc == outer_loop.header || outer_loop.body.contains(&pc) {
            continue;
        }
        let Some(cur) = state_in[pc] else {
            continue;
        };
        let mut out = cur;
        let inst = &code[pc];

        let clear_deps = |aligned: &mut [Option<(u8, i128)>; NUM_VM_REGISTERS],
                          offset_from: &mut [Option<(u8, i128)>; NUM_VM_REGISTERS],
                          w: u8| {
            for slot in aligned.iter_mut() {
                if matches!(*slot, Some((base_r, _)) if base_r == w) {
                    *slot = None;
                }
            }
            for slot in offset_from.iter_mut() {
                if matches!(*slot, Some((base_r, _)) if base_r == w) {
                    *slot = None;
                }
            }
        };

        match inst {
            VmInstruction::LoadConst { dst, value } => {
                let d = *dst as usize;
                out.dom[d] = EntryDomain::Const(*value);
                out.ib &= !(1u16 << *dst);
                out.start_mask &= !(1u16 << *dst);
                out.must_stored_start &= !(1u16 << *dst);
                out.mul_of[d] = None;
                out.aligned[d] = None;
                out.offset_from[d] = None;
                clear_deps(&mut out.aligned, &mut out.offset_from, *dst);
            }
            VmInstruction::Mov { dst, src } => {
                let d = *dst as usize;
                let s = *src as usize;
                out.dom[d] = cur.dom[s];
                if (cur.ib & (1u16 << *src)) != 0 {
                    out.ib |= 1u16 << *dst;
                } else {
                    out.ib &= !(1u16 << *dst);
                }
                if (cur.start_mask & (1u16 << *src)) != 0 {
                    out.start_mask |= 1u16 << *dst;
                } else {
                    out.start_mask &= !(1u16 << *dst);
                }
                if (cur.must_stored_start & (1u16 << *src)) != 0 {
                    out.must_stored_start |= 1u16 << *dst;
                } else {
                    out.must_stored_start &= !(1u16 << *dst);
                }
                out.mul_of[d] = cur.mul_of[s];
                out.aligned[d] = cur.aligned[s];
                out.offset_from[d] = cur.offset_from[s];
                if *dst != *src {
                    clear_deps(&mut out.aligned, &mut out.offset_from, *dst);
                }
            }
            VmInstruction::Add { dst, a, b } => {
                let d = *dst as usize;
                let ia = *a as usize;
                let ib_idx = *b as usize;
                out.dom[d] = match (cur.dom[ia], cur.dom[ib_idx]) {
                    (EntryDomain::Const(x), EntryDomain::Const(y)) => {
                        x.checked_add(y).map_or(EntryDomain::Unknown, EntryDomain::Const)
                    }
                    (x, y) if (x.is_pos() && y.is_non_neg()) || (x.is_non_neg() && y.is_pos()) => {
                        EntryDomain::Pos
                    }
                    (x, y) if x.is_non_neg() && y.is_non_neg() => EntryDomain::NonNeg,
                    _ => EntryDomain::Unknown,
                };
                out.ib &= !(1u16 << *dst);
                let preserves_start = ((cur.start_mask & (1u16 << *a)) != 0
                    && matches!(cur.dom[ib_idx], EntryDomain::Const(0)))
                    || ((cur.start_mask & (1u16 << *b)) != 0
                        && matches!(cur.dom[ia], EntryDomain::Const(0)));
                if preserves_start {
                    out.start_mask |= 1u16 << *dst;
                } else {
                    out.start_mask &= !(1u16 << *dst);
                }
                out.must_stored_start &= !(1u16 << *dst);
                out.mul_of[d] = match (cur.mul_of[ia], cur.mul_of[ib_idx]) {
                    (Some(m1), Some(m2))
                        if m1 == m2 && cur.dom[ia].is_pos() && cur.dom[ib_idx].is_pos() =>
                    {
                        Some(m1)
                    }
                    _ => None,
                };
                let next_aligned = if let Some(m) = cur.mul_of[ia] {
                    if *b != *dst {
                        Some((*b, m))
                    } else {
                        None
                    }
                } else if let Some(m) = cur.mul_of[ib_idx] {
                    if *a != *dst {
                        Some((*a, m))
                    } else {
                        None
                    }
                } else {
                    None
                };
                let next_off = match (cur.dom[ia], cur.dom[ib_idx]) {
                    (_, EntryDomain::Const(c)) if *a != *dst => Some((*a, c)),
                    (_, EntryDomain::Const(c)) => match cur.offset_from[ia] {
                        Some((br, off)) if br != *dst => off.checked_add(c).map(|no| (br, no)),
                        _ => None,
                    },
                    (EntryDomain::Const(c), _) if *b != *dst => Some((*b, c)),
                    (EntryDomain::Const(c), _) => match cur.offset_from[ib_idx] {
                        Some((br, off)) if br != *dst => off.checked_add(c).map(|no| (br, no)),
                        _ => None,
                    },
                    _ => None,
                };
                clear_deps(&mut out.aligned, &mut out.offset_from, *dst);
                out.aligned[d] = next_aligned;
                out.offset_from[d] = next_off;
            }
            VmInstruction::Sub { dst, a, b } => {
                let d = *dst as usize;
                out.dom[d] = match (cur.dom[*a as usize], cur.dom[*b as usize]) {
                    (EntryDomain::Const(x), EntryDomain::Const(y)) => {
                        x.checked_sub(y).map_or(EntryDomain::Unknown, EntryDomain::Const)
                    }
                    _ => EntryDomain::Unknown,
                };
                out.ib &= !(1u16 << *dst);
                out.start_mask &= !(1u16 << *dst);
                out.must_stored_start &= !(1u16 << *dst);
                out.mul_of[d] = None;
                out.aligned[d] = None;
                out.offset_from[d] = None;
                clear_deps(&mut out.aligned, &mut out.offset_from, *dst);
            }
            VmInstruction::Mul { dst, a, b } => {
                let d = *dst as usize;
                let ia = *a as usize;
                let ib_idx = *b as usize;
                out.dom[d] = match (cur.dom[ia], cur.dom[ib_idx]) {
                    (EntryDomain::Const(x), EntryDomain::Const(y)) => {
                        x.checked_mul(y).map_or(EntryDomain::Unknown, EntryDomain::Const)
                    }
                    (x, y) if x.is_pos() && y.is_pos() => EntryDomain::Pos,
                    (x, y) if x.is_non_neg() && y.is_non_neg() => EntryDomain::NonNeg,
                    _ => EntryDomain::Unknown,
                };
                out.ib &= !(1u16 << *dst);
                let preserves_start = ((cur.start_mask & (1u16 << *a)) != 0
                    && matches!(cur.dom[ib_idx], EntryDomain::Const(1)))
                    || ((cur.start_mask & (1u16 << *b)) != 0
                        && matches!(cur.dom[ia], EntryDomain::Const(1)));
                if preserves_start {
                    out.start_mask |= 1u16 << *dst;
                } else {
                    out.start_mask &= !(1u16 << *dst);
                }
                out.must_stored_start &= !(1u16 << *dst);
                // R5-CRITICAL-3: Only record `mul_of = Some(m)` when the OTHER operand is provably
                // strictly positive (`EntryDomain::Pos`, i.e., `>= 1`), guaranteeing `a * b >= m >= 1`
                // so `Add(base_r, dst)` strictly satisfies `bound_r = base_r + k * m > base_r`!
                out.mul_of[d] = match (cur.dom[ia], cur.dom[ib_idx]) {
                    (x, EntryDomain::Const(m)) if m >= 1 && x.is_pos() => Some(m),
                    (EntryDomain::Const(m), y) if m >= 1 && y.is_pos() => Some(m),
                    _ => match (cur.mul_of[ia], cur.dom[ib_idx]) {
                        (Some(m), y) if y.is_pos() => Some(m),
                        _ => match (cur.mul_of[ib_idx], cur.dom[ia]) {
                            (Some(m), x) if x.is_pos() => Some(m),
                            _ => None,
                        },
                    },
                };
                out.aligned[d] = None;
                out.offset_from[d] = None;
                clear_deps(&mut out.aligned, &mut out.offset_from, *dst);
            }
            VmInstruction::DivFloor { dst, a, b } => {
                let d = *dst as usize;
                out.dom[d] = match (cur.dom[*a as usize], cur.dom[*b as usize]) {
                    (EntryDomain::Const(x), EntryDomain::Const(y)) if y != 0 => {
                        checked_div_floor_i128(x, y)
                            .map_or(EntryDomain::Unknown, EntryDomain::Const)
                    }
                    (x, y) if x.is_non_neg() && y.is_non_neg() => EntryDomain::NonNeg,
                    _ => EntryDomain::Unknown,
                };
                out.ib &= !(1u16 << *dst);
                out.start_mask &= !(1u16 << *dst);
                out.must_stored_start &= !(1u16 << *dst);
                out.mul_of[d] = None;
                out.aligned[d] = None;
                out.offset_from[d] = None;
                clear_deps(&mut out.aligned, &mut out.offset_from, *dst);
            }
            VmInstruction::ModPos { dst, a, b } => {
                let d = *dst as usize;
                out.dom[d] = match (cur.dom[*a as usize], cur.dom[*b as usize]) {
                    (EntryDomain::Const(x), EntryDomain::Const(y)) if y != 0 => {
                        checked_mod_pos_i128(x, y)
                            .map_or(EntryDomain::Unknown, EntryDomain::Const)
                    }
                    _ => EntryDomain::NonNeg,
                };
                out.ib &= !(1u16 << *dst);
                out.start_mask &= !(1u16 << *dst);
                out.must_stored_start &= !(1u16 << *dst);
                out.mul_of[d] = None;
                out.aligned[d] = None;
                out.offset_from[d] = None;
                clear_deps(&mut out.aligned, &mut out.offset_from, *dst);
            }
            VmInstruction::CmpEq { dst, a, b } => {
                let d = *dst as usize;
                out.dom[d] = match (cur.dom[*a as usize], cur.dom[*b as usize]) {
                    (EntryDomain::Const(x), EntryDomain::Const(y)) => {
                        EntryDomain::Const(if x == y { 1 } else { 0 })
                    }
                    _ => EntryDomain::NonNeg,
                };
                out.ib &= !(1u16 << *dst);
                out.start_mask &= !(1u16 << *dst);
                out.must_stored_start &= !(1u16 << *dst);
                out.mul_of[d] = None;
                out.aligned[d] = None;
                out.offset_from[d] = None;
                clear_deps(&mut out.aligned, &mut out.offset_from, *dst);
            }
            VmInstruction::CmpLt { dst, a, b } => {
                let d = *dst as usize;
                out.dom[d] = match (cur.dom[*a as usize], cur.dom[*b as usize]) {
                    (EntryDomain::Const(x), EntryDomain::Const(y)) => {
                        EntryDomain::Const(if x < y { 1 } else { 0 })
                    }
                    _ => EntryDomain::NonNeg,
                };
                out.ib &= !(1u16 << *dst);
                out.start_mask &= !(1u16 << *dst);
                out.must_stored_start &= !(1u16 << *dst);
                out.mul_of[d] = None;
                out.aligned[d] = None;
                out.offset_from[d] = None;
                clear_deps(&mut out.aligned, &mut out.offset_from, *dst);
            }
            VmInstruction::LoadMem { dst, addr_reg } => {
                // Continuing past LoadMem proves 0 <= addr_reg < budget.max_mem_words
                out.ib |= 1u16 << *addr_reg;
                if out.dom[*addr_reg as usize] == EntryDomain::Unknown {
                    out.dom[*addr_reg as usize] = EntryDomain::NonNeg;
                }
                let d = *dst as usize;
                out.dom[d] = EntryDomain::Unknown;
                out.ib &= !(1u16 << *dst);
                out.start_mask &= !(1u16 << *dst);
                out.must_stored_start &= !(1u16 << *dst);
                out.mul_of[d] = None;
                out.aligned[d] = None;
                out.offset_from[d] = None;
                clear_deps(&mut out.aligned, &mut out.offset_from, *dst);
            }
            VmInstruction::StoreMem { addr_reg, src } => {
                // Continuing past StoreMem proves 0 <= addr_reg < budget.max_mem_words
                out.ib |= 1u16 << *addr_reg;
                if out.dom[*addr_reg as usize] == EntryDomain::Unknown {
                    out.dom[*addr_reg as usize] = EntryDomain::NonNeg;
                }
                let is_start = (cur.start_mask & (1u16 << *src)) != 0;
                let is_neg = matches!(cur.dom[*src as usize], EntryDomain::Const(v) if v < 0);
                if !is_start && !is_neg {
                    out.prologue_only_start_or_neg_stores = false;
                }
                if is_start {
                    out.must_stored_start |= 1u16 << *addr_reg;
                } else {
                    // Non-start store clears `must_stored_start` for every register `b` unless
                    // `addr_reg` is statically proved strictly distinct from `b` (non-zero offset
                    // from `b`, or distinct known constants).
                    for b in 0..(NUM_VM_REGISTERS as u8) {
                        if (out.must_stored_start & (1u16 << b)) == 0 {
                            continue;
                        }
                        let provably_disjoint = matches!(
                            cur.offset_from[*addr_reg as usize],
                            Some((base_r, off)) if base_r == b && off != 0
                        ) || matches!(
                            cur.offset_from[b as usize],
                            Some((base_r, off)) if base_r == *addr_reg && off != 0
                        ) || matches!(
                            (
                                cur.offset_from[*addr_reg as usize],
                                cur.offset_from[b as usize]
                            ),
                            (Some((base_a, off_a)), Some((base_b, off_b)))
                                if base_a == base_b && off_a != off_b
                        ) || matches!(
                            (cur.dom[*addr_reg as usize], cur.dom[b as usize]),
                            (EntryDomain::Const(a_c), EntryDomain::Const(b_c)) if a_c != b_c
                        );
                        if !provably_disjoint {
                            out.must_stored_start &= !(1u16 << b);
                        }
                    }
                }
            }
            VmInstruction::Syscall {
                syscall: VmSyscall::StartState,
                dst,
                ..
            } => {
                let d = *dst as usize;
                out.dom[d] = EntryDomain::Unknown;
                out.ib &= !(1u16 << *dst);
                out.start_mask |= 1u16 << *dst;
                out.must_stored_start &= !(1u16 << *dst);
                out.mul_of[d] = None;
                out.aligned[d] = None;
                out.offset_from[d] = None;
                clear_deps(&mut out.aligned, &mut out.offset_from, *dst);
            }
            VmInstruction::Call { target } => {
                // R4-CRITICAL-2: Merge caller state into callee target AND enqueue target so
                // non-returning callees jumping back into pre-header / outer_loop are analyzed!
                if *target == outer_loop.header {
                    let _ = merge_into(&mut state_in, outer_loop.header, &cur);
                } else if *target < n
                    && !outer_loop.body.contains(target)
                    && merge_into(&mut state_in, *target, &cur)
                    && in_work.insert(*target)
                {
                    work.push_back(*target);
                }
                if call_transitively_stores_memory(code, *target) {
                    out.must_stored_start = 0;
                    out.prologue_only_start_or_neg_stores = false;
                }
                let clobber = call_clobbers.get(target).copied().unwrap_or(0);
                for r in 0..NUM_VM_REGISTERS {
                    if (clobber & (1u16 << r)) != 0 {
                        out.dom[r] = EntryDomain::Unknown;
                        out.ib &= !(1u16 << r);
                        out.start_mask &= !(1u16 << r);
                        out.must_stored_start &= !(1u16 << r);
                        out.mul_of[r] = None;
                        out.aligned[r] = None;
                        out.offset_from[r] = None;
                        clear_deps(&mut out.aligned, &mut out.offset_from, r as u8);
                    }
                }
            }
            _ => {
                if let Some(w) = instruction_write_reg(inst) {
                    let d = w as usize;
                    out.dom[d] = EntryDomain::Unknown;
                    out.ib &= !(1u16 << w);
                    out.start_mask &= !(1u16 << w);
                    out.must_stored_start &= !(1u16 << w);
                    out.mul_of[d] = None;
                    out.aligned[d] = None;
                    out.offset_from[d] = None;
                    clear_deps(&mut out.aligned, &mut out.offset_from, w);
                }
            }
        }

        // Branch-sensitive refinement for `CmpLt cond, a, b; Jz/Jnz cond, target`:
        // on the edge where `a < b` holds, if `a >= 0` then `b > a >= 0` (`Pos`).
        // R4-CRITICAL-1: Require `*target != pc + 1` on BOTH `Jz` and `Jnz` so degenerate
        // branches whose taken target equals fallthrough never forge `EntryDomain::Pos`!
        let mut lt_true_edge: Option<(usize, u8)> = None;
        if pc > 0 && !jump_targets.contains(&pc) {
            if let VmInstruction::CmpLt {
                dst: lt_dst,
                a: lt_a,
                b: lt_b,
            } = code[pc - 1]
            {
                if cur.dom[lt_a as usize].is_non_neg() && lt_dst != lt_a && lt_dst != lt_b {
                    match inst {
                        VmInstruction::Jz { cond, target }
                            if *cond == lt_dst && pc + 1 < n && *target != pc + 1 =>
                        {
                            lt_true_edge = Some((pc + 1, lt_b));
                        }
                        VmInstruction::Jnz { cond, target }
                            if *cond == lt_dst && *target != pc + 1 =>
                        {
                            lt_true_edge = Some((*target, lt_b));
                        }
                        _ => {}
                    }
                }
            }
        }

        let next_pcs = if matches!(inst, VmInstruction::Call { .. }) {
            if pc + 1 < n {
                vec![pc + 1]
            } else {
                Vec::new()
            }
        } else {
            instruction_cfg_successors(code, pc)
        };

        for nxt in next_pcs {
            let mut edge_state = out;
            if let Some((true_pc, b_reg)) = lt_true_edge {
                if nxt == true_pc
                    && matches!(
                        edge_state.dom[b_reg as usize],
                        EntryDomain::Unknown | EntryDomain::NonNeg
                    )
                {
                    edge_state.dom[b_reg as usize] = EntryDomain::Pos;
                }
            }
            if nxt == outer_loop.header {
                let _ = merge_into(&mut state_in, outer_loop.header, &edge_state);
            } else if !outer_loop.body.contains(&nxt)
                && merge_into(&mut state_in, nxt, &edge_state)
                && in_work.insert(nxt)
            {
                work.push_back(nxt);
            }
        }
    }

    let final_state = state_in[outer_loop.header].unwrap_or(EntryAbsState {
        dom: [EntryDomain::Unknown; NUM_VM_REGISTERS],
        ib: 0u16,
        start_mask: 0u16,
        must_stored_start: 0u16,
        prologue_only_start_or_neg_stores: false,
        mul_of: [None; NUM_VM_REGISTERS],
        aligned: [None; NUM_VM_REGISTERS],
        offset_from: [None; NUM_VM_REGISTERS],
    });
    let mut consts = BTreeMap::new();
    for r in 0..(NUM_VM_REGISTERS as u8) {
        if let EntryDomain::Const(v) = final_state.dom[r as usize] {
            consts.insert(r, v);
        }
    }
    LoopEntryFacts {
        domain: final_state.dom,
        consts,
        in_bounds_mask: final_state.ib,
        start_mask: final_state.start_mask,
        must_stored_start_regs: final_state.must_stored_start,
        prologue_only_start_or_neg_stores: final_state.prologue_only_start_or_neg_stores,
        aligned_with: final_state.aligned,
    }
}

/// Finite-height abstract memory-address domain used to prove non-aliasing of every
/// `StoreMem` inside `outer_loop.body` against the visited status slots (`offset 0 < bound`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MemAddrDomain {
    Const(i128),
    NonNeg,
    VisitedRecordOffset(i128),
    AtLeastBound,
    Unknown,
}

impl MemAddrDomain {
    fn join(self, other: Self) -> Self {
        if self == other {
            return self;
        }
        match (self, other) {
            (Self::Const(a), Self::Const(b)) if a >= 0 && b >= 0 => Self::NonNeg,
            (Self::Const(a), Self::NonNeg) | (Self::NonNeg, Self::Const(a)) if a >= 0 => {
                Self::NonNeg
            }
            _ => Self::Unknown,
        }
    }

    fn is_non_neg(self) -> bool {
        matches!(self, Self::NonNeg) || matches!(self, Self::Const(v) if v >= 0)
    }
}

/// Greatest fixed-point set of registers provably `>= 0` throughout `outer_loop.body`.
/// Relies on VM checked `i128` arithmetic trapping overflow (so `Add`/`Mul` of non-negative
/// registers never wraps negative).
fn compute_loop_non_neg_regs(
    code: &[VmInstruction],
    outer_loop: &VmNaturalLoop,
    entry_facts: &LoopEntryFacts,
    call_clobbers: &BTreeMap<usize, u16>,
) -> BTreeSet<u8> {
    let mut non_neg = BTreeSet::new();
    for r in 0..(NUM_VM_REGISTERS as u8) {
        if entry_facts.domain[r as usize].is_non_neg() {
            non_neg.insert(r);
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        for &pc in &outer_loop.body {
            let inst = &code[pc];
            if let VmInstruction::Call { target } = inst {
                let mask = call_clobbers.get(target).copied().unwrap_or(0);
                for r in 0..(NUM_VM_REGISTERS as u8) {
                    if (mask & (1u16 << r)) != 0 && non_neg.remove(&r) {
                        changed = true;
                    }
                }
                continue;
            }
            if let Some(w) = instruction_write_reg(inst) {
                if !non_neg.contains(&w) {
                    continue;
                }
                let preserves = match inst {
                    VmInstruction::LoadConst { value, .. } => *value >= 0,
                    VmInstruction::Mov { src, .. } => non_neg.contains(src),
                    VmInstruction::Add { a, b, .. }
                    | VmInstruction::Mul { a, b, .. }
                    | VmInstruction::DivFloor { a, b, .. } => {
                        non_neg.contains(a) && non_neg.contains(b)
                    }
                    VmInstruction::ModPos { .. }
                    | VmInstruction::CmpEq { .. }
                    | VmInstruction::CmpLt { .. } => true,
                    _ => false,
                };
                if !preserves {
                    non_neg.remove(&w);
                    changed = true;
                }
            }
        }
    }
    non_neg
}

/// Sound forward abstract interpretation over `outer_loop.body` verifying that:
/// 1. No `Call` in `outer_loop.body` transitively executes `StoreMem`.
/// 2. Every `StoreMem` in `outer_loop.body` other than the single visited-mark store `mark_pc`
///    is statically proved disjoint from ALL visited status slots (`base + s * stride`):
///    - either `VisitedRecordOffset(off)` with `1 <= off < stride_val` (auxiliary record fields
///      such as `parent`/`act`/`g`, strictly non-zero modulo `stride_val`), OR
///    - `AtLeastBound` (strictly in a disjoint region `>= bound` above the visited table).
/// Returns `Some(store_addr_domains)` mapping each non-mark `StoreMem` PC to its verified
/// `MemAddrDomain`, or `None` if ANY `StoreMem` cannot be statically proved disjoint.
fn verify_outer_loop_stores_disjoint(
    code: &[VmInstruction],
    outer_loop: &VmNaturalLoop,
    check_pc: usize,
    mark_pc: usize,
    addr_r: u8,
    stride_const: Option<i128>,
    disjoint_bound_regs: &BTreeSet<u8>,
    invariant_regs: &BTreeSet<u8>,
    entry_facts: &LoopEntryFacts,
    call_clobbers: &BTreeMap<usize, u16>,
) -> Option<(BTreeMap<usize, MemAddrDomain>, BTreeMap<usize, MemAddrDomain>)> {
    for &pc in &outer_loop.body {
        if let VmInstruction::Call { target } = code[pc] {
            if call_transitively_stores_memory(code, target) {
                return None;
            }
        }
    }

    let loop_non_neg = compute_loop_non_neg_regs(code, outer_loop, entry_facts, call_clobbers);

    let mut init_state = [MemAddrDomain::Unknown; NUM_VM_REGISTERS];
    for r in 0..(NUM_VM_REGISTERS as u8) {
        init_state[r as usize] = if disjoint_bound_regs.contains(&r) {
            MemAddrDomain::AtLeastBound
        } else if invariant_regs.contains(&r) {
            if let Some(&v) = entry_facts.consts.get(&r) {
                MemAddrDomain::Const(v)
            } else if loop_non_neg.contains(&r) {
                MemAddrDomain::NonNeg
            } else {
                MemAddrDomain::Unknown
            }
        } else if loop_non_neg.contains(&r) {
            MemAddrDomain::NonNeg
        } else {
            MemAddrDomain::Unknown
        };
    }

    let mut state_in: BTreeMap<usize, [MemAddrDomain; NUM_VM_REGISTERS]> = BTreeMap::new();
    state_in.insert(outer_loop.header, init_state);
    let mut work = std::collections::VecDeque::new();
    let mut in_work = BTreeSet::new();
    work.push_back(outer_loop.header);
    in_work.insert(outer_loop.header);

    while let Some(pc) = work.pop_front() {
        in_work.remove(&pc);
        let Some(&cur_state) = state_in.get(&pc) else {
            continue;
        };
        let mut out = cur_state;
        // At check_pc, detect_visited_table_layout proved addr_r holds base + cur * stride
        // and flag_r != addr_r, so addr_r survives LoadMem with VisitedRecordOffset(0).
        if pc == check_pc {
            out[addr_r as usize] = MemAddrDomain::VisitedRecordOffset(0);
        }

        let inst = &code[pc];
        match inst {
            VmInstruction::LoadConst { dst, value } => {
                out[*dst as usize] = MemAddrDomain::Const(*value);
            }
            VmInstruction::Mov { dst, src } => {
                out[*dst as usize] = out[*src as usize];
            }
            VmInstruction::Add { dst, a, b } => {
                let da = out[*a as usize];
                let db = out[*b as usize];
                out[*dst as usize] = match (da, db) {
                    (MemAddrDomain::Const(x), MemAddrDomain::Const(y)) => {
                        x.checked_add(y).map_or(MemAddrDomain::Unknown, MemAddrDomain::Const)
                    }
                    (MemAddrDomain::VisitedRecordOffset(off), MemAddrDomain::Const(c))
                    | (MemAddrDomain::Const(c), MemAddrDomain::VisitedRecordOffset(off)) => off
                        .checked_add(c)
                        .map_or(MemAddrDomain::Unknown, MemAddrDomain::VisitedRecordOffset),
                    (MemAddrDomain::AtLeastBound, x) | (x, MemAddrDomain::AtLeastBound)
                        if x.is_non_neg() =>
                    {
                        MemAddrDomain::AtLeastBound
                    }
                    (x, y) if x.is_non_neg() && y.is_non_neg() => MemAddrDomain::NonNeg,
                    _ => MemAddrDomain::Unknown,
                };
            }
            VmInstruction::Sub { dst, a, b } => {
                out[*dst as usize] = match (out[*a as usize], out[*b as usize]) {
                    (MemAddrDomain::Const(x), MemAddrDomain::Const(y)) => {
                        x.checked_sub(y).map_or(MemAddrDomain::Unknown, MemAddrDomain::Const)
                    }
                    _ => MemAddrDomain::Unknown,
                };
            }
            VmInstruction::Mul { dst, a, b } => {
                let da = out[*a as usize];
                let db = out[*b as usize];
                out[*dst as usize] = match (da, db) {
                    (MemAddrDomain::Const(x), MemAddrDomain::Const(y)) => {
                        x.checked_mul(y).map_or(MemAddrDomain::Unknown, MemAddrDomain::Const)
                    }
                    (x, y) if x.is_non_neg() && y.is_non_neg() => MemAddrDomain::NonNeg,
                    _ => MemAddrDomain::Unknown,
                };
            }
            VmInstruction::DivFloor { dst, a, b } => {
                let da = out[*a as usize];
                let db = out[*b as usize];
                out[*dst as usize] = match (da, db) {
                    (MemAddrDomain::Const(x), MemAddrDomain::Const(y)) if y != 0 => {
                        checked_div_floor_i128(x, y)
                            .map_or(MemAddrDomain::Unknown, MemAddrDomain::Const)
                    }
                    (x, y) if x.is_non_neg() && y.is_non_neg() => MemAddrDomain::NonNeg,
                    _ => MemAddrDomain::Unknown,
                };
            }
            VmInstruction::ModPos { dst, a, b } => {
                out[*dst as usize] = match (out[*a as usize], out[*b as usize]) {
                    (MemAddrDomain::Const(x), MemAddrDomain::Const(y)) if y != 0 => {
                        checked_mod_pos_i128(x, y)
                            .map_or(MemAddrDomain::Unknown, MemAddrDomain::Const)
                    }
                    _ => MemAddrDomain::NonNeg,
                };
            }
            VmInstruction::CmpEq { dst, .. } | VmInstruction::CmpLt { dst, .. } => {
                out[*dst as usize] = MemAddrDomain::NonNeg;
            }
            VmInstruction::Call { target } => {
                let mask = call_clobbers.get(target).copied().unwrap_or(0);
                for r in 0..NUM_VM_REGISTERS {
                    if (mask & (1u16 << r)) != 0 {
                        out[r] = MemAddrDomain::Unknown;
                    }
                }
            }
            _ => {
                if let Some(w) = instruction_write_reg(inst) {
                    out[w as usize] = MemAddrDomain::Unknown;
                }
            }
        }

        let succs = if matches!(inst, VmInstruction::Call { .. }) {
            if pc + 1 < code.len() {
                vec![pc + 1]
            } else {
                Vec::new()
            }
        } else {
            instruction_cfg_successors(code, pc)
        };

        for nxt in succs {
            if !outer_loop.body.contains(&nxt) {
                continue;
            }
            let mut changed = false;
            match state_in.get_mut(&nxt) {
                None => {
                    state_in.insert(nxt, out);
                    changed = true;
                }
                Some(existing) => {
                    for r in 0..NUM_VM_REGISTERS {
                        let joined = existing[r].join(out[r]);
                        if joined != existing[r] {
                            existing[r] = joined;
                            changed = true;
                        }
                    }
                }
            }
            if changed && in_work.insert(nxt) {
                work.push_back(nxt);
            }
        }
    }

    let mut store_addr_domains = BTreeMap::new();
    let mut load_addr_domains = BTreeMap::new();
    for &op_pc in &outer_loop.body {
        if let VmInstruction::LoadMem { addr_reg, .. } = code[op_pc] {
            let dom = state_in
                .get(&op_pc)
                .map(|st| st[addr_reg as usize])
                .unwrap_or(MemAddrDomain::Unknown);
            load_addr_domains.insert(op_pc, dom);
        }
        if op_pc == mark_pc {
            continue;
        }
        if let VmInstruction::StoreMem { addr_reg, .. } = code[op_pc] {
            let st = state_in.get(&op_pc)?;
            let dom = st[addr_reg as usize];
            let disjoint = match dom {
                MemAddrDomain::AtLeastBound => true,
                MemAddrDomain::VisitedRecordOffset(off) => {
                    stride_const.map_or(false, |s| s >= 2 && off >= 1 && off < s)
                }
                _ => false,
            };
            if !disjoint {
                return None;
            }
            store_addr_domains.insert(op_pc, dom);
        }
    }

    Some((store_addr_domains, load_addr_domains))
}

/// Returns `true` iff every path inside `outer_loop.body` from `outer_loop.header` to `target`
/// passes through `dom_pc` (exact dominance inside `outer_loop.body`).
fn dominates_in_loop(
    code: &[VmInstruction],
    outer_loop: &VmNaturalLoop,
    dom_pc: usize,
    target: usize,
) -> bool {
    if dom_pc == outer_loop.header {
        return true;
    }
    if target == outer_loop.header {
        return false;
    }
    let mut visited = BTreeSet::new();
    let mut queue = Vec::new();
    visited.insert(outer_loop.header);
    queue.push(outer_loop.header);
    let mut head = 0usize;
    while head < queue.len() {
        let p = queue[head];
        head += 1;
        for nxt in instruction_cfg_successors(code, p) {
            if !outer_loop.body.contains(&nxt) || nxt == dom_pc {
                continue;
            }
            if nxt == target {
                return false;
            }
            if visited.insert(nxt) {
                queue.push(nxt);
            }
        }
    }
    true
}

/// Returns `true` iff every CFG path inside `outer_loop.body` starting at `start_pc` and reaching
/// `target` (without wrapping past `outer_loop.header` except when `target == outer_loop.header`)
/// passes through `dom_pc`.
fn dominates_from_in_loop(
    code: &[VmInstruction],
    outer_loop: &VmNaturalLoop,
    start_pc: usize,
    dom_pc: usize,
    target: usize,
) -> bool {
    if !outer_loop.body.contains(&start_pc) {
        return false;
    }
    if start_pc == dom_pc {
        return true;
    }
    if start_pc == target {
        return false;
    }
    let mut visited = BTreeSet::new();
    let mut queue = Vec::new();
    visited.insert(start_pc);
    queue.push(start_pc);
    let mut head = 0usize;
    while head < queue.len() {
        let p = queue[head];
        head += 1;
        for nxt in instruction_cfg_successors(code, p) {
            if !outer_loop.body.contains(&nxt) || nxt == dom_pc {
                continue;
            }
            if nxt == target {
                return false;
            }
            if nxt == outer_loop.header {
                continue;
            }
            if visited.insert(nxt) {
                queue.push(nxt);
            }
        }
    }
    true
}

/// Returns `true` iff `cur_reg` is NEVER written on any CFG path inside `outer_loop.body`
/// starting from `start_pc` (without returning to `outer_loop.header`) OR anywhere inside
/// `inner_loop.body`.
fn cur_reg_unmodified_through_inner(
    code: &[VmInstruction],
    outer_loop: &VmNaturalLoop,
    inner_loop: &VmNaturalLoop,
    start_pc: usize,
    cur_reg: u8,
) -> bool {
    for &pc in &inner_loop.body {
        if instruction_write_reg(&code[pc]) == Some(cur_reg) {
            return false;
        }
    }
    if !outer_loop.body.contains(&start_pc) || start_pc == outer_loop.header {
        return false;
    }
    let mut visited = BTreeSet::new();
    let mut queue = Vec::new();
    visited.insert(start_pc);
    queue.push(start_pc);
    let mut head = 0usize;
    while head < queue.len() {
        let p = queue[head];
        head += 1;
        if instruction_write_reg(&code[p]) == Some(cur_reg) {
            return false;
        }
        for nxt in instruction_cfg_successors(code, p) {
            if !outer_loop.body.contains(&nxt) || nxt == outer_loop.header {
                continue;
            }
            if visited.insert(nxt) {
                queue.push(nxt);
            }
        }
    }
    true
}

#[derive(Clone, Copy)]
struct MulCurInfo {
    stride_reg: u8,
    stride_const: Option<i128>,
    cur_read_pc: usize,
}

#[derive(Clone, Copy)]
struct AddrCurInfo {
    stride_reg: Option<u8>,
    stride_const: Option<i128>,
    base_reg: u8,
    base_const: Option<i128>,
    bound_reg: Option<u8>,
    bound_guard_pc: Option<usize>,
    cur_read_pc: usize,
}

fn detect_visited_table_layout(
    code: &[VmInstruction],
    outer_loop: &VmNaturalLoop,
    inner_loop: &VmNaturalLoop,
    step_pc: usize,
    cur_reg: u8,
    invariant_regs: &BTreeSet<u8>,
    entry_consts: &BTreeMap<u8, i128>,
    entry_facts: &LoopEntryFacts,
    call_clobbers: &BTreeMap<usize, u16>,
) -> Option<VisitedTableLayout> {
    // Require no CALL inside outer_loop.body so visited flags cannot be cleared by a callee.
    for &pc in &outer_loop.body {
        if matches!(code[pc], VmInstruction::Call { .. }) {
            return None;
        }
    }

    let jump_targets = collect_jump_targets(code);
    let mut local_consts = entry_consts.clone();
    let mut reg_mul_cur: BTreeMap<u8, MulCurInfo> = BTreeMap::new();
    let mut reg_addr_cur: BTreeMap<u8, AddrCurInfo> = BTreeMap::new();
    let mut cur_upper_bound: Option<i128> = None;
    let mut cur_bound_guard_pc: Option<usize> = None;

    for pc in outer_loop.header..inner_loop.header {
        if !outer_loop.body.contains(&pc) || inner_loop.body.contains(&pc) {
            continue;
        }
        if pc != outer_loop.header && jump_targets.contains(&pc) {
            for r in 0..(NUM_VM_REGISTERS as u8) {
                if !invariant_regs.contains(&r) {
                    local_consts.remove(&r);
                }
            }
            reg_mul_cur.clear();
            reg_addr_cur.clear();
            cur_upper_bound = None;
            cur_bound_guard_pc = None;
        }

        let inst = &code[pc];
        let written_reg = instruction_write_reg(inst);

        match inst {
            VmInstruction::LoadConst { dst, value } => {
                local_consts.insert(*dst, *value);
                reg_mul_cur.remove(dst);
                reg_addr_cur.remove(dst);
            }
            VmInstruction::Mov { dst, src } => {
                if let Some(&c) = local_consts.get(src) {
                    local_consts.insert(*dst, c);
                } else {
                    local_consts.remove(dst);
                }
                if *dst != cur_reg {
                    if let Some(&m) = reg_mul_cur.get(src) {
                        reg_mul_cur.insert(*dst, m);
                    } else {
                        reg_mul_cur.remove(dst);
                    }
                    if let Some(&a) = reg_addr_cur.get(src) {
                        reg_addr_cur.insert(*dst, a);
                    } else {
                        reg_addr_cur.remove(dst);
                    }
                }
            }
            VmInstruction::Mul { dst, a, b } => {
                let c_a = local_consts.get(a).copied();
                let c_b = local_consts.get(b).copied();
                if *dst != cur_reg {
                    if *a == cur_reg {
                        reg_mul_cur.insert(
                            *dst,
                            MulCurInfo {
                                stride_reg: *b,
                                stride_const: c_b,
                                cur_read_pc: pc,
                            },
                        );
                    } else if *b == cur_reg {
                        reg_mul_cur.insert(
                            *dst,
                            MulCurInfo {
                                stride_reg: *a,
                                stride_const: c_a,
                                cur_read_pc: pc,
                            },
                        );
                    } else {
                        reg_mul_cur.remove(dst);
                    }
                }
                reg_addr_cur.remove(dst);
                if let (Some(va), Some(vb)) = (c_a, c_b) {
                    if let Some(prod) = va.checked_mul(vb) {
                        local_consts.insert(*dst, prod);
                    } else {
                        local_consts.remove(dst);
                    }
                } else {
                    local_consts.remove(dst);
                }
            }
            VmInstruction::Add { dst, a, b } => {
                let mul_a = reg_mul_cur.get(a).copied();
                let mul_b = reg_mul_cur.get(b).copied();
                let c_a = local_consts.get(a).copied();
                let c_b = local_consts.get(b).copied();
                if *dst != cur_reg {
                    if let Some(ma) = mul_a {
                        reg_addr_cur.insert(
                            *dst,
                            AddrCurInfo {
                                stride_reg: Some(ma.stride_reg),
                                stride_const: ma.stride_const,
                                base_reg: *b,
                                base_const: c_b,
                                bound_reg: None,
                                bound_guard_pc: None,
                                cur_read_pc: ma.cur_read_pc,
                            },
                        );
                    } else if let Some(mb) = mul_b {
                        reg_addr_cur.insert(
                            *dst,
                            AddrCurInfo {
                                stride_reg: Some(mb.stride_reg),
                                stride_const: mb.stride_const,
                                base_reg: *a,
                                base_const: c_a,
                                bound_reg: None,
                                bound_guard_pc: None,
                                cur_read_pc: mb.cur_read_pc,
                            },
                        );
                    } else if *a == cur_reg {
                        reg_addr_cur.insert(
                            *dst,
                            AddrCurInfo {
                                stride_reg: None,
                                stride_const: Some(1),
                                base_reg: *b,
                                base_const: c_b,
                                bound_reg: None,
                                bound_guard_pc: None,
                                cur_read_pc: pc,
                            },
                        );
                    } else if *b == cur_reg {
                        reg_addr_cur.insert(
                            *dst,
                            AddrCurInfo {
                                stride_reg: None,
                                stride_const: Some(1),
                                base_reg: *a,
                                base_const: c_a,
                                bound_reg: None,
                                bound_guard_pc: None,
                                cur_read_pc: pc,
                            },
                        );
                    } else {
                        reg_addr_cur.remove(dst);
                    }
                }
                reg_mul_cur.remove(dst);
                if let (Some(va), Some(vb)) = (c_a, c_b) {
                    if let Some(sum) = va.checked_add(vb) {
                        local_consts.insert(*dst, sum);
                    } else {
                        local_consts.remove(dst);
                    }
                } else {
                    local_consts.remove(dst);
                }
            }
            VmInstruction::CmpLt { dst, a, b } => {
                if pc + 1 < inner_loop.header && !jump_targets.contains(&(pc + 1)) {
                    if let VmInstruction::Jz { cond, target } = &code[pc + 1] {
                        if *cond == *dst {
                            if invariant_regs.contains(b) && *target == outer_loop.header {
                                if let Some(addr_info) = reg_addr_cur.get_mut(a) {
                                    addr_info.bound_reg = Some(*b);
                                    addr_info.bound_guard_pc = Some(pc);
                                }
                            }
                            if *a == cur_reg
                                && (!outer_loop.body.contains(target)
                                    || *target == outer_loop.header)
                            {
                                if let Some(&k) = local_consts.get(b) {
                                    if k > 0 {
                                        cur_upper_bound = Some(match cur_upper_bound {
                                            Some(prev) => prev.min(k),
                                            None => k,
                                        });
                                        cur_bound_guard_pc = Some(pc);
                                    }
                                }
                            }
                        }
                    }
                }
                local_consts.remove(dst);
                reg_mul_cur.remove(dst);
                reg_addr_cur.remove(dst);
            }
            VmInstruction::LoadMem { dst, addr_reg } => {
                let addr_info_opt = reg_addr_cur.get(addr_reg).copied();
                let addr_r = *addr_reg;
                let flag_r = *dst;
                local_consts.remove(&flag_r);
                reg_mul_cur.remove(&flag_r);
                reg_addr_cur.remove(&flag_r);

                if flag_r == cur_reg {
                    reg_mul_cur.clear();
                    reg_addr_cur.clear();
                    cur_upper_bound = None;
                    cur_bound_guard_pc = None;
                    continue;
                }
                // CRITICAL-2(a): LoadMem writing into its own address register clobbers addr_r!
                if flag_r == addr_r {
                    continue;
                }
                let Some(addr_info) = addr_info_opt else {
                    continue;
                };

                // Verify skip-if-visited branch right after LoadMem with no interior jump targets
                let mut after_check_pc: Option<usize> = None;
                let mut check_flag_mask: u16 = 1u16 << flag_r;
                let mut scan_consts = local_consts.clone();
                if pc + 1 < inner_loop.header && !jump_targets.contains(&(pc + 1)) {
                    match &code[pc + 1] {
                        VmInstruction::Jnz { cond, target }
                            if *cond == flag_r && *target == outer_loop.header =>
                        {
                            after_check_pc = Some(pc + 2);
                        }
                        VmInstruction::CmpEq { dst: eq_dst, a, b }
                            if pc + 2 < inner_loop.header
                                && !jump_targets.contains(&(pc + 2))
                                && *eq_dst != addr_r
                                && *eq_dst != cur_reg
                                && ((*a == flag_r && local_consts.get(b) == Some(&0))
                                    || (*b == flag_r && local_consts.get(a) == Some(&0))) =>
                        {
                            if let VmInstruction::Jz { cond, target } = &code[pc + 2] {
                                if *cond == *eq_dst && *target == outer_loop.header {
                                    after_check_pc = Some(pc + 3);
                                    check_flag_mask |= 1u16 << *eq_dst;
                                    scan_consts.remove(eq_dst);
                                }
                            }
                        }
                        _ => {}
                    }
                }
                let Some(start_scan) = after_check_pc else {
                    continue;
                };

                // CRITICAL-2(b): Require straight-line control flow from start_scan through mark_pc
                // (zero jumps/branches/calls/ret/halt and zero jump_targets entering start_scan..=mark_pc).
                let mut mark_pc: Option<usize> = None;
                for k in start_scan..inner_loop.header {
                    if !outer_loop.body.contains(&k) || jump_targets.contains(&k) {
                        break;
                    }
                    let si = &code[k];
                    if matches!(
                        si,
                        VmInstruction::Jmp { .. }
                            | VmInstruction::Jz { .. }
                            | VmInstruction::Jnz { .. }
                            | VmInstruction::Call { .. }
                            | VmInstruction::Ret
                            | VmInstruction::Halt { .. }
                    ) {
                        break;
                    }
                    if let VmInstruction::StoreMem {
                        addr_reg: s_addr,
                        src: s_src,
                    } = si
                    {
                        if *s_addr == addr_r {
                            if let Some(&mv) = scan_consts.get(s_src) {
                                if mv != 0 {
                                    mark_pc = Some(k);
                                }
                            }
                            break;
                        }
                    }
                    let sw = instruction_write_reg(si);
                    if sw == Some(addr_r) || sw == Some(cur_reg) {
                        break;
                    }
                    if let VmInstruction::LoadConst { dst: ld, value } = si {
                        scan_consts.insert(*ld, *value);
                    } else if let Some(w) = sw {
                        scan_consts.remove(&w);
                    }
                }
                let Some(mp) = mark_pc else {
                    continue;
                };

                // CRITICAL-2(b): Verify mark_pc dominates BOTH inner_loop.header and step_pc
                // inside outer_loop.body (exact CFG BFS over outer_loop.body \ {mark_pc}).
                if !dominates_in_loop(code, outer_loop, mp, inner_loop.header)
                    || !dominates_in_loop(code, outer_loop, mp, step_pc)
                {
                    continue;
                }

                // CRITICAL-2(c): Verify cur_reg is never modified after addr_r was constructed
                // through all of inner_loop.body (including step_pc).
                if !cur_reg_unmodified_through_inner(
                    code,
                    outer_loop,
                    inner_loop,
                    addr_info.cur_read_pc + 1,
                    cur_reg,
                ) {
                    continue;
                }

                // Verify direct-register monotonicity: no other StoreMem inside outer_loop.body
                // writes via addr_r directly.
                let direct_monotonic = outer_loop.body.iter().all(|&op_pc| {
                    if op_pc == mp {
                        return true;
                    }
                    !matches!(code[op_pc], VmInstruction::StoreMem { addr_reg: a, .. } if a == addr_r)
                });
                if !direct_monotonic {
                    continue;
                }

                let base = if invariant_regs.contains(&addr_info.base_reg) {
                    Some(VisitedBase::Reg(addr_info.base_reg))
                } else {
                    addr_info.base_const.map(VisitedBase::Const)
                };

                let stride = match addr_info.stride_reg {
                    None => Some(VisitedStride::One),
                    Some(sr) if invariant_regs.contains(&sr) => Some(VisitedStride::Reg(sr)),
                    Some(_) => addr_info
                        .stride_const
                        .filter(|&v| v > 0)
                        .map(VisitedStride::Const),
                };

                let (Some(base), Some(stride)) = (base, stride) else {
                    continue;
                };

                let stride_val = match stride {
                    VisitedStride::One => Some(1),
                    VisitedStride::Const(s) => Some(s),
                    VisitedStride::Reg(sr) => addr_info
                        .stride_const
                        .or_else(|| entry_facts.consts.get(&sr).copied()),
                };

                // CRITICAL-1: Sound non-aliasing proof across ALL other StoreMem ops in
                // outer_loop.body — NEVER bypassed when bound_reg.is_none().
                // When bound_reg is Some(bound_r), disjoint_bound_regs = {bound_r}.
                // When bound_reg is None, disjoint_bound_regs may ONLY be populated if a
                // constant `cur < K` guard proves `visited_addr < base + K * stride` AND
                // an invariant register holds a constant `>= base + K * stride`.
                let mut disjoint_bound_regs = BTreeSet::new();
                if let Some(bound_r) = addr_info.bound_reg {
                    disjoint_bound_regs.insert(bound_r);
                } else if let (Some(k), Some(sc)) = (cur_upper_bound, stride_val.filter(|&s| s >= 1))
                {
                    let base_c = match base {
                        VisitedBase::Const(b) => Some(b),
                        VisitedBase::Reg(br) => addr_info
                            .base_const
                            .or_else(|| entry_facts.consts.get(&br).copied()),
                    };
                    if let Some(bc) = base_c.filter(|&v| v >= 0) {
                        if let Some(table_limit) =
                            k.checked_mul(sc).and_then(|span| bc.checked_add(span))
                        {
                            for &ir in invariant_regs {
                                if let Some(&iv) = entry_facts.consts.get(&ir) {
                                    if iv >= table_limit {
                                        disjoint_bound_regs.insert(ir);
                                    }
                                }
                            }
                        }
                    }
                }

                let store_domains_opt = if !disjoint_bound_regs.is_empty() {
                    verify_outer_loop_stores_disjoint(
                        code,
                        outer_loop,
                        pc,
                        mp,
                        addr_r,
                        stride_val,
                        &disjoint_bound_regs,
                        invariant_regs,
                        entry_facts,
                        call_clobbers,
                    )
                } else {
                    None
                };

                let (visited_stores_disjoint, store_addr_domains, load_addr_domains) =
                    match store_domains_opt {
                        Some((stores, loads)) => (true, stores, loads),
                        None => (false, BTreeMap::new(), BTreeMap::new()),
                    };

                // R5-CRITICAL-3: Prove strict `0 <= base < bound_reg` AND alignment so every field
                // offset `0..stride_val` of an in-bounds state record stays strictly `< bound_reg`
                // with zero debug panic and zero release wraparound!
                let base_non_neg_here = match base {
                    VisitedBase::Const(b) => b >= 0,
                    VisitedBase::Reg(br) => entry_facts.domain[br as usize].is_non_neg(),
                };
                let table_record_aligned = if !base_non_neg_here {
                    false
                } else {
                    match (stride_val, addr_info.bound_reg) {
                        (Some(1), Some(bound_r)) => {
                            let reg_gt = match base {
                                VisitedBase::Reg(br) => matches!(
                                    entry_facts.aligned_with[bound_r as usize],
                                    Some((b, m)) if b == br && m >= 1
                                ),
                                VisitedBase::Const(_) => false,
                            };
                            let const_gt = match (
                                match base {
                                    VisitedBase::Const(b) => Some(b),
                                    VisitedBase::Reg(br) => entry_facts.consts.get(&br).copied(),
                                },
                                entry_facts.consts.get(&bound_r).copied(),
                            ) {
                                (Some(bc), Some(bnd)) => bc >= 0 && bnd > bc,
                                _ => false,
                            };
                            reg_gt || const_gt
                        }
                        (Some(1), None) => {
                            cur_upper_bound.is_some() && !disjoint_bound_regs.is_empty()
                        }
                        (Some(s), Some(bound_r)) if s >= 2 => {
                            let reg_aligned = match base {
                                VisitedBase::Reg(br) => {
                                    entry_facts.aligned_with[bound_r as usize] == Some((br, s))
                                }
                                VisitedBase::Const(_) => false,
                            };
                            let const_aligned = match (
                                match base {
                                    VisitedBase::Const(b) => Some(b),
                                    VisitedBase::Reg(br) => entry_facts.consts.get(&br).copied(),
                                },
                                entry_facts.consts.get(&bound_r).copied(),
                            ) {
                                (Some(bc), Some(bnd)) => {
                                    bc >= 0
                                        && bnd > bc
                                        && bnd.checked_sub(bc).map_or(false, |d| d % s == 0)
                                }
                                _ => false,
                            };
                            reg_aligned || const_aligned
                        }
                        (Some(s), None) if s >= 2 => {
                            // When bound_reg is None, disjoint_bound_regs is only populated when
                            // `base + K * s <= iv`, so for all `cur < K`, `base + cur * s + (s - 1) < iv`.
                            cur_upper_bound.is_some() && !disjoint_bound_regs.is_empty()
                        }
                        _ => false,
                    }
                };

                let bound_guard_pc = if addr_info.bound_reg.is_some() {
                    addr_info.bound_guard_pc
                } else {
                    cur_bound_guard_pc
                };

                return Some(VisitedTableLayout {
                    base,
                    stride,
                    stride_val,
                    bound_reg: addr_info.bound_reg,
                    bound_guard_pc,
                    addr_r,
                    check_pc: pc,
                    after_check_pc: start_scan,
                    mark_pc: mp,
                    check_flag_mask,
                    disjoint_bound_regs,
                    table_record_aligned,
                    visited_stores_disjoint,
                    store_addr_domains,
                    load_addr_domains,
                });
            }
            _ => {
                if let Some(w) = written_reg {
                    local_consts.remove(&w);
                    reg_mul_cur.remove(&w);
                    reg_addr_cur.remove(&w);
                }
            }
        }

        // CRITICAL-2(c): Any write to cur_reg invalidates ALL expressions derived from old cur_reg!
        if written_reg == Some(cur_reg) {
            reg_mul_cur.clear();
            reg_addr_cur.clear();
            cur_upper_bound = None;
            cur_bound_guard_pc = None;
        }
        // Unconditional transfer breaks fallthrough dataflow into pc + 1.
        if matches!(
            inst,
            VmInstruction::Jmp { .. } | VmInstruction::Ret | VmInstruction::Halt { .. }
        ) {
            for r in 0..(NUM_VM_REGISTERS as u8) {
                if !invariant_regs.contains(&r) {
                    local_consts.remove(&r);
                }
            }
            reg_mul_cur.clear();
            reg_addr_cur.clear();
            cur_upper_bound = None;
            cur_bound_guard_pc = None;
        }
    }

    None
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum QueueExpr {
    Const(i128),
    Idx,
    IdxMul(i128),
    SlotAddr {
        base_reg: u8,
        stride: i128,
        off: i128,
    },
    CurVal,
    CurMulStride,
    CurTableAddr,
    Other,
}

struct FifoQueueContract {
    preamble_pcs: BTreeSet<usize>,
    q_base_reg: u8,
    head_0: i128,
    tail_0: i128,
    preamble_has_post_load_exit: bool,
    /// Map from queue field offset `q_off` to `(load_pc, dst_reg)` loaded in `preamble_pcs`.
    loaded_offsets: BTreeMap<i128, (usize, u8)>,
    /// Map from queue field offset `q_off` to `src_reg` stored in `[splice_pc .. cont_target)`.
    written_offsets: BTreeMap<i128, u8>,
}

/// R4-CRITICAL-4 & R4-CRITICAL-5 + R5 bisimulation seals (`7B`, `7D`, `7H`, `7J`):
/// Statically verifies the exact unified affine FIFO queue contract AND strict preamble branch
/// whitelist across `outer_loop.header .. check_pc` (pop preamble) and `[splice_pc .. cont_target)`
/// (enqueue push block), with exact 16-bit forward taint tracking from `{head_reg, tail_reg}`.
#[allow(clippy::too_many_arguments)]
fn verify_fifo_queue_contract(
    code: &[VmInstruction],
    outer_loop: &VmNaturalLoop,
    inner_loop: &VmNaturalLoop,
    step_pc: usize,
    splice_pc: usize,
    first_store_pc: usize,
    cont_target: usize,
    cur_reg: u8,
    act_reg: u8,
    next_reg: u8,
    visited_layout: &VisitedTableLayout,
    invariant_regs: &BTreeSet<u8>,
    entry_consts: &BTreeMap<u8, i128>,
    entry_facts: &LoopEntryFacts,
    jump_targets: &BTreeSet<usize>,
    liveness: &VmRegisterLiveness,
    outer_exit_live_mask: u16,
) -> Option<FifoQueueContract> {
    if !visited_layout.visited_stores_disjoint {
        return None;
    }
    // 7H: Require `table_record_aligned` unconditionally whenever `bound_reg.is_some()` so
    // multi-word `VisitedRecordOffset(1..stride)` writes can NEVER spill across `bound_reg`
    // into `q_base_reg`.
    if visited_layout.bound_reg.is_some() && !visited_layout.table_record_aligned {
        return None;
    }

    // 1. Strict contiguous linear preamble: `outer_loop.header .. visited_layout.check_pc`
    //    with zero interior jump targets and zero instructions inside `inner_loop.body`.
    if outer_loop.header >= visited_layout.check_pc {
        return None;
    }
    let mut preamble_pcs = BTreeSet::new();
    for pc in outer_loop.header..visited_layout.check_pc {
        if !outer_loop.body.contains(&pc) || inner_loop.body.contains(&pc) {
            return None;
        }
        if pc > outer_loop.header && jump_targets.contains(&pc) {
            return None;
        }
        preamble_pcs.insert(pc);
    }
    if jump_targets.contains(&visited_layout.check_pc) {
        return None;
    }

    // 2. Identify the SINGLE empty-queue guard at the top of `outer_loop.header` (skipping leading Nops):
    //    `CmpLt empty_dst, head_reg, tail_reg; Jz empty_dst, empty_exit`
    let mut empty_cmp_pc = outer_loop.header;
    while empty_cmp_pc < visited_layout.check_pc && matches!(code[empty_cmp_pc], VmInstruction::Nop)
    {
        empty_cmp_pc += 1;
    }
    if empty_cmp_pc + 1 >= visited_layout.check_pc {
        return None;
    }
    let VmInstruction::CmpLt {
        dst: empty_dst,
        a: head_reg,
        b: tail_reg,
    } = code[empty_cmp_pc]
    else {
        return None;
    };
    let VmInstruction::Jz {
        cond: empty_jz_cond,
        target: empty_exit,
    } = code[empty_cmp_pc + 1]
    else {
        return None;
    };
    if empty_jz_cond != empty_dst
        || head_reg == tail_reg
        || empty_dst == head_reg
        || empty_dst == tail_reg
        || invariant_regs.contains(&head_reg)
        || invariant_regs.contains(&tail_reg)
        || !entry_facts.domain[head_reg as usize].is_non_neg()
        || !entry_facts.domain[tail_reg as usize].is_non_neg()
        || head_reg == cur_reg
        || tail_reg == cur_reg
        || head_reg == next_reg
        || tail_reg == next_reg
        || head_reg == act_reg
        || tail_reg == act_reg
        || outer_loop.body.contains(&empty_exit)
    {
        return None;
    }
    // 7B: Require statically known constant FIFO pointers on loop entry with `0 <= head_0 <= tail_0`
    // (and bounded safely below `i128` overflow) so `head_0 > tail_0` wrap/collision or overflow
    // tricks can never violate FIFO slot disjointness.
    let (Some(&head_0), Some(&tail_0)) = (
        entry_facts.consts.get(&head_reg),
        entry_facts.consts.get(&tail_reg),
    ) else {
        return None;
    };
    if head_0 < 0 || head_0 > tail_0 || tail_0 > (1i128 << 32) {
        return None;
    }
    let ptr_mask: u16 = (1u16 << head_reg) | (1u16 << tail_reg);
    if (outer_exit_live_mask & ptr_mask) != 0 {
        return None;
    }

    let matches_visited_stride = |r: u8, ex: &[QueueExpr; NUM_VM_REGISTERS]| -> bool {
        match visited_layout.stride {
            VisitedStride::One => ex[r as usize] == QueueExpr::Const(1),
            VisitedStride::Const(sc) => ex[r as usize] == QueueExpr::Const(sc),
            VisitedStride::Reg(sr) => {
                r == sr
                    || visited_layout
                        .stride_val
                        .map_or(false, |sv| ex[r as usize] == QueueExpr::Const(sv))
            }
        }
    };
    let matches_visited_base = |r: u8, ex: &[QueueExpr; NUM_VM_REGISTERS]| -> bool {
        match visited_layout.base {
            VisitedBase::Reg(br) => {
                r == br
                    || entry_consts
                        .get(&br)
                        .map_or(false, |&bc| ex[r as usize] == QueueExpr::Const(bc))
            }
            VisitedBase::Const(bc) => ex[r as usize] == QueueExpr::Const(bc),
        }
    };
    let visited_stride_is_one = matches!(
        visited_layout.stride,
        VisitedStride::One | VisitedStride::Const(1)
    ) || visited_layout.stride_val == Some(1);

    // 3. Walk preamble strictly linearly: verify branch whitelist, exact affine pop addresses,
    //    single `head_reg += 1`, and 16-bit forward taint from `{head_reg, tail_reg}`.
    let mut expr = [QueueExpr::Other; NUM_VM_REGISTERS];
    for (&r, &v) in entry_consts {
        expr[r as usize] = QueueExpr::Const(v);
    }
    expr[head_reg as usize] = QueueExpr::Idx;

    let mut taint: u16 = ptr_mask;
    let mut q_base_reg: Option<u8> = None;
    let mut q_stride: Option<i128> = None;
    let mut preamble_idx_strides: BTreeSet<i128> = BTreeSet::new();
    let mut preamble_slot_bases: BTreeSet<(u8, i128)> = BTreeSet::new();
    let mut loaded_offsets: BTreeMap<i128, (usize, u8)> = BTreeMap::new();
    let mut cur_loaded_off0 = false;
    let mut head_inc_count = 0usize;
    let mut seen_load = false;
    let mut preamble_has_post_load_exit = false;
    let mut preamble_exit_targets = BTreeSet::new();
    let mut preamble_written_mask = visited_layout.check_flag_mask;

    for pc in outer_loop.header..visited_layout.check_pc {
        let inst = &code[pc];

        // Forbid ALL non-whitelisted control-flow and side-effecting opcodes in preamble.
        if matches!(
            inst,
            VmInstruction::Syscall { .. }
                | VmInstruction::Call { .. }
                | VmInstruction::Ret
                | VmInstruction::Halt { .. }
                | VmInstruction::StoreMem { .. }
                | VmInstruction::DivFloor { .. }
                | VmInstruction::ModPos { .. }
                | VmInstruction::Jmp { .. }
                | VmInstruction::Jnz { .. }
        ) {
            return None;
        }

        // `tail_reg` may ONLY be read at `empty_cmp_pc` inside the preamble, and NEVER written.
        let reads = instruction_reads_mask(inst);
        if pc != empty_cmp_pc && (reads & (1u16 << tail_reg)) != 0 {
            return None;
        }
        if instruction_write_reg(inst) == Some(tail_reg) {
            return None;
        }

        // Strict Preamble Branch Whitelist (R4-CRITICAL-5):
        // ONLY `empty_cmp_pc + 1` (empty-queue exit) and `visited_layout.bound_guard_pc + 1`
        // (verified visited-table bounds guard) are permitted!
        if let VmInstruction::Jz { cond, target } = *inst {
            if pc == empty_cmp_pc + 1 {
                preamble_exit_targets.insert(target);
                if seen_load {
                    return None;
                }
            } else if visited_layout.bound_guard_pc == Some(pc - 1) && cur_loaded_off0 {
                if (taint & (1u16 << cond)) != 0 {
                    return None;
                }
                if visited_layout.bound_reg.is_some() {
                    if target != outer_loop.header {
                        return None;
                    }
                } else if target != outer_loop.header {
                    if outer_loop.body.contains(&target) {
                        return None;
                    }
                    preamble_exit_targets.insert(target);
                    preamble_has_post_load_exit = true;
                }
            } else {
                return None;
            }
            continue;
        }

        if let Some(w) = instruction_write_reg(inst) {
            preamble_written_mask |= 1u16 << w;
        }

        match *inst {
            VmInstruction::Nop => {}
            VmInstruction::LoadMem { dst, addr_reg } => {
                if dst == head_reg || dst == tail_reg {
                    return None;
                }
                let QueueExpr::SlotAddr {
                    base_reg,
                    stride,
                    off,
                } = expr[addr_reg as usize]
                else {
                    return None;
                };
                if stride < 1
                    || off < 0
                    || off >= stride
                    || !visited_layout.disjoint_bound_regs.contains(&base_reg)
                {
                    return None;
                }
                if let Some(qb) = q_base_reg {
                    if qb != base_reg {
                        return None;
                    }
                } else {
                    q_base_reg = Some(base_reg);
                }
                if let Some(qs) = q_stride {
                    if qs != stride {
                        return None;
                    }
                } else {
                    q_stride = Some(stride);
                }
                if off == 0 {
                    if dst != cur_reg || cur_loaded_off0 {
                        return None;
                    }
                    cur_loaded_off0 = true;
                } else if dst == cur_reg {
                    return None;
                }
                if loaded_offsets.insert(off, (pc, dst)).is_some() {
                    return None;
                }
                seen_load = true;
                // Queue payload loaded from memory clears pointer taint on `dst`.
                taint &= !(1u16 << dst);
                expr[dst as usize] = if off == 0 {
                    QueueExpr::CurVal
                } else {
                    QueueExpr::Other
                };
            }
            VmInstruction::LoadConst { dst, value } => {
                if dst == head_reg || (cur_loaded_off0 && dst == cur_reg) {
                    return None;
                }
                expr[dst as usize] = QueueExpr::Const(value);
                taint &= !(1u16 << dst);
            }
            VmInstruction::Mov { dst, src } => {
                if dst == head_reg {
                    return None;
                }
                if cur_loaded_off0 && dst == cur_reg && src != cur_reg {
                    return None;
                }
                expr[dst as usize] = expr[src as usize];
                if (taint & (1u16 << src)) != 0 {
                    taint |= 1u16 << dst;
                } else {
                    taint &= !(1u16 << dst);
                }
            }
            VmInstruction::Mul { dst, a, b } => {
                // 7J: Allow ONLY verified queue pop address `head * q_stride` or `visited_layout`'s
                // `cur * stride` multiplication; reject any other `Mul` that could trap overflow!
                if dst == head_reg || (cur_loaded_off0 && dst == cur_reg) {
                    return None;
                }
                expr[dst as usize] = match (expr[a as usize], expr[b as usize]) {
                    (QueueExpr::Idx, QueueExpr::Const(s))
                    | (QueueExpr::Const(s), QueueExpr::Idx)
                        if (1..=64).contains(&s) =>
                    {
                        preamble_idx_strides.insert(s);
                        QueueExpr::IdxMul(s)
                    }
                    (QueueExpr::CurVal, _) if matches_visited_stride(b, &expr) => {
                        QueueExpr::CurMulStride
                    }
                    (_, QueueExpr::CurVal) if matches_visited_stride(a, &expr) => {
                        QueueExpr::CurMulStride
                    }
                    _ => return None,
                };
                if (reads & taint) != 0 {
                    taint |= 1u16 << dst;
                } else {
                    taint &= !(1u16 << dst);
                }
            }
            VmInstruction::Add { dst, a, b } => {
                // 7J: Allow ONLY `head_reg += 1`, verified in-slot queue pop address arithmetic
                // (`0 <= off < stride`), or `visited_layout`'s `cur * stride + base` addition!
                if dst == head_reg {
                    let valid_inc = (a == head_reg && expr[b as usize] == QueueExpr::Const(1))
                        || (b == head_reg && expr[a as usize] == QueueExpr::Const(1));
                    if !valid_inc || head_inc_count != 0 {
                        return None;
                    }
                    head_inc_count = 1;
                    expr[head_reg as usize] = QueueExpr::Other;
                    taint |= 1u16 << head_reg;
                } else {
                    if cur_loaded_off0 && dst == cur_reg {
                        return None;
                    }
                    let ea = expr[a as usize];
                    let eb = expr[b as usize];
                    expr[dst as usize] = match (ea, eb) {
                        (QueueExpr::IdxMul(s), _)
                            if visited_layout.disjoint_bound_regs.contains(&b) =>
                        {
                            preamble_slot_bases.insert((b, s));
                            QueueExpr::SlotAddr {
                                base_reg: b,
                                stride: s,
                                off: 0,
                            }
                        }
                        (_, QueueExpr::IdxMul(s))
                            if visited_layout.disjoint_bound_regs.contains(&a) =>
                        {
                            preamble_slot_bases.insert((a, s));
                            QueueExpr::SlotAddr {
                                base_reg: a,
                                stride: s,
                                off: 0,
                            }
                        }
                        (QueueExpr::Idx, _)
                            if visited_layout.disjoint_bound_regs.contains(&b) =>
                        {
                            preamble_slot_bases.insert((b, 1));
                            QueueExpr::SlotAddr {
                                base_reg: b,
                                stride: 1,
                                off: 0,
                            }
                        }
                        (_, QueueExpr::Idx)
                            if visited_layout.disjoint_bound_regs.contains(&a) =>
                        {
                            preamble_slot_bases.insert((a, 1));
                            QueueExpr::SlotAddr {
                                base_reg: a,
                                stride: 1,
                                off: 0,
                            }
                        }
                        (
                            QueueExpr::SlotAddr {
                                base_reg,
                                stride,
                                off,
                            },
                            QueueExpr::Const(c),
                        )
                        | (
                            QueueExpr::Const(c),
                            QueueExpr::SlotAddr {
                                base_reg,
                                stride,
                                off,
                            },
                        ) => {
                            let Some(no) = off.checked_add(c) else {
                                return None;
                            };
                            if no < 0 || no >= stride {
                                return None;
                            }
                            QueueExpr::SlotAddr {
                                base_reg,
                                stride,
                                off: no,
                            }
                        }
                        (QueueExpr::CurMulStride, _) if matches_visited_base(b, &expr) => {
                            QueueExpr::CurTableAddr
                        }
                        (_, QueueExpr::CurMulStride) if matches_visited_base(a, &expr) => {
                            QueueExpr::CurTableAddr
                        }
                        (QueueExpr::CurVal, _)
                            if visited_stride_is_one && matches_visited_base(b, &expr) =>
                        {
                            QueueExpr::CurTableAddr
                        }
                        (_, QueueExpr::CurVal)
                            if visited_stride_is_one && matches_visited_base(a, &expr) =>
                        {
                            QueueExpr::CurTableAddr
                        }
                        _ => return None,
                    };
                    if (reads & taint) != 0 {
                        taint |= 1u16 << dst;
                    } else {
                        taint &= !(1u16 << dst);
                    }
                }
            }
            VmInstruction::Sub { .. } => {
                // 7J: Forbid arbitrary `Sub` in preamble (could trap `ArithmeticOverflow`).
                return None;
            }
            VmInstruction::CmpEq { dst, .. } | VmInstruction::CmpLt { dst, .. } => {
                if dst == head_reg || (cur_loaded_off0 && dst == cur_reg) {
                    return None;
                }
                expr[dst as usize] = QueueExpr::Other;
                if (reads & taint) != 0 {
                    taint |= 1u16 << dst;
                } else {
                    taint &= !(1u16 << dst);
                }
            }
            _ => return None,
        }
    }

    let (Some(q_base_reg), Some(q_stride)) = (q_base_reg, q_stride) else {
        return None;
    };
    if head_inc_count != 1
        || !cur_loaded_off0
        || q_stride < 1
        || q_stride > 64
        || !invariant_regs.contains(&q_base_reg)
        || !entry_facts.domain[q_base_reg as usize].is_non_neg()
        || entry_facts
            .consts
            .get(&q_base_reg)
            .map_or(false, |&qb| qb < 0 || qb > (1i128 << 64))
        || !preamble_idx_strides.iter().all(|&s| s == q_stride)
        || !preamble_slot_bases
            .iter()
            .all(|&(br, s)| br == q_base_reg && s == q_stride)
    {
        return None;
    }

    // Verify no tainted register enters visited-table lookup or escapes preamble live-out!
    if (taint & (1u16 << visited_layout.addr_r)) != 0 {
        return None;
    }
    let leaked_taint = taint & !ptr_mask;
    let escape_live = liveness.live_in[visited_layout.check_pc]
        | liveness.live_in[visited_layout.after_check_pc]
        | liveness.live_in[outer_loop.header]
        | outer_exit_live_mask;
    if (leaked_taint & escape_live) != 0 {
        return None;
    }

    // Every register written in preamble (including check_flag_mask) must be dead on preamble exits,
    // and NO register written in preamble other than `head_reg` may be loop-carried at header!
    let mut preamble_exit_live_mask = 0u16;
    for &t in &preamble_exit_targets {
        preamble_exit_live_mask |= liveness.live_in[t];
    }
    if (preamble_written_mask & preamble_exit_live_mask) != 0 {
        return None;
    }
    let non_head_carried =
        (preamble_written_mask & !(1u16 << head_reg)) & liveness.live_in[outer_loop.header];
    if non_head_carried != 0 {
        return None;
    }

    // Verify `head_reg` is strictly private to `preamble_pcs` across ALL of `outer_loop.body`,
    // and `tail_reg` is strictly private to `preamble_pcs ∪ [splice_pc .. cont_target)`.
    for &pc in &outer_loop.body {
        let in_preamble = preamble_pcs.contains(&pc);
        let in_enqueue = pc >= splice_pc && pc < cont_target;
        let rmask = instruction_reads_mask(&code[pc]);
        let wopt = instruction_write_reg(&code[pc]);
        if !in_preamble && ((rmask & (1u16 << head_reg)) != 0 || wopt == Some(head_reg)) {
            return None;
        }
        if !in_enqueue && wopt == Some(tail_reg) {
            return None;
        }
        if !in_preamble && !in_enqueue && (rmask & (1u16 << tail_reg)) != 0 {
            return None;
        }
    }

    // 4. Verify `[step_pc + 1 ..= first_store_pc]` has zero Calls and zero writes to cur_reg/next_reg.
    for pc in (step_pc + 1)..=first_store_pc {
        let inst = &code[pc];
        if matches!(inst, VmInstruction::Call { .. }) {
            return None;
        }
        let w = instruction_write_reg(inst);
        if w == Some(cur_reg) || w == Some(next_reg) {
            return None;
        }
    }

    // Collect local constants valid entering `splice_pc` (invariant entry_consts plus any
    // straight-line LoadConst from inner_loop.header without jump targets).
    let mut enqueue_init_consts = entry_consts.clone();
    if inner_loop.header < splice_pc {
        let mut cur_c = entry_consts.clone();
        let mut linear_ok = true;
        for pc in inner_loop.header..splice_pc {
            if !inner_loop.body.contains(&pc) {
                linear_ok = false;
                break;
            }
            if pc > inner_loop.header && jump_targets.contains(&pc) {
                cur_c = entry_consts.clone();
            }
            let inst = &code[pc];
            if let VmInstruction::LoadConst { dst, value } = *inst {
                cur_c.insert(dst, value);
            } else if let Some(w) = instruction_write_reg(inst) {
                cur_c.remove(&w);
            }
            if matches!(
                inst,
                VmInstruction::Jmp { .. } | VmInstruction::Ret | VmInstruction::Halt { .. }
            ) {
                cur_c = entry_consts.clone();
            }
        }
        if linear_ok {
            enqueue_init_consts = cur_c;
        }
    }

    // 5. Verify Exact Enqueue Push Contract across `[splice_pc .. cont_target)`.
    let mut enq_expr = [QueueExpr::Other; NUM_VM_REGISTERS];
    for (&r, &v) in &enqueue_init_consts {
        enq_expr[r as usize] = QueueExpr::Const(v);
    }
    enq_expr[tail_reg as usize] = QueueExpr::Idx;

    let mut enq_taint: u16 = ptr_mask;
    let mut written_offsets: BTreeMap<i128, u8> = BTreeMap::new();
    let mut tail_inc_count = 0usize;
    let mut enqueue_written_mask = 0u16;

    for pc in splice_pc..cont_target {
        if !inner_loop.body.contains(&pc) || (pc > splice_pc && jump_targets.contains(&pc)) {
            return None;
        }
        let inst = &code[pc];
        if matches!(
            inst,
            VmInstruction::Jmp { .. }
                | VmInstruction::Jz { .. }
                | VmInstruction::Jnz { .. }
                | VmInstruction::Call { .. }
                | VmInstruction::Ret
                | VmInstruction::Halt { .. }
                | VmInstruction::Syscall { .. }
                | VmInstruction::DivFloor { .. }
                | VmInstruction::ModPos { .. }
                | VmInstruction::LoadMem { .. }
        ) {
            return None;
        }

        let reads = instruction_reads_mask(inst);
        if let Some(w) = instruction_write_reg(inst) {
            if w == head_reg || w == cur_reg || w == next_reg || w == act_reg {
                return None;
            }
            enqueue_written_mask |= 1u16 << w;
        }

        match *inst {
            VmInstruction::Nop => {}
            VmInstruction::StoreMem { addr_reg, src } => {
                // All enqueue stores must precede `tail_reg += 1`, target distinct offsets
                // `0 <= off < q_stride` of `q_base_reg + tail_reg * q_stride + off`, and never
                // store a pointer-tainted payload!
                if tail_inc_count != 0 {
                    return None;
                }
                if visited_layout.store_addr_domains.get(&pc) != Some(&MemAddrDomain::AtLeastBound)
                {
                    return None;
                }
                let QueueExpr::SlotAddr {
                    base_reg,
                    stride,
                    off,
                } = enq_expr[addr_reg as usize]
                else {
                    return None;
                };
                if base_reg != q_base_reg || stride != q_stride || off < 0 || off >= q_stride {
                    return None;
                }
                if (enq_taint & (1u16 << src)) != 0 {
                    return None;
                }
                if off == 0 && src != next_reg {
                    return None;
                }
                if written_offsets.insert(off, src).is_some() {
                    return None;
                }
            }
            VmInstruction::LoadConst { dst, value } => {
                if dst == tail_reg {
                    return None;
                }
                enq_expr[dst as usize] = QueueExpr::Const(value);
                enq_taint &= !(1u16 << dst);
            }
            VmInstruction::Mov { dst, src } => {
                if dst == tail_reg {
                    return None;
                }
                enq_expr[dst as usize] = enq_expr[src as usize];
                if (enq_taint & (1u16 << src)) != 0 {
                    enq_taint |= 1u16 << dst;
                } else {
                    enq_taint &= !(1u16 << dst);
                }
            }
            VmInstruction::Mul { dst, a, b } => {
                // 7J: Allow ONLY the verified queue push address `tail * q_stride` multiplication!
                if dst == tail_reg {
                    return None;
                }
                enq_expr[dst as usize] = match (enq_expr[a as usize], enq_expr[b as usize]) {
                    (QueueExpr::Idx, QueueExpr::Const(s))
                    | (QueueExpr::Const(s), QueueExpr::Idx)
                        if s == q_stride =>
                    {
                        QueueExpr::IdxMul(s)
                    }
                    _ => return None,
                };
                if (reads & enq_taint) != 0 {
                    enq_taint |= 1u16 << dst;
                } else {
                    enq_taint &= !(1u16 << dst);
                }
            }
            VmInstruction::Add { dst, a, b } => {
                // 7J: Allow ONLY `tail_reg += 1` or verified in-slot queue push address arithmetic
                // (`q_base_reg + tail * q_stride + off` with `0 <= off < q_stride`)!
                if dst == tail_reg {
                    let valid_inc = (a == tail_reg && enq_expr[b as usize] == QueueExpr::Const(1))
                        || (b == tail_reg && enq_expr[a as usize] == QueueExpr::Const(1));
                    if !valid_inc || tail_inc_count != 0 {
                        return None;
                    }
                    tail_inc_count = 1;
                    enq_expr[tail_reg as usize] = QueueExpr::Other;
                    enq_taint |= 1u16 << tail_reg;
                } else {
                    let ea = enq_expr[a as usize];
                    let eb = enq_expr[b as usize];
                    enq_expr[dst as usize] = match (ea, eb) {
                        (QueueExpr::IdxMul(s), _) if b == q_base_reg && s == q_stride => {
                            QueueExpr::SlotAddr {
                                base_reg: b,
                                stride: s,
                                off: 0,
                            }
                        }
                        (_, QueueExpr::IdxMul(s)) if a == q_base_reg && s == q_stride => {
                            QueueExpr::SlotAddr {
                                base_reg: a,
                                stride: s,
                                off: 0,
                            }
                        }
                        (QueueExpr::Idx, _) if b == q_base_reg && q_stride == 1 => {
                            QueueExpr::SlotAddr {
                                base_reg: b,
                                stride: 1,
                                off: 0,
                            }
                        }
                        (_, QueueExpr::Idx) if a == q_base_reg && q_stride == 1 => {
                            QueueExpr::SlotAddr {
                                base_reg: a,
                                stride: 1,
                                off: 0,
                            }
                        }
                        (
                            QueueExpr::SlotAddr {
                                base_reg,
                                stride,
                                off,
                            },
                            QueueExpr::Const(c),
                        )
                        | (
                            QueueExpr::Const(c),
                            QueueExpr::SlotAddr {
                                base_reg,
                                stride,
                                off,
                            },
                        ) if base_reg == q_base_reg && stride == q_stride => {
                            let Some(no) = off.checked_add(c) else {
                                return None;
                            };
                            if no < 0 || no >= q_stride {
                                return None;
                            }
                            QueueExpr::SlotAddr {
                                base_reg,
                                stride,
                                off: no,
                            }
                        }
                        _ => return None,
                    };
                    if (reads & enq_taint) != 0 {
                        enq_taint |= 1u16 << dst;
                    } else {
                        enq_taint &= !(1u16 << dst);
                    }
                }
            }
            VmInstruction::Sub { .. } => {
                // 7J: Forbid arbitrary `Sub` in `[splice_pc .. cont_target)` (could trap overflow).
                return None;
            }
            VmInstruction::CmpEq { dst, .. } | VmInstruction::CmpLt { dst, .. } => {
                if dst == tail_reg {
                    return None;
                }
                enq_expr[dst as usize] = QueueExpr::Other;
                if (reads & enq_taint) != 0 {
                    enq_taint |= 1u16 << dst;
                } else {
                    enq_taint &= !(1u16 << dst);
                }
            }
            _ => return None,
        }
    }

    if tail_inc_count != 1 || written_offsets.get(&0) != Some(&next_reg) {
        return None;
    }
    if !loaded_offsets
        .keys()
        .all(|off| written_offsets.contains_key(off))
    {
        return None;
    }
    if (enqueue_written_mask & outer_exit_live_mask) != 0 {
        return None;
    }
    let non_tail_written = enqueue_written_mask & !(1u16 << tail_reg);
    if (non_tail_written & liveness.live_in[cont_target]) != 0 {
        return None;
    }

    // 7D: Exclusive queue writes — forbid ANY `AtLeastBound` (or unknown/non-record) `StoreMem`
    // inside `outer_loop.body` outside `[splice_pc .. cont_target)`. Every `StoreMem` in
    // `outer_loop.body \ [splice_pc .. cont_target)` must be strictly `mark_pc` or a verified
    // in-record state-table field `VisitedRecordOffset(1..stride)`.
    for &op_pc in &outer_loop.body {
        if op_pc == visited_layout.mark_pc || (op_pc >= splice_pc && op_pc < cont_target) {
            continue;
        }
        if matches!(code[op_pc], VmInstruction::StoreMem { .. }) {
            let is_record_field = matches!(
                visited_layout.store_addr_domains.get(&op_pc),
                Some(MemAddrDomain::VisitedRecordOffset(off))
                    if visited_layout.stride_val.map_or(false, |s| s >= 2 && *off >= 1 && *off < s)
            );
            if !is_record_field {
                return None;
            }
        }
    }

    Some(FifoQueueContract {
        preamble_pcs,
        q_base_reg,
        head_0,
        tail_0,
        preamble_has_post_load_exit,
        loaded_offsets,
        written_offsets,
    })
}

/// Finite-height abstract value domain for verifying `R4-CRITICAL-3` queue-memory encapsulation
/// across every `LoadMem` reachable from any exit of `outer_loop.body` (including transitively
/// across `Call`s such as `emit_path`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ExitVal {
    Const(i128),
    /// Unmodified loop-invariant `visited_layout.base` register (cannot be forged via overwrite).
    VisitedBaseReg,
    /// Unmodified loop-invariant `visited_layout.stride` register (cannot be forged via overwrite).
    VisitedStrideReg,
    /// Verified in-bounds visited state ID (`cur_reg` after `mark_pc`, or reloaded from a
    /// verified non-start parent-pointer state-table record field); MAY equal `start_state`.
    VisitedState,
    /// Verified in-bounds visited state ID strictly proved `!= start_state` (hence `>= 0` under
    /// `has_neg_guard` so its record `[visited_base + s * stride .. + stride) ⊆ [visited_base, bound)`
    /// cannot be overwritten by post-exit `< visited_base` stores and holds a verified visited parent).
    VisitedNonStartState,
    /// `VisitedState * visited_stride`.
    VisitedStateMulStride,
    /// `VisitedNonStartState * visited_stride`.
    VisitedNonStartMulStride,
    /// `visited_base + s * visited_stride + off` (`0 <= off < visited_stride`), carrying whether
    /// `s` was proved strictly `!= start_state`.
    StateRecordAddr { off: i128, non_start: bool },
    /// `r >= 0` and every address `0 <= k < r` was written post-exit (vacuously true for `Const(0)`).
    WrittenPrefix,
    /// `r >= 1` and every address `0 <= k < r` was written post-exit (after `Jz r, done` fallthrough).
    WrittenPrefixNonZero,
    /// `r >= 0` and every address `0 <= k <= r` was written post-exit (safe for `LoadMem [r]`!).
    WrittenInclusive,
    Unknown,
}

impl ExitVal {
    fn is_written_prefix(self) -> bool {
        matches!(
            self,
            Self::Const(0)
                | Self::WrittenPrefix
                | Self::WrittenPrefixNonZero
                | Self::WrittenInclusive
        )
    }

    fn join(self, other: Self) -> Self {
        if self == other {
            return self;
        }
        match (self, other) {
            (Self::VisitedState, Self::VisitedNonStartState)
            | (Self::VisitedNonStartState, Self::VisitedState) => Self::VisitedState,
            (Self::VisitedStateMulStride, Self::VisitedNonStartMulStride)
            | (Self::VisitedNonStartMulStride, Self::VisitedStateMulStride) => {
                Self::VisitedStateMulStride
            }
            (
                Self::StateRecordAddr {
                    off: o1,
                    non_start: n1,
                },
                Self::StateRecordAddr {
                    off: o2,
                    non_start: n2,
                },
            ) if o1 == o2 => Self::StateRecordAddr {
                off: o1,
                non_start: n1 && n2,
            },
            _ if self.is_written_prefix() && other.is_written_prefix() => Self::WrittenPrefix,
            _ => Self::Unknown,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct ExitAbsState {
    vals: [ExitVal; NUM_VM_REGISTERS],
    /// Bitmask of registers `r` statically proved `r < visited_base` along every path reaching
    /// this PC (intersected `&=` on CFG merge; populated only via verified `CmpLt r, visited_base`
    /// branches and propagated across `Mov`).
    lt_visited_base: u16,
    /// Bitmask of registers `r` statically proved equal to `SYS_START_STATE` along every path
    /// reaching this PC (initialized from loop-invariant `entry_facts.start_mask`, intersected
    /// `&=` on CFG merge, propagated across `Mov`, cleared on non-`Mov` writes / `Call` clobbers).
    start_state_mask: u16,
}

/// R4-CRITICAL-3 + R5-CRITICAL-1 + R5-CRITICAL-2 + R6-CRITICAL-1:
/// Verifies that NO `LoadMem` outside `preamble_pcs` can read from queue memory `[q_base_reg ..)`,
/// NO `Ret` inside `outer_loop.body` or reachable at depth 0 post-exit can escape back to a
/// pre-loop `Call` continuation, NO reachable post-exit `StoreMem` can write at `>= visited_base`,
/// and `parent_record_offsets` reloads yield `VisitedState` ONLY for strictly non-start states
/// (`VisitedNonStartState`, with `has_neg_guard` guaranteeing every non-start visited state `>= 0`).
#[allow(clippy::too_many_arguments)]
fn verify_queue_memory_encapsulated(
    code: &[VmInstruction],
    outer_loop: &VmNaturalLoop,
    inner_loop: &VmNaturalLoop,
    cur_reg: u8,
    visited_layout: &VisitedTableLayout,
    queue_contract: &FifoQueueContract,
    invariant_regs: &BTreeSet<u8>,
    entry_consts: &BTreeMap<u8, i128>,
    entry_facts: &LoopEntryFacts,
    has_neg_guard: bool,
    call_clobbers: &BTreeMap<usize, u16>,
) -> bool {
    let stride_val = visited_layout.stride_val.unwrap_or(0);

    // 0. R5-CRITICAL-1: Forbid `Ret` anywhere inside `outer_loop.body`.
    for &pc in &outer_loop.body {
        if matches!(code[pc], VmInstruction::Ret) {
            return false;
        }
    }

    // 1. Inside `outer_loop.body \ (preamble_pcs ∪ {check_pc})`: forbid queue/unknown LoadMem.
    for &pc in &outer_loop.body {
        if queue_contract.preamble_pcs.contains(&pc) || pc == visited_layout.check_pc {
            continue;
        }
        if matches!(code[pc], VmInstruction::LoadMem { .. }) {
            let safe = match visited_layout.load_addr_domains.get(&pc) {
                Some(MemAddrDomain::VisitedRecordOffset(0)) => true,
                Some(MemAddrDomain::VisitedRecordOffset(off)) => {
                    visited_layout.table_record_aligned && *off >= 0 && *off < stride_val
                }
                _ => false,
            };
            if !safe {
                return false;
            }
        }
    }

    // 2. Identify verified `parent_record_offsets` (`7C` + `7F`):
    //    State-table record offsets `1 <= off < stride` where:
    //    (7C) On EVERY path to `outer_loop.header`, `q_base_reg` holds `start_state`
    //         (`must_stored_start_regs`), `head_0 == 0 && tail_0 == 1`, and EVERY CFG-reachable
    //         prologue `StoreMem` writes strictly `start_state` or `< 0` (`prologue_only_start_or_neg_stores`).
    //    (7F) There is a SINGLE `StoreMem` to `VisitedRecordOffset(off)` in `outer_loop.body`,
    //         writing a single-write queue payload register whose enqueue source is `cur_reg`,
    //         dominated by `mark_pc`, AND dominating `inner_loop.header`, `outer_loop.header`
    //         (along paths from `mark_pc`), and every `mark_pc`-dominated exit predecessor!
    let mut parent_record_offsets = BTreeSet::new();
    // R6-CRITICAL-1: Require `has_neg_guard` here so EVERY non-start state enqueued and marked
    // in `outer_loop` is strictly `>= 0`, guaranteeing `[visited_base + s * stride .. + stride)
    // ⊆ [visited_base, bound_reg)` is strictly disjoint from all post-exit `< visited_base` stores!
    let initial_queue_start_only = has_neg_guard
        && (entry_facts.must_stored_start_regs & (1u16 << queue_contract.q_base_reg)) != 0
        && entry_facts.prologue_only_start_or_neg_stores
        && queue_contract.head_0 == 0
        && queue_contract.tail_0 == 1;
    if visited_layout.table_record_aligned && stride_val >= 2 && initial_queue_start_only {
        // Count writes per register across outer_loop.body so we know loaded queue registers
        // are not overwritten before being stored into state-table records.
        let mut reg_write_counts = [0usize; NUM_VM_REGISTERS];
        for &pc in &outer_loop.body {
            if let Some(w) = instruction_write_reg(&code[pc]) {
                reg_write_counts[w as usize] += 1;
            }
        }
        // Collect all `mark_pc`-dominated outer exit predecessors for `7F`.
        let mut mark_dominated_exit_preds = Vec::new();
        for &pred_pc in &outer_loop.body {
            let has_exit = matches!(
                code[pred_pc],
                VmInstruction::Halt { .. } | VmInstruction::Ret
            ) || instruction_cfg_successors(code, pred_pc)
                .into_iter()
                .any(|succ| !outer_loop.body.contains(&succ));
            if has_exit && dominates_in_loop(code, outer_loop, visited_layout.mark_pc, pred_pc) {
                mark_dominated_exit_preds.push(pred_pc);
            }
        }
        for off in 1..stride_val {
            let mut store_pcs = Vec::new();
            let mut all_from_cur = true;
            for &pc in &outer_loop.body {
                if let VmInstruction::StoreMem { src, .. } = code[pc] {
                    if visited_layout.store_addr_domains.get(&pc)
                        == Some(&MemAddrDomain::VisitedRecordOffset(off))
                    {
                        store_pcs.push(pc);
                        let matched_q = queue_contract.loaded_offsets.iter().any(
                            |(&q_off, &(_load_pc, dst_reg))| {
                                dst_reg == src
                                    && reg_write_counts[dst_reg as usize] == 1
                                    && queue_contract.written_offsets.get(&q_off)
                                        == Some(&cur_reg)
                            },
                        );
                        if !matched_q {
                            all_from_cur = false;
                            break;
                        }
                    }
                }
            }
            if store_pcs.len() == 1 && all_from_cur {
                let store_pc = store_pcs[0];
                let dom_ok = dominates_in_loop(code, outer_loop, visited_layout.mark_pc, store_pc)
                    && dominates_from_in_loop(
                        code,
                        outer_loop,
                        visited_layout.mark_pc,
                        store_pc,
                        inner_loop.header,
                    )
                    && dominates_from_in_loop(
                        code,
                        outer_loop,
                        visited_layout.mark_pc,
                        store_pc,
                        outer_loop.header,
                    )
                    && mark_dominated_exit_preds.iter().all(|&pred_pc| {
                        dominates_from_in_loop(
                            code,
                            outer_loop,
                            visited_layout.mark_pc,
                            store_pc,
                            pred_pc,
                        )
                    });
                if dom_ok {
                    parent_record_offsets.insert(off);
                }
            }
        }
    }

    // 3. Forward abstract interpretation over ALL PCs CFG-reachable from ANY exit of
    //    `outer_loop.body` (following `Call` targets transitively), preceded by a depth-0
    //    intra-procedural `Ret` reachability check (`R5-CRITICAL-1`).
    let n = code.len();
    let jump_targets = collect_jump_targets(code);
    let mut exit_state_in: Vec<Option<ExitAbsState>> = vec![None; n];
    let mut work = std::collections::VecDeque::new();
    let mut in_work = BTreeSet::new();
    let mut exit_entries = BTreeSet::new();

    let merge_exit = |states: &mut [Option<ExitAbsState>],
                      target_idx: usize,
                      inc: &ExitAbsState|
     -> bool {
        match &mut states[target_idx] {
            None => {
                states[target_idx] = Some(*inc);
                true
            }
            Some(existing) => {
                let mut changed = false;
                for r in 0..NUM_VM_REGISTERS {
                    let j = existing.vals[r].join(inc.vals[r]);
                    if j != existing.vals[r] {
                        existing.vals[r] = j;
                        changed = true;
                    }
                }
                let next_lt = existing.lt_visited_base & inc.lt_visited_base;
                if next_lt != existing.lt_visited_base {
                    existing.lt_visited_base = next_lt;
                    changed = true;
                }
                let next_sm = existing.start_state_mask & inc.start_state_mask;
                if next_sm != existing.start_state_mask {
                    existing.start_state_mask = next_sm;
                    changed = true;
                }
                changed
            }
        }
    };

    let mut inv_start_mask = 0u16;
    for &r in invariant_regs {
        if (entry_facts.start_mask & (1u16 << r)) != 0 {
            inv_start_mask |= 1u16 << r;
        }
    }

    for &pred_pc in &outer_loop.body {
        for succ in instruction_cfg_successors(code, pred_pc) {
            if outer_loop.body.contains(&succ) || succ >= n {
                continue;
            }
            exit_entries.insert(succ);
            let mut vals = [ExitVal::Unknown; NUM_VM_REGISTERS];
            for (&r, &v) in entry_consts {
                vals[r as usize] = ExitVal::Const(v);
            }
            if let VisitedBase::Reg(br) = visited_layout.base {
                if !entry_consts.contains_key(&br) {
                    vals[br as usize] = ExitVal::VisitedBaseReg;
                }
            }
            if let VisitedStride::Reg(sr) = visited_layout.stride {
                if !entry_consts.contains_key(&sr) {
                    vals[sr as usize] = ExitVal::VisitedStrideReg;
                }
            }
            if dominates_in_loop(code, outer_loop, visited_layout.mark_pc, pred_pc) {
                vals[cur_reg as usize] = ExitVal::VisitedState;
            }
            let init = ExitAbsState {
                vals,
                lt_visited_base: 0u16,
                start_state_mask: inv_start_mask,
            };
            if merge_exit(&mut exit_state_in, succ, &init) && in_work.insert(succ) {
                work.push_back(succ);
            }
        }
    }

    // R5-CRITICAL-1: Depth-0 intra-procedural BFS starting from `exit_entries`, stepping ONLY
    // `pc -> pc + 1` across `Call` (never entering `Call` targets). Any `Ret` reachable at depth 0
    // could return into a pre-loop `Call` continuation that reads queue memory — fail closed!
    let mut depth0_visited = BTreeSet::new();
    let mut depth0_queue = std::collections::VecDeque::new();
    for &entry_pc in &exit_entries {
        if depth0_visited.insert(entry_pc) {
            depth0_queue.push_back(entry_pc);
        }
    }
    while let Some(pc) = depth0_queue.pop_front() {
        if matches!(code[pc], VmInstruction::Ret) {
            return false;
        }
        let nexts = if matches!(code[pc], VmInstruction::Call { .. }) {
            if pc + 1 < n {
                vec![pc + 1]
            } else {
                Vec::new()
            }
        } else {
            instruction_cfg_successors(code, pc)
        };
        for nxt in nexts {
            if nxt < n && depth0_visited.insert(nxt) {
                depth0_queue.push_back(nxt);
            }
        }
    }

    let visited_base_const = match visited_layout.base {
        VisitedBase::Const(bc) => Some(bc),
        VisitedBase::Reg(br) => entry_consts.get(&br).copied(),
    };

    let is_visited_base_operand = |r: u8, st: &[ExitVal; NUM_VM_REGISTERS]| -> bool {
        match visited_layout.base {
            VisitedBase::Reg(br) => match entry_consts.get(&br) {
                Some(&bc) => st[r as usize] == ExitVal::Const(bc),
                None => st[r as usize] == ExitVal::VisitedBaseReg,
            },
            VisitedBase::Const(bc) => st[r as usize] == ExitVal::Const(bc),
        }
    };

    let is_visited_stride_operand = |r: u8, st: &[ExitVal; NUM_VM_REGISTERS]| -> bool {
        match visited_layout.stride {
            VisitedStride::One => st[r as usize] == ExitVal::Const(1),
            VisitedStride::Const(sc) => st[r as usize] == ExitVal::Const(sc),
            VisitedStride::Reg(sr) => match entry_consts.get(&sr) {
                Some(&sc) => st[r as usize] == ExitVal::Const(sc),
                None => {
                    st[r as usize] == ExitVal::VisitedStrideReg
                        || (stride_val >= 1 && st[r as usize] == ExitVal::Const(stride_val))
                }
            },
        }
    };

    while let Some(pc) = work.pop_front() {
        in_work.remove(&pc);
        let Some(cur) = exit_state_in[pc] else {
            continue;
        };
        let mut out = cur;
        let inst = &code[pc];

        match *inst {
            VmInstruction::Nop => {}
            VmInstruction::LoadConst { dst, value } => {
                out.vals[dst as usize] = ExitVal::Const(value);
                out.lt_visited_base &= !(1u16 << dst);
                out.start_state_mask &= !(1u16 << dst);
            }
            VmInstruction::Mov { dst, src } => {
                out.vals[dst as usize] = cur.vals[src as usize];
                if (cur.lt_visited_base & (1u16 << src)) != 0 {
                    out.lt_visited_base |= 1u16 << dst;
                } else {
                    out.lt_visited_base &= !(1u16 << dst);
                }
                if (cur.start_state_mask & (1u16 << src)) != 0 {
                    out.start_state_mask |= 1u16 << dst;
                } else {
                    out.start_state_mask &= !(1u16 << dst);
                }
            }
            VmInstruction::Mul { dst, a, b } => {
                out.vals[dst as usize] = match (cur.vals[a as usize], cur.vals[b as usize]) {
                    (ExitVal::VisitedNonStartState, _)
                        if is_visited_stride_operand(b, &cur.vals) =>
                    {
                        ExitVal::VisitedNonStartMulStride
                    }
                    (_, ExitVal::VisitedNonStartState)
                        if is_visited_stride_operand(a, &cur.vals) =>
                    {
                        ExitVal::VisitedNonStartMulStride
                    }
                    (ExitVal::VisitedState, _) if is_visited_stride_operand(b, &cur.vals) => {
                        ExitVal::VisitedStateMulStride
                    }
                    (_, ExitVal::VisitedState) if is_visited_stride_operand(a, &cur.vals) => {
                        ExitVal::VisitedStateMulStride
                    }
                    (ExitVal::Const(x), ExitVal::Const(y)) => {
                        x.checked_mul(y).map_or(ExitVal::Unknown, ExitVal::Const)
                    }
                    _ => ExitVal::Unknown,
                };
                out.lt_visited_base &= !(1u16 << dst);
                out.start_state_mask &= !(1u16 << dst);
            }
            VmInstruction::Add { dst, a, b } => {
                out.vals[dst as usize] = match (cur.vals[a as usize], cur.vals[b as usize]) {
                    (ExitVal::VisitedNonStartMulStride, _)
                        if is_visited_base_operand(b, &cur.vals) =>
                    {
                        ExitVal::StateRecordAddr {
                            off: 0,
                            non_start: true,
                        }
                    }
                    (_, ExitVal::VisitedNonStartMulStride)
                        if is_visited_base_operand(a, &cur.vals) =>
                    {
                        ExitVal::StateRecordAddr {
                            off: 0,
                            non_start: true,
                        }
                    }
                    (ExitVal::VisitedStateMulStride, _)
                        if is_visited_base_operand(b, &cur.vals) =>
                    {
                        ExitVal::StateRecordAddr {
                            off: 0,
                            non_start: false,
                        }
                    }
                    (_, ExitVal::VisitedStateMulStride)
                        if is_visited_base_operand(a, &cur.vals) =>
                    {
                        ExitVal::StateRecordAddr {
                            off: 0,
                            non_start: false,
                        }
                    }
                    (ExitVal::VisitedNonStartState, _)
                        if stride_val == 1 && is_visited_base_operand(b, &cur.vals) =>
                    {
                        ExitVal::StateRecordAddr {
                            off: 0,
                            non_start: true,
                        }
                    }
                    (_, ExitVal::VisitedNonStartState)
                        if stride_val == 1 && is_visited_base_operand(a, &cur.vals) =>
                    {
                        ExitVal::StateRecordAddr {
                            off: 0,
                            non_start: true,
                        }
                    }
                    (ExitVal::VisitedState, _)
                        if stride_val == 1 && is_visited_base_operand(b, &cur.vals) =>
                    {
                        ExitVal::StateRecordAddr {
                            off: 0,
                            non_start: false,
                        }
                    }
                    (_, ExitVal::VisitedState)
                        if stride_val == 1 && is_visited_base_operand(a, &cur.vals) =>
                    {
                        ExitVal::StateRecordAddr {
                            off: 0,
                            non_start: false,
                        }
                    }
                    (ExitVal::StateRecordAddr { off, non_start }, ExitVal::Const(c))
                    | (ExitVal::Const(c), ExitVal::StateRecordAddr { off, non_start }) => off
                        .checked_add(c)
                        .map_or(ExitVal::Unknown, |no| ExitVal::StateRecordAddr {
                            off: no,
                            non_start,
                        }),
                    (ExitVal::WrittenInclusive, ExitVal::Const(1))
                    | (ExitVal::Const(1), ExitVal::WrittenInclusive) => ExitVal::WrittenPrefix,
                    (ExitVal::Const(x), ExitVal::Const(y)) => {
                        x.checked_add(y).map_or(ExitVal::Unknown, ExitVal::Const)
                    }
                    _ => ExitVal::Unknown,
                };
                out.lt_visited_base &= !(1u16 << dst);
                out.start_state_mask &= !(1u16 << dst);
            }
            VmInstruction::Sub { dst, a, b } => {
                out.vals[dst as usize] = match (cur.vals[a as usize], cur.vals[b as usize]) {
                    (ExitVal::WrittenPrefixNonZero, ExitVal::Const(1)) => ExitVal::WrittenInclusive,
                    (ExitVal::Const(x), ExitVal::Const(y)) => {
                        x.checked_sub(y).map_or(ExitVal::Unknown, ExitVal::Const)
                    }
                    _ => ExitVal::Unknown,
                };
                out.lt_visited_base &= !(1u16 << dst);
                out.start_state_mask &= !(1u16 << dst);
            }
            VmInstruction::LoadMem { dst, addr_reg } => {
                match cur.vals[addr_reg as usize] {
                    ExitVal::StateRecordAddr { off, non_start }
                        if stride_val >= 1
                            && off >= 0
                            && off < stride_val
                            && (off == 0 || visited_layout.table_record_aligned) =>
                    {
                        // R6-CRITICAL-1: Yield `VisitedState` ONLY when `non_start` is proved
                        // (so `parent[start_state] == -1` can NEVER be reloaded as `VisitedState`
                        // to index `< visited_base` post-exit scratch slots!).
                        out.vals[dst as usize] =
                            if non_start && parent_record_offsets.contains(&off) {
                                ExitVal::VisitedState
                            } else {
                                ExitVal::Unknown
                            };
                    }
                    ExitVal::WrittenInclusive => {
                        out.vals[dst as usize] = ExitVal::Unknown;
                    }
                    // Fail closed on ANY Const, AtLeastBound, or Unknown address!
                    _ => return false,
                }
                out.lt_visited_base &= !(1u16 << dst);
                out.start_state_mask &= !(1u16 << dst);
            }
            VmInstruction::StoreMem { addr_reg, .. } => {
                // R5-CRITICAL-2: Every reachable post-exit `StoreMem` MUST be statically proved
                // `0 <= addr_reg < visited_base` so post-exit writes can NEVER clobber
                // `STATE_TABLE` (`parent`/`visited`) or `QUEUE` (closing both direct parent
                // overwrites and `WrittenPrefix` buffer spills)!
                let non_neg_addr = matches!(
                    cur.vals[addr_reg as usize],
                    ExitVal::WrittenPrefix
                        | ExitVal::WrittenPrefixNonZero
                        | ExitVal::WrittenInclusive
                ) || matches!(cur.vals[addr_reg as usize], ExitVal::Const(v) if v >= 0);
                let const_lt_base = match (cur.vals[addr_reg as usize], visited_base_const) {
                    (ExitVal::Const(v), Some(bc)) => v >= 0 && v < bc,
                    _ => false,
                };
                let proved_lt_visited_base = const_lt_base
                    || (non_neg_addr && (cur.lt_visited_base & (1u16 << addr_reg)) != 0);
                if !proved_lt_visited_base {
                    return false;
                }
                if matches!(
                    cur.vals[addr_reg as usize],
                    ExitVal::Const(0) | ExitVal::WrittenPrefix
                ) {
                    out.vals[addr_reg as usize] = ExitVal::WrittenInclusive;
                }
            }
            VmInstruction::Syscall {
                syscall: VmSyscall::StartState,
                dst,
                ..
            } => {
                out.vals[dst as usize] = ExitVal::Unknown;
                out.lt_visited_base &= !(1u16 << dst);
                out.start_state_mask |= 1u16 << dst;
            }
            VmInstruction::Call { target } => {
                if target < n && merge_exit(&mut exit_state_in, target, &cur) && in_work.insert(target)
                {
                    work.push_back(target);
                }
                let clobber = call_clobbers.get(&target).copied().unwrap_or(0);
                for r in 0..NUM_VM_REGISTERS {
                    if (clobber & (1u16 << r)) != 0 {
                        out.vals[r] = ExitVal::Unknown;
                        out.lt_visited_base &= !(1u16 << r);
                        out.start_state_mask &= !(1u16 << r);
                    }
                }
            }
            _ => {
                if let Some(w) = instruction_write_reg(inst) {
                    out.vals[w as usize] = ExitVal::Unknown;
                    out.lt_visited_base &= !(1u16 << w);
                    out.start_state_mask &= !(1u16 << w);
                }
            }
        }

        // R5-CRITICAL-2 & R6-CRITICAL-1: Branch-sensitive refinements:
        // (1) `lt_visited_base` on `CmpLt dst, a, b; Jz/Jnz` when `b` is verified `visited_base`.
        // (2) `VisitedState -> VisitedNonStartState` on strictly-not-equal edge of
        //     `CmpEq dst, a, b; Jnz/Jz` when one operand is `VisitedState`/`VisitedNonStartState`
        //     and the other is in `cur.start_state_mask`.
        let mut lt_base_true_edge: Option<(usize, u8)> = None;
        let mut non_start_edge: Option<(usize, u8)> = None;
        if pc > 0 && !jump_targets.contains(&pc) {
            match code[pc - 1] {
                VmInstruction::CmpLt {
                    dst: lt_dst,
                    a: lt_a,
                    b: lt_b,
                } => {
                    if lt_dst != lt_a
                        && lt_dst != lt_b
                        && lt_a != lt_b
                        && is_visited_base_operand(lt_b, &cur.vals)
                    {
                        match *inst {
                            VmInstruction::Jz { cond, target }
                                if cond == lt_dst && pc + 1 < n && target != pc + 1 =>
                            {
                                lt_base_true_edge = Some((pc + 1, lt_a));
                            }
                            VmInstruction::Jnz { cond, target }
                                if cond == lt_dst && target != pc + 1 =>
                            {
                                lt_base_true_edge = Some((target, lt_a));
                            }
                            _ => {}
                        }
                    }
                }
                VmInstruction::CmpEq {
                    dst: eq_dst,
                    a: eq_a,
                    b: eq_b,
                } => {
                    if eq_dst != eq_a && eq_dst != eq_b && eq_a != eq_b {
                        let state_reg = if matches!(
                            cur.vals[eq_a as usize],
                            ExitVal::VisitedState | ExitVal::VisitedNonStartState
                        ) && (cur.start_state_mask & (1u16 << eq_b)) != 0
                        {
                            Some(eq_a)
                        } else if matches!(
                            cur.vals[eq_b as usize],
                            ExitVal::VisitedState | ExitVal::VisitedNonStartState
                        ) && (cur.start_state_mask & (1u16 << eq_a)) != 0
                        {
                            Some(eq_b)
                        } else {
                            None
                        };
                        if let Some(sr) = state_reg {
                            match *inst {
                                VmInstruction::Jnz { cond, target }
                                    if cond == eq_dst && pc + 1 < n && target != pc + 1 =>
                                {
                                    non_start_edge = Some((pc + 1, sr));
                                }
                                VmInstruction::Jz { cond, target }
                                    if cond == eq_dst && target != pc + 1 =>
                                {
                                    non_start_edge = Some((target, sr));
                                }
                                _ => {}
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        let next_pcs = if matches!(inst, VmInstruction::Call { .. }) {
            if pc + 1 < n {
                vec![pc + 1]
            } else {
                Vec::new()
            }
        } else {
            instruction_cfg_successors(code, pc)
        };

        for nxt in next_pcs {
            if nxt >= n {
                continue;
            }
            // Skip statically dead branch edges on known constants (e.g., `Jz r12, emit_done`
            // fallthrough when `r12 == Const(0)`).
            match *inst {
                VmInstruction::Jz { cond, target } if target != pc + 1 => {
                    if cur.vals[cond as usize] == ExitVal::Const(0) && nxt == pc + 1 {
                        continue;
                    }
                    if matches!(cur.vals[cond as usize], ExitVal::Const(v) if v != 0)
                        && nxt == target
                    {
                        continue;
                    }
                }
                VmInstruction::Jnz { cond, target } if target != pc + 1 => {
                    if cur.vals[cond as usize] == ExitVal::Const(0) && nxt == target {
                        continue;
                    }
                    if matches!(cur.vals[cond as usize], ExitVal::Const(v) if v != 0)
                        && nxt == pc + 1
                    {
                        continue;
                    }
                }
                _ => {}
            }
            let mut edge_out = out;
            if let Some((true_pc, a_reg)) = lt_base_true_edge {
                if nxt == true_pc {
                    edge_out.lt_visited_base |= 1u16 << a_reg;
                }
            }
            if let Some((ne_pc, s_reg)) = non_start_edge {
                if nxt == ne_pc {
                    edge_out.vals[s_reg as usize] = ExitVal::VisitedNonStartState;
                }
            }
            if let VmInstruction::Jz { cond, target } = *inst {
                if nxt == pc + 1
                    && target != pc + 1
                    && matches!(
                        edge_out.vals[cond as usize],
                        ExitVal::WrittenPrefix | ExitVal::WrittenInclusive
                    )
                {
                    edge_out.vals[cond as usize] = ExitVal::WrittenPrefixNonZero;
                }
            }
            if merge_exit(&mut exit_state_in, nxt, &edge_out) && in_work.insert(nxt) {
                work.push_back(nxt);
            }
        }
    }

    // Keep `q_base_reg` referenced so invariants stay explicitly linked.
    let _ = queue_contract.q_base_reg;
    true
}

/// Pass 4: Genuine local CFG bytecode-to-bytecode splice pass.
///
/// Analyzes the input bytecode's natural loops, monotonic `visited[cur]` table layout, and
/// register liveness around `SYS_STEP`, then splices self-loop (`next == cur`) and
/// `visited[next] != 0` early-prune guards directly into `code` via `remap_program_instructions`
/// — preserving custom action iteration order, register allocation, and memory layout, and
/// returning unchanged when the local pattern is not verified.
fn run_pass_inject_self_loop_and_visited_early_prune(
    code: &[VmInstruction],
) -> (Vec<VmInstruction>, String) {
    let reachable = compute_reachable_pcs(code);

    let mut step_pc: Option<usize> = None;
    let mut cur_reg: Option<u8> = None;
    let mut act_reg: Option<u8> = None;
    let mut next_reg: Option<u8> = None;
    let mut has_heuristic = false;

    for (pc, inst) in code.iter().enumerate() {
        if !reachable.contains(&pc) {
            continue;
        }
        if let VmInstruction::Syscall {
            syscall,
            dst,
            arg0,
            arg1,
        } = inst
        {
            match syscall {
                VmSyscall::Heuristic => has_heuristic = true,
                VmSyscall::Step if step_pc.is_none() => {
                    step_pc = Some(pc);
                    cur_reg = *arg0;
                    act_reg = *arg1;
                    next_reg = Some(*dst);
                }
                _ => {}
            }
        }
    }

    let (Some(step_pc), Some(cur_reg), Some(act_reg), Some(next_reg)) =
        (step_pc, cur_reg, act_reg, next_reg)
    else {
        return (
            code.to_vec(),
            "No unguided SYS_STEP expansion loop detected; program unchanged".to_string(),
        );
    };
    if cur_reg == next_reg {
        return (
            code.to_vec(),
            "SYS_STEP overwrites cur_reg in place; program unchanged".to_string(),
        );
    }
    if has_heuristic {
        return (
            code.to_vec(),
            "Program already queries SYS_HEURISTIC; unchanged".to_string(),
        );
    }

    // detect_natural_loops sorts innermost-first
    let loops = detect_natural_loops(code);
    let mut inner_loop: Option<&VmNaturalLoop> = None;
    let mut outer_loop: Option<&VmNaturalLoop> = None;
    for lp in &loops {
        if lp.body.contains(&step_pc) {
            if inner_loop.is_none() {
                inner_loop = Some(lp);
            } else if let Some(inner) = inner_loop {
                if lp.body.len() > inner.body.len() && lp.body.contains(&inner.header) {
                    outer_loop = Some(lp);
                    break;
                }
            }
        }
    }
    let (Some(inner_loop), Some(outer_loop)) = (inner_loop, outer_loop) else {
        return (
            code.to_vec(),
            "SYS_STEP is not enclosed in nested frontier/neighbor loops; program unchanged"
                .to_string(),
        );
    };

    let call_clobbers = compute_call_clobbered_registers(code);
    let mut written_in_outer = BTreeSet::new();
    for &pc in &outer_loop.body {
        if let VmInstruction::Call { target } = code[pc] {
            let mask = call_clobbers.get(&target).copied().unwrap_or(0);
            for r in 0..(NUM_VM_REGISTERS as u8) {
                if (mask & (1u16 << r)) != 0 {
                    written_in_outer.insert(r);
                }
            }
        }
        if let Some(w) = instruction_write_reg(&code[pc]) {
            written_in_outer.insert(w);
        }
    }
    let mut invariant_regs = BTreeSet::new();
    for r in 0..(NUM_VM_REGISTERS as u8) {
        if !written_in_outer.contains(&r) {
            invariant_regs.insert(r);
        }
    }

    let entry_facts = compute_loop_entry_facts(code, outer_loop, &call_clobbers);
    let entry_consts: BTreeMap<u8, i128> = entry_facts
        .consts
        .iter()
        .filter(|(r, _)| invariant_regs.contains(r))
        .map(|(&r, &v)| (r, v))
        .collect();
    let Some(visited_layout) = detect_visited_table_layout(
        code,
        outer_loop,
        inner_loop,
        step_pc,
        cur_reg,
        &invariant_regs,
        &entry_consts,
        &entry_facts,
        &call_clobbers,
    ) else {
        return (
            code.to_vec(),
            "Could not statically verify monotonic visited[cur] mark-before-expand layout; program unchanged"
                .to_string(),
        );
    };

    // Scan inner_loop after step_pc up to first StoreMem to detect existing guards and continue_target.
    // MINOR-2: Clear non-invariant inner_consts whenever jump_targets.contains(&pc) or after Jmp/Ret/Halt.
    // CRITICAL-3(a): Set has_neg_guard ONLY for strict `CmpLt next_reg, 0; Jnz` (NEVER `CmpEq -1`).
    let jump_targets = collect_jump_targets(code);
    let mut has_early_self_loop_prune = false;
    let mut has_early_visited_prune = false;
    let mut has_neg_guard = false;
    let mut continue_target: Option<usize> = None;
    let mut splice_pc = step_pc + 1;
    let mut first_store_after_step: Option<usize> = None;
    let mut straight_from_step = true;

    let mut inner_consts = entry_consts.clone();
    for pc in (step_pc + 1)..=inner_loop.latch {
        if !inner_loop.body.contains(&pc) {
            continue;
        }
        if jump_targets.contains(&pc) {
            inner_consts = entry_consts.clone();
            straight_from_step = false;
        }
        let inst = &code[pc];
        if matches!(inst, VmInstruction::StoreMem { .. }) {
            first_store_after_step = Some(pc);
            break;
        }
        if let VmInstruction::CmpEq { a, b, .. } = inst {
            if (*a == next_reg && *b == cur_reg) || (*a == cur_reg && *b == next_reg) {
                has_early_self_loop_prune = true;
            }
        }
        if let VmInstruction::LoadMem { dst: f_reg, .. } = inst {
            if pc + 1 <= inner_loop.latch {
                if let VmInstruction::Jnz { cond, target } = &code[pc + 1] {
                    if *cond == *f_reg && inner_loop.body.contains(target) {
                        has_early_visited_prune = true;
                    }
                }
            }
        }
        if !has_neg_guard && straight_from_step {
            if let VmInstruction::CmpLt { dst, a, b } = inst {
                if *a == next_reg
                    && *dst != next_reg
                    && *dst != cur_reg
                    && inner_consts.get(b) == Some(&0)
                    && pc + 1 <= inner_loop.latch
                    && !jump_targets.contains(&(pc + 1))
                {
                    if let VmInstruction::Jnz { cond, target } = &code[pc + 1] {
                        if *cond == *dst
                            && inner_loop.body.contains(target)
                            && *target > pc + 1
                        {
                            has_neg_guard = true;
                            continue_target = Some(*target);
                            splice_pc = pc + 2;
                        }
                    }
                }
            }
        }
        if matches!(
            inst,
            VmInstruction::Jmp { .. }
                | VmInstruction::Jz { .. }
                | VmInstruction::Jnz { .. }
                | VmInstruction::Call { .. }
                | VmInstruction::Ret
                | VmInstruction::Halt { .. }
        ) {
            straight_from_step = false;
        }
        if let VmInstruction::LoadConst { dst, value } = inst {
            inner_consts.insert(*dst, *value);
        } else if let Some(w) = instruction_write_reg(inst) {
            inner_consts.remove(&w);
        }
        if matches!(
            inst,
            VmInstruction::Jmp { .. } | VmInstruction::Ret | VmInstruction::Halt { .. }
        ) {
            inner_consts = entry_consts.clone();
        }
    }

    // Fallback continue_target discovery from loop latch action increment/decrement if no next<0 guard
    if continue_target.is_none() {
        if let Some(store_pc) = first_store_after_step {
            if store_pc > step_pc && inner_loop.latch > store_pc {
                if let VmInstruction::Jmp { target } = code[inner_loop.latch] {
                    if target == inner_loop.header {
                        let prev_pc = inner_loop.latch - 1;
                        if inner_loop.body.contains(&prev_pc) {
                            match code[prev_pc] {
                                VmInstruction::Add { dst, a, b }
                                | VmInstruction::Sub { dst, a, b }
                                    if dst == act_reg && (a == act_reg || b == act_reg) =>
                                {
                                    continue_target = Some(prev_pc);
                                    splice_pc = step_pc + 1;
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
        }
    }

    // MINOR-2: Require first_store_after_step strictly inside [splice_pc .. cont_target).
    let Some(cont_target) = continue_target else {
        return (
            code.to_vec(),
            "No spliceable enqueue block found between SYS_STEP and action continue target; unchanged"
                .to_string(),
        );
    };
    let Some(first_store_pc) = first_store_after_step else {
        return (
            code.to_vec(),
            "No spliceable enqueue block found between SYS_STEP and action continue target; unchanged"
                .to_string(),
        );
    };
    if first_store_pc < splice_pc
        || first_store_pc >= cont_target
        || splice_pc >= cont_target
        || !inner_loop.body.contains(&cont_target)
        || jump_targets.contains(&splice_pc)
    {
        return (
            code.to_vec(),
            "No spliceable enqueue block found between SYS_STEP and action continue target; unchanged"
                .to_string(),
        );
    }

    let liveness = compute_register_liveness(code);

    // Compute exact union of registers live on ALL exits of outer_loop.body.
    let mut outer_exit_live_mask = 0u16;
    for &pc in &outer_loop.body {
        match code[pc] {
            VmInstruction::Halt { code_reg } => {
                if let Some(r) = code_reg {
                    outer_exit_live_mask |= 1u16 << r;
                }
            }
            VmInstruction::Ret => {
                outer_exit_live_mask |= liveness.live_out[pc];
            }
            _ => {
                for succ in instruction_cfg_successors(code, pc) {
                    if !outer_loop.body.contains(&succ) {
                        outer_exit_live_mask |= liveness.live_in[succ];
                    }
                }
            }
        }
    }

    // R4-CRITICAL-4 & R4-CRITICAL-5: Exact unified affine FIFO queue contract + strict preamble
    // branch whitelist + 16-bit pointer taint tracking across preamble and enqueue block.
    let queue_contract = verify_fifo_queue_contract(
        code,
        outer_loop,
        inner_loop,
        step_pc,
        splice_pc,
        first_store_pc,
        cont_target,
        cur_reg,
        act_reg,
        next_reg,
        &visited_layout,
        &invariant_regs,
        &entry_consts,
        &entry_facts,
        &jump_targets,
        &liveness,
        outer_exit_live_mask,
    );

    // R4-CRITICAL-3: Queue memory encapsulation across all LoadMem ops outside `preamble_pcs`
    // (both inside `outer_loop.body` and transitively reachable from all exits across `Call`s).
    let (queue_encapsulated, preamble_has_post_load_exit) = match &queue_contract {
        Some(qc) => (
            verify_queue_memory_encapsulated(
                code,
                outer_loop,
                inner_loop,
                cur_reg,
                &visited_layout,
                qc,
                &invariant_regs,
                &entry_consts,
                &entry_facts,
                has_neg_guard,
                &call_clobbers,
            ),
            qc.preamble_has_post_load_exit,
        ),
        None => (false, true),
    };

    // CRITICAL-3(b): Statically verify `base >= 0`, `stride >= 1`, `bound_r >= 0`, and
    // `bound_r` dereferenced/written before `outer_loop` (`0 <= bound_r < max_mem_words`).
    let base_non_neg = match visited_layout.base {
        VisitedBase::Const(b) => b >= 0,
        VisitedBase::Reg(br) => entry_facts.domain[br as usize].is_non_neg(),
    };
    let stride_pos = match visited_layout.stride {
        VisitedStride::One => true,
        VisitedStride::Const(s) => s >= 1,
        VisitedStride::Reg(sr) => entry_facts.domain[sr as usize].is_pos(),
    };
    let bound_safe = match visited_layout.bound_reg {
        Some(bound_r) => {
            entry_facts.domain[bound_r as usize].is_non_neg()
                && (entry_facts.in_bounds_mask & (1u16 << bound_r)) != 0
        }
        None => false,
    };
    let visited_bounds_proven = base_non_neg && stride_pos && bound_safe;

    let mut forbidden_mask =
        liveness.live_in[splice_pc] | (1u16 << cur_reg) | (1u16 << act_reg) | (1u16 << next_reg);
    if let VisitedBase::Reg(r) = visited_layout.base {
        forbidden_mask |= 1u16 << r;
    }
    if let VisitedStride::Reg(r) = visited_layout.stride {
        forbidden_mask |= 1u16 << r;
    }
    if let Some(r) = visited_layout.bound_reg {
        forbidden_mask |= 1u16 << r;
    }

    let mut free_regs = Vec::new();
    for r in (0..(NUM_VM_REGISTERS as u8)).rev() {
        if (forbidden_mask & (1u16 << r)) == 0 {
            free_regs.push(r);
        }
    }
    if free_regs.is_empty() {
        return (
            code.to_vec(),
            "No dead scratch register available at SYS_STEP splice site; program unchanged"
                .to_string(),
        );
    }

    let mut splice_insts = Vec::new();
    let tmp1 = free_regs[0];
    let mut spliced_self_loop = false;
    let mut spliced_visited = false;

    // CRITICAL-1, MAJOR-1, CRITICAL-3, R4-CRITICAL-3/4/5:
    // Require `visited_stores_disjoint == true`, exact FIFO queue contract (`queue_contract.is_some()`),
    // AND full queue-memory encapsulation (`queue_encapsulated == true`) for BOTH `can_splice_self_loop`
    // and `can_splice_visited`. `can_splice_visited` additionally requires strict `CmpLt next, 0`,
    // statically proved `base >= 0`, `stride >= 1`, `0 <= bound_r < max_mem_words`, and zero
    // post-LoadMem exit edges in the preamble.
    let can_splice_visited = !has_early_visited_prune
        && has_neg_guard
        && visited_layout.visited_stores_disjoint
        && visited_bounds_proven
        && queue_encapsulated
        && !preamble_has_post_load_exit;
    let can_splice_self_loop = !has_early_self_loop_prune
        && visited_layout.visited_stores_disjoint
        && base_non_neg
        && queue_encapsulated;

    if can_splice_self_loop {
        splice_insts.push(VmInstruction::CmpEq {
            dst: tmp1,
            a: next_reg,
            b: cur_reg,
        });
        splice_insts.push(VmInstruction::Jnz {
            cond: tmp1,
            target: cont_target,
        });
        spliced_self_loop = true;
    }

    // CRITICAL-3(c) & R4-MINOR-1: Overflow-proof pre-index upper-bound check before ANY Mul/Add
    // on `next_reg`, guaranteeing `0 <= base + next_reg * stride < bound_r < max_mem_words` with
    // ZERO i128 overflow and ZERO OutOfMemory for ALL `next_reg >= 0`.
    // When out-of-bounds (`base >= bound_r` or `next_reg > max_idx`), jump to `splice_pc`
    // (falling through to the original enqueue block, skipping ONLY the `LoadMem` probe) so
    // sibling-goal graphs halt cleanly AND unsolvable popping traps stay bit-for-bit identical!
    if can_splice_visited && free_regs.len() >= 2 {
        if let Some(bound_r) = visited_layout.bound_reg {
            let tmp2 = free_regs[1];
            let invariant_one_reg = entry_consts
                .iter()
                .find(|(&r, &v)| v == 1 && r != tmp1 && r != tmp2)
                .map(|(&r, _)| r);

            let effective_stride = match visited_layout.stride {
                VisitedStride::Const(1) => VisitedStride::One,
                other => other,
            };

            match effective_stride {
                VisitedStride::One => match visited_layout.base {
                    VisitedBase::Reg(base_r) => {
                        // base_r < bound_r ? else bypass visited probe to original enqueue
                        splice_insts.push(VmInstruction::CmpLt {
                            dst: tmp2,
                            a: base_r,
                            b: bound_r,
                        });
                        splice_insts.push(VmInstruction::Jz {
                            cond: tmp2,
                            target: splice_pc,
                        });
                        // tmp1 = bound_r - base_r (>= 1, no overflow since 0 <= base_r < bound_r)
                        splice_insts.push(VmInstruction::Sub {
                            dst: tmp1,
                            a: bound_r,
                            b: base_r,
                        });
                        // next_reg < bound_r - base_r ? else bypass visited probe to original enqueue
                        splice_insts.push(VmInstruction::CmpLt {
                            dst: tmp2,
                            a: next_reg,
                            b: tmp1,
                        });
                        splice_insts.push(VmInstruction::Jz {
                            cond: tmp2,
                            target: splice_pc,
                        });
                        // Now 0 <= next_reg + base_r < bound_r < max_mem_words
                        splice_insts.push(VmInstruction::Add {
                            dst: tmp1,
                            a: next_reg,
                            b: base_r,
                        });
                    }
                    VisitedBase::Const(base_val) => {
                        splice_insts.push(VmInstruction::LoadConst {
                            dst: tmp1,
                            value: base_val,
                        });
                        splice_insts.push(VmInstruction::CmpLt {
                            dst: tmp2,
                            a: tmp1,
                            b: bound_r,
                        });
                        splice_insts.push(VmInstruction::Jz {
                            cond: tmp2,
                            target: splice_pc,
                        });
                        // tmp2 = bound_r - base_val (>= 1)
                        splice_insts.push(VmInstruction::Sub {
                            dst: tmp2,
                            a: bound_r,
                            b: tmp1,
                        });
                        splice_insts.push(VmInstruction::CmpLt {
                            dst: tmp2,
                            a: next_reg,
                            b: tmp2,
                        });
                        splice_insts.push(VmInstruction::Jz {
                            cond: tmp2,
                            target: splice_pc,
                        });
                        // tmp1 still holds base_val; 0 <= next_reg + base_val < bound_r
                        splice_insts.push(VmInstruction::Add {
                            dst: tmp1,
                            a: next_reg,
                            b: tmp1,
                        });
                    }
                },
                VisitedStride::Reg(stride_r) => {
                    // 1. Check base < bound_r and compute tmp1 = bound_r - base - 1 >= 0
                    match visited_layout.base {
                        VisitedBase::Reg(base_r) => {
                            splice_insts.push(VmInstruction::CmpLt {
                                dst: tmp2,
                                a: base_r,
                                b: bound_r,
                            });
                            splice_insts.push(VmInstruction::Jz {
                                cond: tmp2,
                                target: splice_pc,
                            });
                            splice_insts.push(VmInstruction::Sub {
                                dst: tmp1,
                                a: bound_r,
                                b: base_r,
                            });
                        }
                        VisitedBase::Const(base_val) => {
                            splice_insts.push(VmInstruction::LoadConst {
                                dst: tmp2,
                                value: base_val,
                            });
                            splice_insts.push(VmInstruction::CmpLt {
                                dst: tmp1,
                                a: tmp2,
                                b: bound_r,
                            });
                            splice_insts.push(VmInstruction::Jz {
                                cond: tmp1,
                                target: splice_pc,
                            });
                            splice_insts.push(VmInstruction::Sub {
                                dst: tmp1,
                                a: bound_r,
                                b: tmp2,
                            });
                        }
                    }
                    if let Some(one_r) = invariant_one_reg {
                        splice_insts.push(VmInstruction::Sub {
                            dst: tmp1,
                            a: tmp1,
                            b: one_r,
                        });
                    } else {
                        splice_insts.push(VmInstruction::LoadConst {
                            dst: tmp2,
                            value: 1,
                        });
                        splice_insts.push(VmInstruction::Sub {
                            dst: tmp1,
                            a: tmp1,
                            b: tmp2,
                        });
                    }
                    // 2. max_idx = floor((bound_r - base - 1) / stride_r) >= 0 (stride_r >= 1)
                    splice_insts.push(VmInstruction::DivFloor {
                        dst: tmp1,
                        a: tmp1,
                        b: stride_r,
                    });
                    // 3. Bypass probe to original enqueue if max_idx < next_reg (zero Mul/Add overflow)
                    splice_insts.push(VmInstruction::CmpLt {
                        dst: tmp2,
                        a: tmp1,
                        b: next_reg,
                    });
                    splice_insts.push(VmInstruction::Jnz {
                        cond: tmp2,
                        target: splice_pc,
                    });
                    // 4. Safe address: 0 <= base + next_reg * stride_r < bound_r < max_mem_words
                    splice_insts.push(VmInstruction::Mul {
                        dst: tmp1,
                        a: next_reg,
                        b: stride_r,
                    });
                    match visited_layout.base {
                        VisitedBase::Reg(base_r) => {
                            splice_insts.push(VmInstruction::Add {
                                dst: tmp1,
                                a: tmp1,
                                b: base_r,
                            });
                        }
                        VisitedBase::Const(base_val) => {
                            splice_insts.push(VmInstruction::LoadConst {
                                dst: tmp2,
                                value: base_val,
                            });
                            splice_insts.push(VmInstruction::Add {
                                dst: tmp1,
                                a: tmp1,
                                b: tmp2,
                            });
                        }
                    }
                }
                VisitedStride::Const(stride_val) => {
                    // 1. Check base < bound_r and compute tmp1 = bound_r - base - 1 >= 0
                    match visited_layout.base {
                        VisitedBase::Reg(base_r) => {
                            splice_insts.push(VmInstruction::CmpLt {
                                dst: tmp2,
                                a: base_r,
                                b: bound_r,
                            });
                            splice_insts.push(VmInstruction::Jz {
                                cond: tmp2,
                                target: splice_pc,
                            });
                            splice_insts.push(VmInstruction::Sub {
                                dst: tmp1,
                                a: bound_r,
                                b: base_r,
                            });
                        }
                        VisitedBase::Const(base_val) => {
                            splice_insts.push(VmInstruction::LoadConst {
                                dst: tmp2,
                                value: base_val,
                            });
                            splice_insts.push(VmInstruction::CmpLt {
                                dst: tmp1,
                                a: tmp2,
                                b: bound_r,
                            });
                            splice_insts.push(VmInstruction::Jz {
                                cond: tmp1,
                                target: splice_pc,
                            });
                            splice_insts.push(VmInstruction::Sub {
                                dst: tmp1,
                                a: bound_r,
                                b: tmp2,
                            });
                        }
                    }
                    if let Some(one_r) = invariant_one_reg {
                        splice_insts.push(VmInstruction::Sub {
                            dst: tmp1,
                            a: tmp1,
                            b: one_r,
                        });
                    } else {
                        splice_insts.push(VmInstruction::LoadConst {
                            dst: tmp2,
                            value: 1,
                        });
                        splice_insts.push(VmInstruction::Sub {
                            dst: tmp1,
                            a: tmp1,
                            b: tmp2,
                        });
                    }
                    // 2. Load stride_val into tmp2 and compute max_idx = floor((bound_r - base - 1) / stride_val)
                    splice_insts.push(VmInstruction::LoadConst {
                        dst: tmp2,
                        value: stride_val,
                    });
                    splice_insts.push(VmInstruction::DivFloor {
                        dst: tmp1,
                        a: tmp1,
                        b: tmp2,
                    });
                    // 3. Bypass probe to original enqueue if max_idx < next_reg (tmp2 still holds stride_val!)
                    splice_insts.push(VmInstruction::CmpLt {
                        dst: tmp1,
                        a: tmp1,
                        b: next_reg,
                    });
                    splice_insts.push(VmInstruction::Jnz {
                        cond: tmp1,
                        target: splice_pc,
                    });
                    // 4. Safe address: 0 <= base + next_reg * stride_val < bound_r < max_mem_words
                    splice_insts.push(VmInstruction::Mul {
                        dst: tmp1,
                        a: next_reg,
                        b: tmp2,
                    });
                    match visited_layout.base {
                        VisitedBase::Reg(base_r) => {
                            splice_insts.push(VmInstruction::Add {
                                dst: tmp1,
                                a: tmp1,
                                b: base_r,
                            });
                        }
                        VisitedBase::Const(base_val) => {
                            splice_insts.push(VmInstruction::LoadConst {
                                dst: tmp2,
                                value: base_val,
                            });
                            splice_insts.push(VmInstruction::Add {
                                dst: tmp1,
                                a: tmp1,
                                b: tmp2,
                            });
                        }
                    }
                }
            }

            splice_insts.push(VmInstruction::LoadMem {
                dst: tmp1,
                addr_reg: tmp1,
            });
            splice_insts.push(VmInstruction::Jnz {
                cond: tmp1,
                target: cont_target,
            });
            spliced_visited = true;
        }
    }

    if splice_insts.is_empty() {
        let msg = if !visited_layout.visited_stores_disjoint {
            "Could not prove all outer-loop StoreMem ops disjoint from visited status slots; program unchanged"
        } else if !queue_encapsulated {
            "Could not statically verify exact affine FIFO queue encapsulation contract; program unchanged"
        } else if visited_layout.bound_reg.is_none() || !visited_bounds_proven {
            "Self-loop prune already present and visited table bounds unproved; program unchanged"
        } else {
            "Early self-loop and visited[next] prune guards already present; program unchanged"
        };
        return (code.to_vec(), msg.to_string());
    }

    let mut slots = Vec::with_capacity(code.len());
    for (pc, inst) in code.iter().enumerate() {
        if pc == splice_pc {
            slots.push(VmInstructionSlotRewrite {
                before: splice_insts.clone(),
                body: vec![inst.clone()],
            });
        } else {
            slots.push(VmInstructionSlotRewrite {
                before: Vec::new(),
                body: vec![inst.clone()],
            });
        }
    }
    let rewritten = remap_program_instructions(code, &slots);

    let mut parts = Vec::new();
    if spliced_self_loop {
        parts.push("self-loop (next==cur)");
    }
    if spliced_visited {
        parts.push("visited[next]");
    }
    (
        rewritten,
        format!(
            "Spliced {} early-prune guards ({} instructions) directly into input bytecode at pc={splice_pc}, preserving action order and memory layout",
            parts.join(" + "),
            splice_insts.len()
        ),
    )
}

struct SolverSignature {
    is_graph_solver: bool,
    has_heuristic: bool,
}

fn analyze_solver_bytecode(code: &[VmInstruction]) -> SolverSignature {
    let mut has_start = false;
    let mut has_goal = false;
    let mut has_num_actions = false;
    let mut has_step = false;
    let mut has_emit = false;
    let mut has_heuristic = false;

    for inst in code {
        if let VmInstruction::Syscall { syscall, .. } = inst {
            match syscall {
                VmSyscall::StartState => has_start = true,
                VmSyscall::IsGoal => has_goal = true,
                VmSyscall::NumActions => has_num_actions = true,
                VmSyscall::Step => has_step = true,
                VmSyscall::EmitAction => has_emit = true,
                VmSyscall::Heuristic => has_heuristic = true,
                VmSyscall::StateFeat => {}
            }
        }
    }

    SolverSignature {
        is_graph_solver: has_start && has_goal && has_num_actions && has_step && has_emit,
        has_heuristic,
    }
}

/// Applies one reflective bytecode-to-bytecode optimization pass and validates the output fail-closed.
pub fn apply_reflective_pass(
    program: &VmProgram,
    pass: ReflectivePassKind,
) -> ReflectiveRewriteResult {
    let pre = validate_vm_program(program, None);
    assert!(
        pre.valid,
        "Cannot rewrite invalid VmProgram '{}': {}",
        program.id,
        pre.errors.join("; ")
    );
    let before_bits = pre.description_bits;
    let before_inst_count = program.code.len();

    let (out_code, summary) = match pass {
        ReflectivePassKind::EliminateDeadNopsAndDeadMoves => {
            run_pass_eliminate_dead_nops_and_moves(&program.code)
        }
        ReflectivePassKind::FoldConstantsAndIdentities => {
            run_pass_fold_constants_and_identities(&program.code)
        }
        ReflectivePassKind::HoistLoopInvariants => run_pass_hoist_loop_invariants(&program.code),
        ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune => {
            run_pass_inject_self_loop_and_visited_early_prune(&program.code)
        }
        ReflectivePassKind::SynthesizeHeuristicGuidedPriorityRewrite => {
            let sig = analyze_solver_bytecode(&program.code);
            if !sig.is_graph_solver || sig.has_heuristic {
                (
                    program.code.clone(),
                    "Not an unguided graph solver or already queries SYS_HEURISTIC".to_string(),
                )
            } else {
                let guided = build_self_hosted_guided_solver_program(
                    &program.id,
                    program.pass_history.clone(),
                );
                (
                    guided.code,
                    "Upgraded blind FIFO expansion to binary-min-heap A* querying SYS_HEURISTIC"
                        .to_string(),
                )
            }
        }
    };

    let before_canonical = serialize_vm_program_canonical(program);
    let mut next_history = program.pass_history.clone();
    next_history.push(pass.name().to_string());
    let candidate = VmProgram::new(
        format!("{}__{}", program.id, pass.name()),
        out_code,
        next_history,
    );
    let post = validate_vm_program(&candidate, None);
    assert!(
        post.valid,
        "Reflective pass '{}' produced invalid bytecode: {}",
        pass.name(),
        post.errors.join("; ")
    );

    let after_canonical = serialize_vm_program_canonical(&candidate);
    let changed = before_canonical != after_canonical;
    let out_program = if changed { candidate } else { program.clone() };

    ReflectiveRewriteResult {
        pass,
        changed,
        semantics_preserving: pass.semantics_preserving(),
        before_bits,
        after_bits: post.description_bits,
        before_inst_count,
        after_inst_count: out_program.code.len(),
        summary,
        program: out_program,
    }
}

/// Applies a sequence of reflective bytecode optimization passes in order.
pub fn apply_reflective_pass_sequence(
    initial: &VmProgram,
    passes: &[ReflectivePassKind],
) -> Vec<ReflectiveRewriteResult> {
    let mut out = Vec::with_capacity(passes.len());
    let mut cur = initial.clone();
    for &p in passes {
        let res = apply_reflective_pass(&cur, p);
        cur = res.program.clone();
        out.push(res);
    }
    out
}

// ---------------------------------------------------------------------------
// 5. Built-In Deterministic Grid Maze Host Environment & Solution Verifier
// ---------------------------------------------------------------------------

/// Pure-discrete 2D grid maze implementing `VmHostEnv` with exact Manhattan heuristic
/// and `state_feature(_, 4) = width * height` for dynamic `QUEUE_BASE` sizing.
#[derive(Clone, Debug)]
pub struct GridMazeEnv {
    pub width: i128,
    pub height: i128,
    pub start_x: i128,
    pub start_y: i128,
    pub goal_x: i128,
    pub goal_y: i128,
    walls: BTreeSet<i128>,
}

impl GridMazeEnv {
    pub fn new(
        width: i128,
        height: i128,
        start: (i128, i128),
        goal: (i128, i128),
        wall_coords: &[(i128, i128)],
    ) -> Self {
        assert!(width > 0 && height > 0, "grid dimensions must be positive");
        let mut walls = BTreeSet::new();
        for &(wx, wy) in wall_coords {
            if wx >= 0 && wx < width && wy >= 0 && wy < height {
                walls.insert(wy * width + wx);
            }
        }
        Self {
            width,
            height,
            start_x: start.0,
            start_y: start.1,
            goal_x: goal.0,
            goal_y: goal.1,
            walls,
        }
    }

    pub fn num_states(&self) -> i128 {
        self.width * self.height
    }

    /// Independently verifies an emitted action sequence from `start` to `goal`.
    pub fn verify_actions(&self, actions: &[i128]) -> bool {
        let mut cur = self.start_state();
        for &act in actions {
            if !(0..4).contains(&act) {
                return false;
            }
            let nxt = self.step(cur, act);
            if nxt < 0 || nxt >= self.num_states() {
                return false;
            }
            cur = nxt;
        }
        self.is_goal(cur)
    }
}

impl VmHostEnv for GridMazeEnv {
    fn start_state(&self) -> i128 {
        self.start_y * self.width + self.start_x
    }

    fn is_goal(&self, state: i128) -> bool {
        state == self.goal_y * self.width + self.goal_x
    }

    fn num_actions(&self) -> i128 {
        4
    }

    fn step(&self, state: i128, action: i128) -> i128 {
        let num_states = self.num_states();
        if state < 0 || state >= num_states {
            return -1;
        }
        let x = state % self.width;
        let y = state / self.width;
        let (nx, ny) = match action {
            0 => (x + 1, y),
            1 => (x, y + 1),
            2 => (x - 1, y),
            3 => (x, y - 1),
            _ => return -1,
        };
        if nx < 0 || nx >= self.width || ny < 0 || ny >= self.height {
            return state;
        }
        let next_idx = ny * self.width + nx;
        if self.walls.contains(&next_idx) {
            return state;
        }
        next_idx
    }

    fn heuristic(&self, state: i128) -> i128 {
        let x = state % self.width;
        let y = state / self.width;
        (self.goal_x - x).abs() + (self.goal_y - y).abs()
    }

    fn state_feature(&self, state: i128, feat_idx: i128) -> i128 {
        let x = state % self.width;
        let y = state / self.width;
        match feat_idx {
            0 => x,
            1 => y,
            2 => self.goal_x,
            3 => self.goal_y,
            _ => self.num_states(),
        }
    }
}

// ---------------------------------------------------------------------------
// 6. Comprehensive Unit Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    struct TrivialEnv;
    impl VmHostEnv for TrivialEnv {
        fn start_state(&self) -> i128 {
            7
        }
        fn is_goal(&self, state: i128) -> bool {
            state == 42
        }
        fn num_actions(&self) -> i128 {
            4
        }
        fn step(&self, state: i128, action: i128) -> i128 {
            state + action
        }
        fn heuristic(&self, state: i128) -> i128 {
            (42 - state).abs()
        }
        fn state_feature(&self, state: i128, feat_idx: i128) -> i128 {
            state * 10 + feat_idx
        }
    }

    #[test]
    fn test_all_19_opcodes_and_7_syscalls_exact_semantics() {
        let mut asm = VmAssembler::new();
        asm.nop()
            .load_const(0, -7)
            .load_const(1, 3)
            .mov(2, 0)
            .add(3, 0, 1) // -7 + 3 = -4
            .sub(4, 0, 1) // -7 - 3 = -10
            .mul(5, 0, 1) // -7 * 3 = -21
            .div_floor(6, 0, 1) // floor(-7 / 3) = -3
            .mod_pos(7, 0, 1) // (-7) mod+ 3 = 2
            .cmp_eq(8, 2, 0) // -7 == -7 -> 1
            .cmp_lt(9, 0, 1) // -7 < 3 -> 1
            .jz(9, "fail")
            .jnz(8, "after_branch")
            .label("fail")
            .load_const(15, 999)
            .halt(Some(15))
            .label("after_branch")
            .load_const(10, 5) // mem addr = 5
            .store_mem(10, 6) // mem[5] = -3
            .load_mem(11, 10) // r11 = -3
            .call("sub_syscalls")
            .jmp("done")
            .label("sub_syscalls")
            .syscall(VmSyscall::StartState, 12, None, None) // 7
            .syscall(VmSyscall::NumActions, 13, None, None) // 4
            .syscall(VmSyscall::Step, 14, Some(12), Some(13)) // 7 + 4 = 11
            .syscall(VmSyscall::Heuristic, 15, Some(14), None) // |42 - 11| = 31
            .syscall(VmSyscall::IsGoal, 2, Some(14), None) // 0
            .syscall(VmSyscall::StateFeat, 10, Some(14), Some(1)) // 11 * 10 + 3 = 113
            .syscall(VmSyscall::EmitAction, 13, Some(14), None) // emits 11, r13 = 1
            .ret()
            .label("done")
            .halt(Some(15));

        let prog = asm.build("all_19_opcodes", vec!["unit".to_string()]);
        let budget = VmBudget {
            max_instructions: 1_000,
            max_mem_words: 64,
            max_call_depth: 8,
            max_description_bits: 4_096,
        };
        let res = execute_vm_program(&prog, &TrivialEnv, &budget);
        assert_eq!(res.halt_reason, VmHaltReason::Halted);
        assert_eq!(res.exit_code, 31);
        assert_eq!(res.final_registers[3], -4);
        assert_eq!(res.final_registers[4], -10);
        assert_eq!(res.final_registers[5], -21);
        assert_eq!(res.final_registers[6], -3);
        assert_eq!(res.final_registers[7], 2);
        assert_eq!(res.final_registers[8], 1);
        assert_eq!(res.final_registers[9], 1);
        assert_eq!(res.final_registers[10], 113);
        assert_eq!(res.final_registers[11], -3);
        assert_eq!(res.final_registers[12], 7);
        assert_eq!(res.final_registers[13], 1);
        assert_eq!(res.final_registers[14], 11);
        assert_eq!(res.final_registers[15], 31);
        assert_eq!(res.emitted_actions, vec![11]);
        assert_eq!(res.peak_call_depth, 1);
        assert_eq!(res.peak_mem_words, 2); // 1 heap word + 1 emitted action
        assert_eq!(res.env_steps_used, 1);
    }

    #[test]
    fn test_checked_i128_squaring_bomb_traps_arithmetic_overflow() {
        assert_eq!(MAX_VM_WORD_BITS, 128);
        // Classic 3-instruction adversarial squaring bomb: r0 = 2; loop: MUL r0, r0, r0; JMP loop
        // After 7 squarings: 2^(2^7) = 2^128 > i128::MAX -> MUST halt with ArithmeticOverflow!
        let mut asm = VmAssembler::new();
        asm.load_const(0, 2)
            .label("bomb")
            .mul(0, 0, 0)
            .jmp("bomb");
        let prog = asm.build("squaring_bomb", vec!["adversarial".to_string()]);
        let budget = VmBudget {
            max_instructions: 1_000,
            max_mem_words: 64,
            max_call_depth: 8,
            max_description_bits: 1_024,
        };
        let res = execute_vm_program(&prog, &TrivialEnv, &budget);
        assert_eq!(res.halt_reason, VmHaltReason::ArithmeticOverflow);
        assert_eq!(res.exit_code, -1);
        assert!(res.instructions_executed < 20);

        // Also check ADD overflow and i128::MIN / -1 overflow
        let add_ov = VmProgram::new(
            "add_overflow",
            vec![
                VmInstruction::LoadConst {
                    dst: 0,
                    value: i128::MAX,
                },
                VmInstruction::LoadConst { dst: 1, value: 1 },
                VmInstruction::Add { dst: 2, a: 0, b: 1 },
                VmInstruction::Halt { code_reg: None },
            ],
            vec![],
        );
        let res_add = execute_vm_program(&add_ov, &TrivialEnv, &budget);
        assert_eq!(res_add.halt_reason, VmHaltReason::ArithmeticOverflow);

        let div_ov = VmProgram::new(
            "div_min_neg1",
            vec![
                VmInstruction::LoadConst {
                    dst: 0,
                    value: i128::MIN,
                },
                VmInstruction::LoadConst { dst: 1, value: -1 },
                VmInstruction::DivFloor { dst: 2, a: 0, b: 1 },
                VmInstruction::Halt { code_reg: None },
            ],
            vec![],
        );
        let res_div = execute_vm_program(&div_ov, &TrivialEnv, &budget);
        assert_eq!(res_div.halt_reason, VmHaltReason::ArithmeticOverflow);
    }

    #[test]
    fn test_sys_emit_action_memory_metering_and_budget_traps() {
        // 1. SYS_EMIT_ACTION with max_mem_words = 0 MUST halt with OutOfMemory
        let emit_prog = VmProgram::new(
            "emit_oom",
            vec![
                VmInstruction::LoadConst { dst: 0, value: 1 },
                VmInstruction::Syscall {
                    syscall: VmSyscall::EmitAction,
                    dst: 1,
                    arg0: Some(0),
                    arg1: None,
                },
                VmInstruction::Halt { code_reg: None },
            ],
            vec![],
        );
        let zero_mem_budget = VmBudget {
            max_instructions: 100,
            max_mem_words: 0,
            max_call_depth: 8,
            max_description_bits: 1_024,
        };
        let res_oom = execute_vm_program(&emit_prog, &TrivialEnv, &zero_mem_budget);
        assert_eq!(res_oom.halt_reason, VmHaltReason::OutOfMemory);
        assert!(res_oom.emitted_actions.is_empty());

        // 2. Infinite loop MUST halt with OutOfInstructions
        let loop_prog = VmProgram::new(
            "inf_loop",
            vec![VmInstruction::Jmp { target: 0 }],
            vec![],
        );
        let loop_budget = VmBudget {
            max_instructions: 25,
            max_mem_words: 16,
            max_call_depth: 4,
            max_description_bits: 512,
        };
        let res_loop = execute_vm_program(&loop_prog, &TrivialEnv, &loop_budget);
        assert_eq!(res_loop.halt_reason, VmHaltReason::OutOfInstructions);
        assert_eq!(res_loop.instructions_executed, 25);

        // 3. Unbounded recursion MUST halt with StackOverflow
        let rec_prog = VmProgram::new(
            "stack_bomb",
            vec![VmInstruction::Call { target: 0 }],
            vec![],
        );
        let res_stack = execute_vm_program(&rec_prog, &TrivialEnv, &loop_budget);
        assert_eq!(res_stack.halt_reason, VmHaltReason::StackOverflow);
        assert_eq!(res_stack.peak_call_depth, 4);

        // 4. Heap OOB read/write MUST halt with OutOfMemory
        let oob_heap = VmProgram::new(
            "heap_oob",
            vec![
                VmInstruction::LoadConst { dst: 0, value: 16 },
                VmInstruction::LoadMem {
                    dst: 1,
                    addr_reg: 0,
                },
                VmInstruction::Halt { code_reg: None },
            ],
            vec![],
        );
        let res_heap = execute_vm_program(&oob_heap, &TrivialEnv, &loop_budget);
        assert_eq!(res_heap.halt_reason, VmHaltReason::OutOfMemory);
    }

    #[test]
    fn test_fail_closed_validation_rejects_oob_jump_reg_arity_and_bdl() {
        // Out-of-bounds jump target
        let bad_jmp = VmProgram::new("bad_jmp", vec![VmInstruction::Jmp { target: 5 }], vec![]);
        assert!(!validate_vm_program(&bad_jmp, None).valid);
        assert_eq!(
            execute_vm_program(&bad_jmp, &TrivialEnv, &VmBudget::default()).halt_reason,
            VmHaltReason::InvalidProgram
        );

        // Out-of-bounds register index (>= 16)
        let bad_reg = VmProgram::new(
            "bad_reg",
            vec![VmInstruction::LoadConst { dst: 16, value: 1 }],
            vec![],
        );
        assert!(!validate_vm_program(&bad_reg, None).valid);

        // Wrong syscall arity (SYS_STEP needs 2 args, given 1)
        let bad_sys = VmProgram::new(
            "bad_sys",
            vec![VmInstruction::Syscall {
                syscall: VmSyscall::Step,
                dst: 0,
                arg0: Some(1),
                arg1: None,
            }],
            vec![],
        );
        assert!(!validate_vm_program(&bad_sys, None).valid);

        // Description length exceeding budget
        let tiny_prog = VmProgram::new("ok", vec![VmInstruction::Halt { code_reg: None }], vec![]);
        let bits = vm_program_description_bits(&tiny_prog);
        assert!(validate_vm_program(&tiny_prog, Some(bits)).valid);
        assert!(!validate_vm_program(&tiny_prog, Some(bits - 1)).valid);
    }

    #[test]
    fn test_self_hosted_bfs_and_guided_astar_on_33x33_dynamic_queue_base() {
        // 33x33 = 1,089 states (> 1,024 static boundary): verifies dynamic QUEUE_BASE prevents
        // state-table / queue aliasing and recovers exact Manhattan shortest path length 64!
        let grid_33 = GridMazeEnv::new(33, 33, (0, 0), (32, 32), &[]);
        assert_eq!(grid_33.num_states(), 1_089);

        let bfs = build_self_hosted_bfs_solver_program("bfs_33", vec!["eager_bfs".to_string()]);
        let astar =
            build_self_hosted_guided_solver_program("astar_33", vec!["guided_astar".to_string()]);

        let budget_33 = VmBudget {
            max_instructions: 500_000,
            max_mem_words: 16_384,
            max_call_depth: 32,
            max_description_bits: 16_384,
        };

        let bfs_res = execute_vm_program(&bfs, &grid_33, &budget_33);
        assert_eq!(bfs_res.halt_reason, VmHaltReason::Halted);
        assert_eq!(bfs_res.exit_code, 0);
        assert_eq!(bfs_res.emitted_actions.len(), 64);
        assert!(grid_33.verify_actions(&bfs_res.emitted_actions));

        let astar_res = execute_vm_program(&astar, &grid_33, &budget_33);
        assert_eq!(astar_res.halt_reason, VmHaltReason::Halted);
        assert_eq!(astar_res.exit_code, 0);
        assert_eq!(astar_res.emitted_actions.len(), 64);
        assert!(grid_33.verify_actions(&astar_res.emitted_actions));

        // Guided A* must explore dramatically fewer environment steps and instructions than BFS
        assert!(
            astar_res.env_steps_used < bfs_res.env_steps_used / 4,
            "A* env steps ({}) should beat BFS ({}) by >4x on 33x33 grid",
            astar_res.env_steps_used,
            bfs_res.env_steps_used
        );
        assert!(astar_res.instructions_executed < bfs_res.instructions_executed);

        // Also test an obstacle maze with a U-shaped barrier detour
        let maze = GridMazeEnv::new(
            9,
            9,
            (0, 0),
            (8, 8),
            &[(4, 2), (4, 3), (4, 4), (4, 5), (3, 5), (2, 5)],
        );
        let maze_bfs = execute_vm_program(&bfs, &maze, &budget_33);
        let maze_astar = execute_vm_program(&astar, &maze, &budget_33);
        assert_eq!(maze_bfs.halt_reason, VmHaltReason::Halted);
        assert_eq!(maze_astar.halt_reason, VmHaltReason::Halted);
        assert!(maze.verify_actions(&maze_bfs.emitted_actions));
        assert!(maze.verify_actions(&maze_astar.emitted_actions));
        assert_eq!(
            maze_astar.emitted_actions.len(),
            maze_bfs.emitted_actions.len(),
            "A* must match exact BFS shortest path length on obstacle maze"
        );
    }

    #[test]
    fn test_reflective_cfg_passes_preserve_outputs_and_reduce_instructions() {
        let baseline = build_baseline_self_hosted_solver_program("a0_baseline");
        let passes = [
            ReflectivePassKind::EliminateDeadNopsAndDeadMoves,
            ReflectivePassKind::FoldConstantsAndIdentities,
            ReflectivePassKind::HoistLoopInvariants,
            ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
        ];
        let results = apply_reflective_pass_sequence(&baseline, &passes);
        assert_eq!(results.len(), 4);

        // Pass 1 (dead NOP/MOV/unreachable) and Pass 2 (constant folding + DCE) MUST shrink code
        assert!(results[0].changed);
        assert!(results[0].after_inst_count < results[0].before_inst_count);
        assert!(results[0].after_bits < results[0].before_bits);

        assert!(results[1].changed);
        assert!(results[1].after_inst_count < results[1].before_inst_count);
        assert!(results[1].after_bits < results[1].before_bits);

        // Pass 3 (LICM) and Pass 4 (eager pruning) MUST also change and remain valid
        assert!(results[2].changed);
        assert!(results[3].changed);
        assert!(
            results[3].summary.contains("self-loop (next==cur)")
                && results[3].summary.contains("visited[next]"),
            "Baseline solver must receive both self-loop and visited[next] guards: {}",
            results[3].summary
        );

        let maze = GridMazeEnv::new(
            6,
            6,
            (0, 0),
            (5, 5),
            &[(1, 1), (1, 2), (1, 3), (3, 2), (3, 3), (3, 4)],
        );
        let budget = VmBudget {
            max_instructions: 60_000,
            max_mem_words: 16_384,
            max_call_depth: 32,
            max_description_bits: 16_384,
        };

        let base_exec = execute_vm_program(&baseline, &maze, &budget);
        assert_eq!(base_exec.halt_reason, VmHaltReason::Halted);
        assert!(maze.verify_actions(&base_exec.emitted_actions));

        let mut prev_insts = base_exec.instructions_executed;
        for step in &results {
            let exec = execute_vm_program(&step.program, &maze, &budget);
            assert_eq!(exec.halt_reason, VmHaltReason::Halted);
            assert_eq!(
                exec.emitted_actions, base_exec.emitted_actions,
                "Semantics-preserving pass '{}' must preserve bit-identical emitted actions",
                step.pass.name()
            );
            assert!(
                exec.instructions_executed < prev_insts,
                "Pass '{}' must strictly reduce runtime instructions ({} -> {})",
                step.pass.name(),
                prev_insts,
                exec.instructions_executed
            );
            prev_insts = exec.instructions_executed;
        }

        // Pass 5 upgrades to heuristic-guided A* and solves with strictly fewer env steps
        let pass5 = apply_reflective_pass(
            &results.last().unwrap().program,
            ReflectivePassKind::SynthesizeHeuristicGuidedPriorityRewrite,
        );
        assert!(pass5.changed);
        let astar_exec = execute_vm_program(&pass5.program, &maze, &budget);
        assert_eq!(astar_exec.halt_reason, VmHaltReason::Halted);
        assert!(maze.verify_actions(&astar_exec.emitted_actions));
        assert_eq!(astar_exec.emitted_actions.len(), base_exec.emitted_actions.len());
        let eager_exec = execute_vm_program(&results[3].program, &maze, &budget);
        assert!(astar_exec.env_steps_used < eager_exec.env_steps_used);
    }

    #[test]
    fn test_remap_fall_off_end_and_empty_program_preservation() {
        let budget = VmBudget {
            max_instructions: 1_000,
            max_mem_words: 64,
            max_call_depth: 8,
            max_description_bits: 2_048,
        };

        // Counterexample 1: Pass 1 on [LoadConst(r0, 1), Jnz(r0, 3), Jmp(0), Nop]
        // Deleting trailing Nop must route Jnz to a terminal Halt(None) (exit_code = 0),
        // NOT clamp backward into Jmp(0) (which would cause an infinite loop).
        let prog1 = VmProgram::new(
            "fall_off_end_pass1",
            vec![
                VmInstruction::LoadConst { dst: 0, value: 1 },
                VmInstruction::Jnz { cond: 0, target: 3 },
                VmInstruction::Jmp { target: 0 },
                VmInstruction::Nop,
            ],
            vec![],
        );
        let before1 = execute_vm_program(&prog1, &TrivialEnv, &budget);
        assert_eq!(before1.halt_reason, VmHaltReason::Halted);
        assert_eq!(before1.exit_code, 0);
        assert!(before1.emitted_actions.is_empty());

        let rw1 = apply_reflective_pass(
            &prog1,
            ReflectivePassKind::EliminateDeadNopsAndDeadMoves,
        );
        let after1 = execute_vm_program(&rw1.program, &TrivialEnv, &budget);
        assert_eq!(after1.halt_reason, VmHaltReason::Halted);
        assert_eq!(after1.exit_code, 0);
        assert!(after1.emitted_actions.is_empty());

        // Counterexample 2: Pass 2 on [LoadConst(r0, 1), Jnz(r0, 2), LoadConst(r1, 42)]
        // Folding Jnz -> Jmp(2) and DCE-removing LoadConst(r1, 42) must NOT turn this into [Jmp(0)]!
        let prog2 = VmProgram::new(
            "fall_off_end_pass2",
            vec![
                VmInstruction::LoadConst { dst: 0, value: 1 },
                VmInstruction::Jnz { cond: 0, target: 2 },
                VmInstruction::LoadConst { dst: 1, value: 42 },
            ],
            vec![],
        );
        let before2 = execute_vm_program(&prog2, &TrivialEnv, &budget);
        assert_eq!(before2.halt_reason, VmHaltReason::Halted);
        assert_eq!(before2.exit_code, 0);

        let rw2 = apply_reflective_pass(
            &prog2,
            ReflectivePassKind::FoldConstantsAndIdentities,
        );
        assert_ne!(rw2.program.code, vec![VmInstruction::Jmp { target: 0 }]);
        let after2 = execute_vm_program(&rw2.program, &TrivialEnv, &budget);
        assert_eq!(after2.halt_reason, VmHaltReason::Halted);
        assert_eq!(after2.exit_code, 0);
        assert!(after2.emitted_actions.is_empty());

        // Counterexample 3a: Pass 1 on [Nop] must remain valid and halt with exit_code = 0
        let prog3a = VmProgram::new("only_nop", vec![VmInstruction::Nop], vec![]);
        let rw3a = apply_reflective_pass(
            &prog3a,
            ReflectivePassKind::EliminateDeadNopsAndDeadMoves,
        );
        assert!(validate_vm_program(&rw3a.program, None).valid);
        assert_eq!(rw3a.program.code, vec![VmInstruction::Halt { code_reg: None }]);
        let after3a = execute_vm_program(&rw3a.program, &TrivialEnv, &budget);
        assert_eq!(after3a.halt_reason, VmHaltReason::Halted);
        assert_eq!(after3a.exit_code, 0);

        // Counterexample 3b: Pass 2 on [LoadConst(r0, 1)] must remain valid and halt with exit_code = 0
        let prog3b = VmProgram::new(
            "only_dead_const",
            vec![VmInstruction::LoadConst { dst: 0, value: 1 }],
            vec![],
        );
        let rw3b = apply_reflective_pass(
            &prog3b,
            ReflectivePassKind::FoldConstantsAndIdentities,
        );
        assert!(validate_vm_program(&rw3b.program, None).valid);
        assert_eq!(rw3b.program.code, vec![VmInstruction::Halt { code_reg: None }]);
        let after3b = execute_vm_program(&rw3b.program, &TrivialEnv, &budget);
        assert_eq!(after3b.halt_reason, VmHaltReason::Halted);
        assert_eq!(after3b.exit_code, 0);

        // Counterexample 4: Trailing Halt(Some(r0)) with exit code 7 must NOT be reused for
        // fall-off-end jump (which must halt with exit_code = 0).
        let prog4 = VmProgram::new(
            "nonzero_halt_before_nop",
            vec![
                VmInstruction::LoadConst { dst: 0, value: 7 },
                VmInstruction::Jnz { cond: 0, target: 3 },
                VmInstruction::Halt { code_reg: Some(0) },
                VmInstruction::Nop,
            ],
            vec![],
        );
        let rw4 = apply_reflective_pass(
            &prog4,
            ReflectivePassKind::EliminateDeadNopsAndDeadMoves,
        );
        let after4 = execute_vm_program(&rw4.program, &TrivialEnv, &budget);
        assert_eq!(after4.halt_reason, VmHaltReason::Halted);
        assert_eq!(after4.exit_code, 0);
    }

    #[test]
    fn test_pass3_licm_respects_transitive_call_clobbers() {
        let budget = VmBudget {
            max_instructions: 1_000,
            max_mem_words: 64,
            max_call_depth: 8,
            max_description_bits: 2_048,
        };

        // Direct callee clobber counterexample (10 instructions):
        //   0: LoadConst r0, 2
        //   1: LoadConst r9, 1
        //   2: LoadConst r10, 42
        //   3: Call 7
        //   4: Sub r0, r0, r9
        //   5: Jnz r0, 2
        //   6: Halt
        //   7: Syscall EmitAction r11, r10
        //   8: LoadConst r10, 999
        //   9: Ret
        let direct_clobber = VmProgram::new(
            "call_clobber_direct",
            vec![
                VmInstruction::LoadConst { dst: 0, value: 2 },
                VmInstruction::LoadConst { dst: 9, value: 1 },
                VmInstruction::LoadConst { dst: 10, value: 42 },
                VmInstruction::Call { target: 7 },
                VmInstruction::Sub { dst: 0, a: 0, b: 9 },
                VmInstruction::Jnz { cond: 0, target: 2 },
                VmInstruction::Halt { code_reg: None },
                VmInstruction::Syscall {
                    syscall: VmSyscall::EmitAction,
                    dst: 11,
                    arg0: Some(10),
                    arg1: None,
                },
                VmInstruction::LoadConst { dst: 10, value: 999 },
                VmInstruction::Ret,
            ],
            vec![],
        );

        let clobbers = compute_call_clobbered_registers(&direct_clobber.code);
        assert_ne!(clobbers.get(&7).copied().unwrap_or(0) & (1u16 << 10), 0);
        assert_ne!(clobbers.get(&7).copied().unwrap_or(0) & (1u16 << 11), 0);

        let before = execute_vm_program(&direct_clobber, &TrivialEnv, &budget);
        assert_eq!(before.halt_reason, VmHaltReason::Halted);
        assert_eq!(before.emitted_actions, vec![42, 42]);

        let rw = apply_reflective_pass(&direct_clobber, ReflectivePassKind::HoistLoopInvariants);
        assert!(
            !rw.changed,
            "Pass 3 must NOT hoist LoadConst r10, 42 when Call 7 clobbers r10"
        );
        let after = execute_vm_program(&rw.program, &TrivialEnv, &budget);
        assert_eq!(after.halt_reason, VmHaltReason::Halted);
        assert_eq!(after.emitted_actions, vec![42, 42]);

        // Transitive nested callee clobber: loop -> Call 7 -> Call 10 (clobbers r10) -> Ret -> Ret
        let nested_clobber = VmProgram::new(
            "call_clobber_nested",
            vec![
                VmInstruction::LoadConst { dst: 0, value: 2 },
                VmInstruction::LoadConst { dst: 9, value: 1 },
                VmInstruction::LoadConst { dst: 10, value: 42 },
                VmInstruction::Call { target: 7 },
                VmInstruction::Sub { dst: 0, a: 0, b: 9 },
                VmInstruction::Jnz { cond: 0, target: 2 },
                VmInstruction::Halt { code_reg: None },
                VmInstruction::Syscall {
                    syscall: VmSyscall::EmitAction,
                    dst: 11,
                    arg0: Some(10),
                    arg1: None,
                },
                VmInstruction::Call { target: 10 },
                VmInstruction::Ret,
                VmInstruction::LoadConst { dst: 10, value: 999 },
                VmInstruction::Ret,
            ],
            vec![],
        );
        let nested_before = execute_vm_program(&nested_clobber, &TrivialEnv, &budget);
        assert_eq!(nested_before.emitted_actions, vec![42, 42]);
        let nested_rw =
            apply_reflective_pass(&nested_clobber, ReflectivePassKind::HoistLoopInvariants);
        assert!(
            !nested_rw.changed,
            "Pass 3 must NOT hoist r10 across transitive nested Call clobber"
        );
        let nested_after = execute_vm_program(&nested_rw.program, &TrivialEnv, &budget);
        assert_eq!(nested_after.emitted_actions, vec![42, 42]);

        // Positive control: callee only reads r10 (never writes r10) -> hoisting IS sound
        let read_only_callee = VmProgram::new(
            "call_readonly_hoist",
            vec![
                VmInstruction::LoadConst { dst: 0, value: 2 },
                VmInstruction::LoadConst { dst: 9, value: 1 },
                VmInstruction::LoadConst { dst: 10, value: 42 },
                VmInstruction::Call { target: 7 },
                VmInstruction::Sub { dst: 0, a: 0, b: 9 },
                VmInstruction::Jnz { cond: 0, target: 2 },
                VmInstruction::Halt { code_reg: None },
                VmInstruction::Syscall {
                    syscall: VmSyscall::EmitAction,
                    dst: 11,
                    arg0: Some(10),
                    arg1: None,
                },
                VmInstruction::Ret,
            ],
            vec![],
        );
        let ro_rw =
            apply_reflective_pass(&read_only_callee, ReflectivePassKind::HoistLoopInvariants);
        assert!(ro_rw.changed);
        let ro_after = execute_vm_program(&ro_rw.program, &TrivialEnv, &budget);
        assert_eq!(ro_after.emitted_actions, vec![42, 42]);
    }

    fn build_reverse_action_lazy_bfs_solver(id: &str) -> VmProgram {
        // Custom lazy BFS solver that iterates actions in REVERSE order (num_actions - 1 down to 0)
        // so its tie-breaking output path differs from forward-action BFS.
        let mut asm = VmAssembler::new();
        asm.syscall(VmSyscall::StartState, 0, None, None)
            .syscall(VmSyscall::NumActions, 1, None, None);
        append_dynamic_memory_layout(&mut asm);
        asm.load_const(9, 1)
            .load_const(13, 3)
            .load_const(15, VM_STATE_RECORD_STRIDE)
            .load_const(2, 0)
            .store_mem(8, 0)
            .add(14, 8, 9)
            .load_const(10, -1)
            .store_mem(14, 10)
            .add(14, 14, 9)
            .store_mem(14, 10)
            .load_const(3, 1)
            .label("outer_loop")
            .cmp_lt(14, 2, 3)
            .jz(14, "search_failed")
            .mul(14, 2, 13)
            .add(14, 14, 8)
            .load_mem(4, 14) // r4 = cur
            .add(14, 14, 9)
            .load_mem(10, 14) // r10 = popped_parent
            .add(14, 14, 9)
            .load_mem(11, 14) // r11 = popped_act
            .add(2, 2, 9)
            .mul(12, 4, 15)
            .add(12, 12, 7) // r12 = STATE_BASE + cur * 4
            .cmp_lt(14, 12, 8) // bounds check: STATE_BASE + cur * 4 < QUEUE_BASE
            .jz(14, "outer_loop")
            .load_mem(14, 12)
            .jnz(14, "outer_loop")
            .store_mem(12, 9)
            .add(14, 12, 9)
            .store_mem(14, 10)
            .add(14, 14, 9)
            .store_mem(14, 11)
            .syscall(VmSyscall::IsGoal, 14, Some(4), None)
            .jnz(14, "goal_found")
            .sub(5, 1, 9) // r5 = act = num_actions - 1 (REVERSE order!)
            .label("inner_loop")
            .load_const(14, 0)
            .cmp_lt(14, 5, 14) // act < 0?
            .jnz(14, "outer_loop")
            .syscall(VmSyscall::Step, 6, Some(4), Some(5)) // r6 = next
            .load_const(14, 0)
            .cmp_lt(14, 6, 14) // next < 0?
            .jnz(14, "next_action")
            .mul(14, 3, 13)
            .add(14, 14, 8)
            .store_mem(14, 6)
            .add(14, 14, 9)
            .store_mem(14, 4)
            .add(14, 14, 9)
            .store_mem(14, 5)
            .add(3, 3, 9)
            .label("next_action")
            .sub(5, 5, 9) // act -= 1
            .jmp("inner_loop")
            .label("goal_found")
            .call("emit_path")
            .load_const(14, 0)
            .halt(Some(14))
            .label("search_failed")
            .load_const(14, 1)
            .halt(Some(14));
        append_emit_path_subroutine(&mut asm);
        asm.build(id, vec!["custom_reverse_lazy_bfs".to_string()])
    }

    #[test]
    fn test_pass4_genuine_local_cfg_splice_preserves_custom_reverse_action_bfs() {
        // Open 6x6 grid has distinct shortest paths under forward-action vs reverse-action BFS:
        // forward expands action 0 (east) first; reverse expands action 1 (south) before 0 (east).
        let open_grid = GridMazeEnv::new(6, 6, (0, 0), (5, 5), &[]);
        let budget = VmBudget {
            max_instructions: 60_000,
            max_mem_words: 16_384,
            max_call_depth: 32,
            max_description_bits: 16_384,
        };

        let fwd_bfs = build_self_hosted_bfs_solver_program("fwd_bfs", vec![]);
        let fwd_exec = execute_vm_program(&fwd_bfs, &open_grid, &budget);
        assert_eq!(fwd_exec.halt_reason, VmHaltReason::Halted);

        let rev_lazy = build_reverse_action_lazy_bfs_solver("rev_lazy_bfs");
        let rev_before = execute_vm_program(&rev_lazy, &open_grid, &budget);
        assert_eq!(rev_before.halt_reason, VmHaltReason::Halted);
        assert!(open_grid.verify_actions(&rev_before.emitted_actions));
        assert_eq!(rev_before.emitted_actions.len(), fwd_exec.emitted_actions.len());
        assert_ne!(
            rev_before.emitted_actions, fwd_exec.emitted_actions,
            "Reverse-action BFS must emit a distinct shortest path from forward-action BFS"
        );

        let pass4 = apply_reflective_pass(
            &rev_lazy,
            ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
        );
        assert!(pass4.changed);
        assert!(pass4.semantics_preserving);
        assert!(
            pass4.summary.contains("self-loop (next==cur)")
                && pass4.summary.contains("visited[next]"),
            "Bounded reverse-action BFS must receive both self-loop and visited[next] guards: {}",
            pass4.summary
        );

        let rev_after = execute_vm_program(&pass4.program, &open_grid, &budget);
        assert_eq!(rev_after.halt_reason, VmHaltReason::Halted);
        assert_eq!(
            rev_after.emitted_actions, rev_before.emitted_actions,
            "Pass 4 must locally splice guards while preserving custom reverse-action BFS output path"
        );
        assert!(
            rev_after.instructions_executed < rev_before.instructions_executed,
            "Pass 4 splice must strictly reduce instructions ({} -> {})",
            rev_before.instructions_executed,
            rev_after.instructions_executed
        );

        // Idempotence: applying Pass 4 a second time must be a no-op
        let pass4_again = apply_reflective_pass(
            &pass4.program,
            ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
        );
        assert!(!pass4_again.changed);

        // Non-matching programs (no Step+visited pattern, or already pruned) must return changed = false
        let non_solver = VmProgram::new(
            "non_solver_loop",
            vec![
                VmInstruction::LoadConst { dst: 0, value: 3 },
                VmInstruction::LoadConst { dst: 1, value: 1 },
                VmInstruction::Sub { dst: 0, a: 0, b: 1 },
                VmInstruction::Jnz { cond: 0, target: 2 },
                VmInstruction::Halt { code_reg: None },
            ],
            vec![],
        );
        assert!(
            !apply_reflective_pass(
                &non_solver,
                ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune
            )
            .changed
        );
        assert!(
            !apply_reflective_pass(
                &fwd_bfs,
                ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune
            )
            .changed
        );
    }

    struct ChainEnv {
        num_states: i128,
    }

    impl VmHostEnv for ChainEnv {
        fn start_state(&self) -> i128 {
            0
        }
        fn is_goal(&self, state: i128) -> bool {
            state == self.num_states - 1
        }
        fn num_actions(&self) -> i128 {
            2
        }
        fn step(&self, state: i128, action: i128) -> i128 {
            match action {
                0 => {
                    if state + 1 < self.num_states {
                        state + 1
                    } else {
                        state
                    }
                }
                1 => {
                    if state > 0 {
                        state - 1
                    } else {
                        state
                    }
                }
                _ => -1,
            }
        }
        fn heuristic(&self, state: i128) -> i128 {
            (self.num_states - 1 - state).saturating_abs()
        }
        fn state_feature(&self, _state: i128, feat_idx: i128) -> i128 {
            if feat_idx == 4 {
                self.num_states
            } else {
                0
            }
        }
    }

    #[test]
    fn test_baseline_solver_600_node_chain_dynamic_r7_no_aliasing() {
        // 600 states lies in 513..=1024 with shortest path length 599 > 512:
        // verifies baseline solver scales r7 = max(512, num_states) = 600 so EMIT_BUF[0..599]
        // never aliases into STATE_TABLE[r7..].
        let chain = ChainEnv { num_states: 600 };
        let budget = VmBudget {
            max_instructions: 300_000,
            max_mem_words: 16_384,
            max_call_depth: 32,
            max_description_bits: 16_384,
        };
        let expected_path = vec![0i128; 599];

        let baseline = build_baseline_self_hosted_solver_program("baseline_chain_600");
        let base_res = execute_vm_program(&baseline, &chain, &budget);
        assert_eq!(base_res.halt_reason, VmHaltReason::Halted);
        assert_eq!(base_res.exit_code, 0);
        assert_eq!(base_res.emitted_actions, expected_path);

        let passes = [
            ReflectivePassKind::EliminateDeadNopsAndDeadMoves,
            ReflectivePassKind::FoldConstantsAndIdentities,
            ReflectivePassKind::HoistLoopInvariants,
            ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
        ];
        let seq = apply_reflective_pass_sequence(&baseline, &passes);
        assert!(
            seq[3].summary.contains("self-loop (next==cur)")
                && seq[3].summary.contains("visited[next]"),
            "600-node chain baseline must receive both self-loop and visited[next] guards: {}",
            seq[3].summary
        );
        for step in &seq {
            let res = execute_vm_program(&step.program, &chain, &budget);
            assert_eq!(res.halt_reason, VmHaltReason::Halted);
            assert_eq!(res.exit_code, 0);
            assert_eq!(res.emitted_actions, expected_path);
        }
    }

    struct AttackCOutOfBoundsNeighborEnv;

    impl VmHostEnv for AttackCOutOfBoundsNeighborEnv {
        fn start_state(&self) -> i128 {
            0
        }
        fn is_goal(&self, _state: i128) -> bool {
            false
        }
        fn num_actions(&self) -> i128 {
            2
        }
        fn step(&self, state: i128, action: i128) -> i128 {
            match (state, action) {
                (0, 1) => 0,      // self-loop
                (0, 0) => 50_000, // huge out-of-bounds neighbor (> max_mem_words = 500)
                _ => -1,
            }
        }
    }

    #[test]
    fn test_pass4_attack_c_unbounded_bound_reg_none_no_oom_crash() {
        // Attack C: Unbounded (bound_reg == None) reverse-action lazy BFS under max_mem_words = 500.
        // State 0 has action 1 -> 0 (self-loop) and action 0 -> 50_000 (out-of-bounds neighbor).
        // The outer loop rejects cur >= 20 via `search_failed` (exit_code = 1) rather than a
        // table-upper-bound check on `addr_r < bound_reg`, so `visited_layout.bound_reg == None`.
        // Pass 4 MUST NOT splice `LoadMem` visited early-prune (which would trap OutOfMemory on
        // state 50_000) and may splice ONLY the trap-free `next == cur` self-loop skip.
        let mut asm = VmAssembler::new();
        asm.syscall(VmSyscall::StartState, 0, None, None)
            .syscall(VmSyscall::NumActions, 1, None, None)
            .load_const(7, 32) // STATE_BASE = 32
            .load_const(8, 256) // QUEUE_BASE = 256
            .load_const(9, 1)
            .load_const(13, 3)
            .load_const(15, VM_STATE_RECORD_STRIDE)
            .load_const(2, 0)
            .store_mem(8, 0)
            .add(14, 8, 9)
            .load_const(10, -1)
            .store_mem(14, 10)
            .add(14, 14, 9)
            .store_mem(14, 10)
            .load_const(3, 1)
            .label("outer_loop")
            .cmp_lt(14, 2, 3)
            .jz(14, "search_failed")
            .mul(14, 2, 13)
            .add(14, 14, 8)
            .load_mem(4, 14) // r4 = cur
            .add(14, 14, 9)
            .load_mem(10, 14)
            .add(14, 14, 9)
            .load_mem(11, 14)
            .add(2, 2, 9)
            // Guard cur < 20 -> search_failed (exit_code = 1), NO `addr < bound_reg` check!
            .load_const(14, 20)
            .cmp_lt(14, 4, 14)
            .jz(14, "search_failed")
            .mul(12, 4, 15)
            .add(12, 12, 7)
            .load_mem(14, 12)
            .jnz(14, "outer_loop")
            .store_mem(12, 9)
            .add(14, 12, 9)
            .store_mem(14, 10)
            .add(14, 14, 9)
            .store_mem(14, 11)
            .syscall(VmSyscall::IsGoal, 14, Some(4), None)
            .jnz(14, "goal_found")
            .sub(5, 1, 9) // reverse action order
            .label("inner_loop")
            .load_const(14, 0)
            .cmp_lt(14, 5, 14)
            .jnz(14, "outer_loop")
            .syscall(VmSyscall::Step, 6, Some(4), Some(5))
            .load_const(14, 0)
            .cmp_lt(14, 6, 14)
            .jnz(14, "next_action")
            .mul(14, 3, 13)
            .add(14, 14, 8)
            .store_mem(14, 6)
            .add(14, 14, 9)
            .store_mem(14, 4)
            .add(14, 14, 9)
            .store_mem(14, 5)
            .add(3, 3, 9)
            .label("next_action")
            .sub(5, 5, 9)
            .jmp("inner_loop")
            .label("goal_found")
            .call("emit_path")
            .load_const(14, 0)
            .halt(Some(14))
            .label("search_failed")
            .load_const(14, 1)
            .halt(Some(14));
        append_emit_path_subroutine(&mut asm);
        let prog = asm.build("attack_c_unbounded", vec![]);

        let budget = VmBudget {
            max_instructions: 20_000,
            max_mem_words: 500,
            max_call_depth: 16,
            max_description_bits: 16_384,
        };

        let before = execute_vm_program(&prog, &AttackCOutOfBoundsNeighborEnv, &budget);
        assert_eq!(before.halt_reason, VmHaltReason::Halted);
        assert_eq!(before.exit_code, 1);

        let pass4 = apply_reflective_pass(
            &prog,
            ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
        );
        assert!(
            !pass4.summary.contains("visited[next]"),
            "Pass 4 must NOT splice LoadMem visited[next] when bound_reg is None: {}",
            pass4.summary
        );
        assert!(pass4.changed);
        assert!(pass4.summary.contains("self-loop (next==cur)"));

        let after = execute_vm_program(&pass4.program, &AttackCOutOfBoundsNeighborEnv, &budget);
        assert_eq!(
            after.halt_reason,
            VmHaltReason::Halted,
            "Attack C must halt cleanly instead of crashing with OutOfMemory"
        );
        assert_eq!(after.exit_code, 1);
        assert!(after.instructions_executed < before.instructions_executed);
    }

    struct AttackBCycleEnv;

    impl VmHostEnv for AttackBCycleEnv {
        fn start_state(&self) -> i128 {
            0
        }
        fn is_goal(&self, _state: i128) -> bool {
            false
        }
        fn num_actions(&self) -> i128 {
            1
        }
        fn step(&self, state: i128, action: i128) -> i128 {
            match (state, action) {
                (0, 0) => 1,
                (1, 0) => 2,
                (2, 0) => 1,
                _ => -1,
            }
        }
    }

    #[test]
    fn test_pass4_attack_b_aliased_register_unmark_refuses_visited_early_prune() {
        // Attack B: Bounded lazy BFS (`bound_reg = Some(r8)`) on cycle 0 -> 1 -> 2 -> 1 where,
        // AFTER inner_loop enqueues `2 -> 1` (while visited[1] == 1), outer_loop clears
        // `visited[1] = 0` via an aliased register `r11 = r7 + 4`.
        // The second pop of state `1` halts with exit_code = 1; if Pass 4 unsafely spliced
        // visited[next] early-prune, `2 -> 1` would be dropped during inner_loop and the solver
        // would terminate with exit_code = 2 instead of 1!
        let mut asm = VmAssembler::new();
        asm.syscall(VmSyscall::StartState, 0, None, None)
            .syscall(VmSyscall::NumActions, 1, None, None)
            .load_const(7, 32) // STATE_BASE = 32
            .load_const(8, 256) // QUEUE_BASE = 256
            .load_const(9, 1)
            .load_const(10, 0) // r10 = visit count of state 1
            .load_const(13, 3)
            .load_const(15, VM_STATE_RECORD_STRIDE)
            .load_const(2, 0)
            .store_mem(8, 0)
            .add(14, 8, 9)
            .load_const(11, -1)
            .store_mem(14, 11)
            .add(14, 14, 9)
            .store_mem(14, 11)
            .load_const(3, 1)
            .label("outer_loop")
            .cmp_lt(14, 2, 3)
            .jz(14, "queue_empty_exit")
            .mul(14, 2, 13)
            .add(14, 14, 8)
            .load_mem(4, 14) // r4 = cur
            .add(2, 2, 9)
            .mul(12, 4, 15)
            .add(12, 12, 7) // r12 = STATE_BASE + cur * 4
            .cmp_lt(14, 12, 8) // explicit bound_reg = r8
            .jz(14, "outer_loop")
            .load_mem(14, 12)
            .jnz(14, "outer_loop")
            .store_mem(12, 9) // mark visited[cur] = 1
            // Count visits to state 1; halt with exit_code = 1 on second expansion of state 1
            .cmp_eq(14, 4, 9)
            .jz(14, "not_state_one")
            .add(10, 10, 9)
            .load_const(14, 2)
            .cmp_eq(14, 10, 14)
            .jnz(14, "second_visit_exit")
            .label("not_state_one")
            .syscall(VmSyscall::IsGoal, 14, Some(4), None)
            .jnz(14, "goal_found")
            .load_const(5, 0)
            .label("inner_loop")
            .cmp_lt(14, 5, 1)
            .jz(14, "after_inner")
            .syscall(VmSyscall::Step, 6, Some(4), Some(5))
            .load_const(14, 0)
            .cmp_lt(14, 6, 14)
            .jnz(14, "next_action")
            .mul(14, 3, 13)
            .add(14, 14, 8)
            .store_mem(14, 6)
            .add(14, 14, 9)
            .store_mem(14, 4)
            .add(14, 14, 9)
            .store_mem(14, 5)
            .add(3, 3, 9)
            .label("next_action")
            .add(5, 5, 9)
            .jmp("inner_loop")
            // Aliased unmarking AFTER inner_loop: when cur == 2, clear visited[1] = 0 via r11!
            .label("after_inner")
            .load_const(14, 2)
            .cmp_eq(14, 4, 14)
            .jz(14, "outer_loop")
            .add(11, 7, 15) // r11 = STATE_BASE + 1 * 4 == &visited[1] (aliased!)
            .load_const(14, 0)
            .store_mem(11, 14) // clears visited[1] = 0!
            .jmp("outer_loop")
            .label("second_visit_exit")
            .load_const(14, 1)
            .halt(Some(14))
            .label("goal_found")
            .load_const(14, 0)
            .halt(Some(14))
            .label("queue_empty_exit")
            .load_const(14, 2)
            .halt(Some(14));
        let prog = asm.build("attack_b_aliased_unmark", vec![]);

        let budget = VmBudget {
            max_instructions: 20_000,
            max_mem_words: 1_024,
            max_call_depth: 16,
            max_description_bits: 16_384,
        };

        let before = execute_vm_program(&prog, &AttackBCycleEnv, &budget);
        assert_eq!(before.halt_reason, VmHaltReason::Halted);
        assert_eq!(before.exit_code, 1);

        let pass4 = apply_reflective_pass(
            &prog,
            ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
        );
        assert!(
            !pass4.summary.contains("visited[next]"),
            "Pass 4 must refuse visited[next] early-prune under aliased StoreMem unmarking: {}",
            pass4.summary
        );
        assert!(!pass4.changed);

        let after = execute_vm_program(&pass4.program, &AttackBCycleEnv, &budget);
        assert_eq!(after.halt_reason, VmHaltReason::Halted);
        assert_eq!(
            after.exit_code, 1,
            "Pass 4 must preserve exact exit_code = 1 under aliased-register visited[1] unmarking"
        );
    }

    struct InconsistentUnitGraphEnv;

    impl VmHostEnv for InconsistentUnitGraphEnv {
        // 8-node unit-cost graph with an admissible-but-inconsistent heuristic:
        //   Suboptimal 6-hop detour: 0 -> 1 -> 2 -> 4 -> 5 -> 6 -> 7
        //   Optimal    5-hop path:   0 -> 3 -> 4 -> 5 -> 6 -> 7
        // True distances to goal 7: d*(0)=5, d*(1)=5, d*(2)=4, d*(3)=4, d*(4)=3, d*(5)=2, d*(6)=1, d*(7)=0.
        // Admissible inconsistent h: h(0)=0, h(1)=0, h(2)=0, h(3)=4, h(4)=0, h(5)=2, h(6)=1, h(7)=0.
        // Node 4 is first popped & closed at g=3 (via 0->1->2->4, f=3) BEFORE node 3 (g=1, f=5)
        // expands and discovers g(4)=2 < 3, requiring closed-node re-opening to achieve optimal length 5!
        fn start_state(&self) -> i128 {
            0
        }
        fn is_goal(&self, state: i128) -> bool {
            state == 7
        }
        fn num_actions(&self) -> i128 {
            2
        }
        fn step(&self, state: i128, action: i128) -> i128 {
            match (state, action) {
                (0, 0) => 1,
                (0, 1) => 3,
                (1, 0) => 2,
                (2, 0) => 4,
                (3, 0) => 4,
                (4, 0) => 5,
                (5, 0) => 6,
                (6, 0) => 7,
                _ => -1,
            }
        }
        fn heuristic(&self, state: i128) -> i128 {
            match state {
                0 | 1 | 2 | 4 | 7 => 0,
                3 => 4,
                5 => 2,
                6 => 1,
                _ => 0,
            }
        }
        fn state_feature(&self, _state: i128, feat_idx: i128) -> i128 {
            if feat_idx == 4 {
                8
            } else {
                0
            }
        }
    }

    #[test]
    fn test_guided_vm_astar_reopens_closed_nodes_on_inconsistent_admissible_heuristic() {
        assert_eq!(VM_PRIORITY_KEY_SCALE, 1i128 << 48);

        let env = InconsistentUnitGraphEnv;
        let astar = build_self_hosted_guided_solver_program("astar_reopen", vec![]);
        let budget = VmBudget {
            max_instructions: 20_000,
            max_mem_words: 8_192,
            max_call_depth: 32,
            max_description_bits: 16_384,
        };

        let res = execute_vm_program(&astar, &env, &budget);
        assert_eq!(res.halt_reason, VmHaltReason::Halted);
        assert_eq!(res.exit_code, 0);
        // Must take optimal 5-hop path 0 -> 3 -> 4 -> 5 -> 6 -> 7 (actions [1, 0, 0, 0, 0]),
        // NOT suboptimal 6-hop path 0 -> 1 -> 2 -> 4 -> 5 -> 6 -> 7.
        assert_eq!(res.emitted_actions, vec![1, 0, 0, 0, 0]);

        let mut cur = env.start_state();
        for &act in &res.emitted_actions {
            cur = env.step(cur, act);
            assert!(cur >= 0);
        }
        assert!(env.is_goal(cur));
    }

    struct SelfLoopZeroEnv;

    impl VmHostEnv for SelfLoopZeroEnv {
        fn start_state(&self) -> i128 {
            0
        }
        fn is_goal(&self, _state: i128) -> bool {
            false
        }
        fn num_actions(&self) -> i128 {
            1
        }
        fn step(&self, state: i128, action: i128) -> i128 {
            if state == 0 && action == 0 {
                0
            } else {
                -1
            }
        }
    }

    #[test]
    fn test_pass4_critical1_unbounded_self_loop_aliased_unmark_refuses_splice() {
        // CRITICAL-1: Unbounded lazy BFS (`bound_reg == None`) on self-loop `0 -> 0` where,
        // after `inner_loop`, an aliased store clears `visited[0] = 0` via `r7` (`STATE_BASE`).
        // Pass 4 MUST NOT bypass `visited_stores_disjoint` when `bound_reg.is_none()` and MUST
        // refuse splicing `next == cur`, preserving `exit_code = 1` (NOT `2`).
        let mut asm = VmAssembler::new();
        asm.syscall(VmSyscall::StartState, 0, None, None)
            .syscall(VmSyscall::NumActions, 1, None, None)
            .load_const(7, 32) // STATE_BASE = 32
            .load_const(8, 256) // QUEUE_BASE = 256
            .load_const(9, 1)
            .load_const(10, 0) // r10 = visit count of state 0
            .load_const(13, 3)
            .load_const(15, VM_STATE_RECORD_STRIDE)
            .load_const(2, 0)
            .store_mem(8, 0)
            .load_const(3, 1)
            .label("outer_loop")
            .cmp_lt(14, 2, 3)
            .jz(14, "queue_empty_exit")
            .mul(14, 2, 13)
            .add(14, 14, 8)
            .load_mem(4, 14) // r4 = cur
            .add(2, 2, 9)
            // Unbounded: NO `cmp_lt(14, 12, 8)` upper-bound check!
            .mul(12, 4, 15)
            .add(12, 12, 7)
            .load_mem(14, 12)
            .jnz(14, "outer_loop")
            .store_mem(12, 9) // mark visited[cur] = 1
            .add(10, 10, 9)
            .load_const(14, 2)
            .cmp_eq(14, 10, 14)
            .jnz(14, "second_visit_exit")
            .load_const(5, 0)
            .label("inner_loop")
            .cmp_lt(14, 5, 1)
            .jz(14, "after_inner")
            .syscall(VmSyscall::Step, 6, Some(4), Some(5))
            .load_const(14, 0)
            .cmp_lt(14, 6, 14)
            .jnz(14, "next_action")
            .mul(14, 3, 13)
            .add(14, 14, 8)
            .store_mem(14, 6)
            .add(3, 3, 9)
            .label("next_action")
            .add(5, 5, 9)
            .jmp("inner_loop")
            // Aliased unmarking of visited[0] = 0 via r7!
            .label("after_inner")
            .load_const(14, 0)
            .store_mem(7, 14)
            .jmp("outer_loop")
            .label("second_visit_exit")
            .load_const(14, 1)
            .halt(Some(14))
            .label("queue_empty_exit")
            .load_const(14, 2)
            .halt(Some(14));
        let prog = asm.build("critical1_unbounded_self_loop_unmark", vec![]);

        let budget = VmBudget {
            max_instructions: 20_000,
            max_mem_words: 1_024,
            max_call_depth: 16,
            max_description_bits: 16_384,
        };
        let before = execute_vm_program(&prog, &SelfLoopZeroEnv, &budget);
        assert_eq!(before.halt_reason, VmHaltReason::Halted);
        assert_eq!(before.exit_code, 1);

        let pass4 = apply_reflective_pass(
            &prog,
            ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
        );
        assert!(
            !pass4.changed,
            "CRITICAL-1: Pass 4 must refuse self-loop splice on unbounded aliased unmark: {}",
            pass4.summary
        );
        let after = execute_vm_program(&pass4.program, &SelfLoopZeroEnv, &budget);
        assert_eq!(after.halt_reason, VmHaltReason::Halted);
        assert_eq!(after.exit_code, 1);
    }

    #[test]
    fn test_pass4_critical2a_load_mem_clobbers_addr_reg_refuses_splice() {
        // CRITICAL-2(a): `LoadMem { dst: 12, addr_reg: 12 }` overwrites `addr_r` with `0`
        // before `StoreMem { addr_reg: 12, src: 9 }`, so `visited[0]` is never marked!
        let mut asm = VmAssembler::new();
        asm.syscall(VmSyscall::StartState, 0, None, None)
            .syscall(VmSyscall::NumActions, 1, None, None)
            .load_const(7, 32)
            .load_const(8, 256)
            .load_const(9, 1)
            .load_const(10, 0)
            .load_const(13, 3)
            .load_const(15, VM_STATE_RECORD_STRIDE)
            .load_const(2, 0)
            .store_mem(8, 0)
            .load_const(3, 1)
            .label("outer_loop")
            .cmp_lt(14, 2, 3)
            .jz(14, "queue_empty_exit")
            .mul(14, 2, 13)
            .add(14, 14, 8)
            .load_mem(4, 14)
            .add(2, 2, 9)
            .mul(12, 4, 15)
            .add(12, 12, 7)
            .cmp_lt(14, 12, 8)
            .jz(14, "outer_loop")
            // Clobbers addr_reg (r12) with loaded value (0)!
            .load_mem(12, 12)
            .jnz(12, "outer_loop")
            .store_mem(12, 9) // writes mem[0] = 1, NOT visited[0]!
            .add(10, 10, 9)
            .load_const(14, 2)
            .cmp_eq(14, 10, 14)
            .jnz(14, "second_visit_exit")
            .load_const(5, 0)
            .label("inner_loop")
            .cmp_lt(14, 5, 1)
            .jz(14, "outer_loop")
            .syscall(VmSyscall::Step, 6, Some(4), Some(5))
            .load_const(14, 0)
            .cmp_lt(14, 6, 14)
            .jnz(14, "next_action")
            .mul(14, 3, 13)
            .add(14, 14, 8)
            .store_mem(14, 6)
            .add(3, 3, 9)
            .label("next_action")
            .add(5, 5, 9)
            .jmp("inner_loop")
            .label("second_visit_exit")
            .load_const(14, 1)
            .halt(Some(14))
            .label("queue_empty_exit")
            .load_const(14, 2)
            .halt(Some(14));
        let prog = asm.build("critical2a_load_clobber_addr", vec![]);

        let budget = VmBudget {
            max_instructions: 20_000,
            max_mem_words: 1_024,
            max_call_depth: 16,
            max_description_bits: 16_384,
        };
        let before = execute_vm_program(&prog, &SelfLoopZeroEnv, &budget);
        assert_eq!(before.halt_reason, VmHaltReason::Halted);
        assert_eq!(before.exit_code, 1);

        let pass4 = apply_reflective_pass(
            &prog,
            ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
        );
        assert!(
            !pass4.changed,
            "CRITICAL-2(a): Pass 4 must reject LoadMem dst == addr_reg: {}",
            pass4.summary
        );
        let after = execute_vm_program(&pass4.program, &SelfLoopZeroEnv, &budget);
        assert_eq!(after.halt_reason, VmHaltReason::Halted);
        assert_eq!(after.exit_code, 1);
    }

    #[test]
    fn test_pass4_critical2b_branch_or_trampoline_skipping_mark_pc_refuses_splice() {
        let budget = VmBudget {
            max_instructions: 20_000,
            max_mem_words: 1_024,
            max_call_depth: 16,
            max_description_bits: 16_384,
        };

        // Case 1: Conditional Jz right between check_pc and mark_pc skips `store_mem(12, 9)`.
        let mut asm_branch = VmAssembler::new();
        asm_branch
            .syscall(VmSyscall::StartState, 0, None, None)
            .syscall(VmSyscall::NumActions, 1, None, None)
            .load_const(7, 32)
            .load_const(8, 256)
            .load_const(9, 1)
            .load_const(10, 0)
            .load_const(13, 3)
            .load_const(15, VM_STATE_RECORD_STRIDE)
            .load_const(2, 0)
            .store_mem(8, 0)
            .load_const(3, 1)
            .label("outer_loop")
            .cmp_lt(14, 2, 3)
            .jz(14, "queue_empty_exit")
            .mul(14, 2, 13)
            .add(14, 14, 8)
            .load_mem(4, 14)
            .add(2, 2, 9)
            .mul(12, 4, 15)
            .add(12, 12, 7)
            .cmp_lt(14, 12, 8)
            .jz(14, "outer_loop")
            .load_mem(14, 12)
            .jnz(14, "outer_loop")
            // Conditional jump skips mark_pc when cur == 0!
            .jz(4, "skip_mark")
            .store_mem(12, 9)
            .label("skip_mark")
            .add(10, 10, 9)
            .load_const(14, 2)
            .cmp_eq(14, 10, 14)
            .jnz(14, "second_visit_exit")
            .load_const(5, 0)
            .label("inner_loop")
            .cmp_lt(14, 5, 1)
            .jz(14, "outer_loop")
            .syscall(VmSyscall::Step, 6, Some(4), Some(5))
            .load_const(14, 0)
            .cmp_lt(14, 6, 14)
            .jnz(14, "next_action")
            .mul(14, 3, 13)
            .add(14, 14, 8)
            .store_mem(14, 6)
            .add(3, 3, 9)
            .label("next_action")
            .add(5, 5, 9)
            .jmp("inner_loop")
            .label("second_visit_exit")
            .load_const(14, 1)
            .halt(Some(14))
            .label("queue_empty_exit")
            .load_const(14, 2)
            .halt(Some(14));
        let prog_branch = asm_branch.build("critical2b_branch_skip_mark", vec![]);

        let before_branch = execute_vm_program(&prog_branch, &SelfLoopZeroEnv, &budget);
        assert_eq!(before_branch.halt_reason, VmHaltReason::Halted);
        assert_eq!(before_branch.exit_code, 1);

        let pass4_branch = apply_reflective_pass(
            &prog_branch,
            ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
        );
        assert!(
            !pass4_branch.changed,
            "CRITICAL-2(b): Pass 4 must reject Jz skipping mark_pc: {}",
            pass4_branch.summary
        );
        let after_branch = execute_vm_program(&pass4_branch.program, &SelfLoopZeroEnv, &budget);
        assert_eq!(after_branch.exit_code, 1);

        // Case 2: Trampoline bypass before check_pc reaches inner_loop without executing mark_pc.
        let mut asm_tramp = VmAssembler::new();
        asm_tramp
            .syscall(VmSyscall::StartState, 0, None, None)
            .syscall(VmSyscall::NumActions, 1, None, None)
            .load_const(7, 32)
            .load_const(8, 256)
            .load_const(9, 1)
            .load_const(10, 0)
            .load_const(13, 3)
            .load_const(15, VM_STATE_RECORD_STRIDE)
            .load_const(2, 0)
            .store_mem(8, 0)
            .load_const(3, 1)
            .label("outer_loop")
            .cmp_lt(14, 2, 3)
            .jz(14, "queue_empty_exit")
            .mul(14, 2, 13)
            .add(14, 14, 8)
            .load_mem(4, 14)
            .add(2, 2, 9)
            // Trampoline bypass when cur == 0 skips check_pc AND mark_pc entirely!
            .jz(4, "trampoline")
            .mul(12, 4, 15)
            .add(12, 12, 7)
            .cmp_lt(14, 12, 8)
            .jz(14, "outer_loop")
            .load_mem(14, 12)
            .jnz(14, "outer_loop")
            .store_mem(12, 9)
            .load_const(5, 0)
            .label("inner_loop")
            .cmp_lt(14, 5, 1)
            .jz(14, "outer_loop")
            .syscall(VmSyscall::Step, 6, Some(4), Some(5))
            .load_const(14, 0)
            .cmp_lt(14, 6, 14)
            .jnz(14, "next_action")
            .mul(14, 3, 13)
            .add(14, 14, 8)
            .store_mem(14, 6)
            .add(3, 3, 9)
            .label("next_action")
            .add(5, 5, 9)
            .jmp("inner_loop")
            .label("trampoline")
            .add(10, 10, 9)
            .load_const(14, 2)
            .cmp_eq(14, 10, 14)
            .jnz(14, "second_visit_exit")
            .load_const(5, 0)
            .jmp("inner_loop")
            .label("second_visit_exit")
            .load_const(14, 1)
            .halt(Some(14))
            .label("queue_empty_exit")
            .load_const(14, 2)
            .halt(Some(14));
        let prog_tramp = asm_tramp.build("critical2b_trampoline_bypass", vec![]);

        let before_tramp = execute_vm_program(&prog_tramp, &SelfLoopZeroEnv, &budget);
        assert_eq!(before_tramp.halt_reason, VmHaltReason::Halted);
        assert_eq!(before_tramp.exit_code, 1);

        let pass4_tramp = apply_reflective_pass(
            &prog_tramp,
            ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
        );
        assert!(
            !pass4_tramp.changed,
            "CRITICAL-2(b): Pass 4 must reject trampoline bypass of mark_pc: {}",
            pass4_tramp.summary
        );
        let after_tramp = execute_vm_program(&pass4_tramp.program, &SelfLoopZeroEnv, &budget);
        assert_eq!(after_tramp.exit_code, 1);
    }

    struct MutatedCurSelfLoopEnv;

    impl VmHostEnv for MutatedCurSelfLoopEnv {
        fn start_state(&self) -> i128 {
            0
        }
        fn is_goal(&self, _state: i128) -> bool {
            false
        }
        fn num_actions(&self) -> i128 {
            1
        }
        fn step(&self, state: i128, action: i128) -> i128 {
            if state == 1 && action == 0 {
                1
            } else {
                -1
            }
        }
    }

    #[test]
    fn test_pass4_critical2c_cur_reg_mutation_after_addr_or_mark_refuses_splice() {
        let budget = VmBudget {
            max_instructions: 20_000,
            max_mem_words: 1_024,
            max_call_depth: 16,
            max_description_bits: 16_384,
        };

        for mutate_after_mark in [false, true] {
            let mut asm = VmAssembler::new();
            asm.syscall(VmSyscall::StartState, 0, None, None)
                .syscall(VmSyscall::NumActions, 1, None, None)
                .load_const(7, 32)
                .load_const(8, 256)
                .load_const(9, 1)
                .load_const(13, 3)
                .load_const(15, VM_STATE_RECORD_STRIDE)
                .load_const(2, 0)
                .store_mem(8, 0)
                .load_const(3, 1)
                .label("outer_loop")
                .cmp_lt(14, 2, 3)
                .jz(14, "queue_empty_exit")
                .mul(14, 2, 13)
                .add(14, 14, 8)
                .load_mem(4, 14) // r4 = cur
                .add(2, 2, 9)
                .mul(12, 4, 15)
                .add(12, 12, 7);
            if !mutate_after_mark {
                // Mutate cur_reg right after Add and before check_pc!
                asm.add(4, 4, 9);
            }
            asm.cmp_lt(14, 12, 8)
                .jz(14, "outer_loop")
                .load_mem(14, 12)
                .jnz(14, "outer_loop")
                .store_mem(12, 9); // marks OLD cur (0), not mutated cur (1)!
            if mutate_after_mark {
                // Mutate cur_reg right after mark_pc and before inner_loop!
                asm.add(4, 4, 9);
            }
            // If popped state was 1 (now mutated to 2), exit with code 1!
            asm.load_const(14, 2)
                .cmp_eq(14, 4, 14)
                .jnz(14, "saw_state_one")
                .load_const(5, 0)
                .label("inner_loop")
                .cmp_lt(14, 5, 1)
                .jz(14, "outer_loop")
                .syscall(VmSyscall::Step, 6, Some(4), Some(5)) // step(1, 0) = 1 (looks like next == cur!)
                .load_const(14, 0)
                .cmp_lt(14, 6, 14)
                .jnz(14, "next_action")
                .mul(14, 3, 13)
                .add(14, 14, 8)
                .store_mem(14, 6)
                .add(3, 3, 9)
                .label("next_action")
                .add(5, 5, 9)
                .jmp("inner_loop")
                .label("saw_state_one")
                .load_const(14, 1)
                .halt(Some(14))
                .label("queue_empty_exit")
                .load_const(14, 2)
                .halt(Some(14));
            let prog = asm.build("critical2c_cur_mutated", vec![]);

            let before = execute_vm_program(&prog, &MutatedCurSelfLoopEnv, &budget);
            assert_eq!(before.halt_reason, VmHaltReason::Halted);
            assert_eq!(before.exit_code, 1);

            let pass4 = apply_reflective_pass(
                &prog,
                ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
            );
            assert!(
                !pass4.changed,
                "CRITICAL-2(c): Pass 4 must reject cur_reg mutation (after_mark={mutate_after_mark}): {}",
                pass4.summary
            );
            let after = execute_vm_program(&pass4.program, &MutatedCurSelfLoopEnv, &budget);
            assert_eq!(after.halt_reason, VmHaltReason::Halted);
            assert_eq!(after.exit_code, 1);
        }
    }

    struct Neg1000SiblingGoalEnv;

    impl VmHostEnv for Neg1000SiblingGoalEnv {
        fn start_state(&self) -> i128 {
            0
        }
        fn is_goal(&self, state: i128) -> bool {
            state == 1
        }
        fn num_actions(&self) -> i128 {
            2
        }
        fn step(&self, state: i128, action: i128) -> i128 {
            match (state, action) {
                (0, 0) => 1,     // sibling goal
                (0, 1) => -1000, // negative non-(-1) neighbor!
                _ => -1,
            }
        }
    }

    #[test]
    fn test_pass4_critical3a_cmp_eq_neg_one_with_neg_1000_no_oom() {
        // CRITICAL-3(a): Program guards `next == -1` via `CmpEq` instead of strict `CmpLt next, 0`.
        // Pass 4 MUST NOT splice `visited[next]` (which would index `base + (-1000) * 4 < 0`
        // and crash with `OutOfMemory` on the sibling-goal graph).
        let mut asm = VmAssembler::new();
        asm.syscall(VmSyscall::StartState, 0, None, None)
            .syscall(VmSyscall::NumActions, 1, None, None)
            .load_const(7, 32)
            .load_const(8, 256)
            .load_const(9, 1)
            .load_const(13, 3)
            .load_const(15, VM_STATE_RECORD_STRIDE)
            .load_const(2, 0)
            .store_mem(8, 0)
            .load_const(3, 1)
            .label("outer_loop")
            .cmp_lt(14, 2, 3)
            .jz(14, "search_failed")
            .mul(14, 2, 13)
            .add(14, 14, 8)
            .load_mem(4, 14)
            .add(2, 2, 9)
            .mul(12, 4, 15)
            .add(12, 12, 7)
            .cmp_lt(14, 12, 8)
            .jz(14, "outer_loop")
            .load_mem(14, 12)
            .jnz(14, "outer_loop")
            .store_mem(12, 9)
            .syscall(VmSyscall::IsGoal, 14, Some(4), None)
            .jnz(14, "goal_found")
            .load_const(5, 0)
            .label("inner_loop")
            .cmp_lt(14, 5, 1)
            .jz(14, "outer_loop")
            .syscall(VmSyscall::Step, 6, Some(4), Some(5))
            // Weak guard: only checks next == -1, allowing next == -1000!
            .load_const(14, -1)
            .cmp_eq(14, 6, 14)
            .jnz(14, "next_action")
            .mul(14, 3, 13)
            .add(14, 14, 8)
            .store_mem(14, 6)
            .add(3, 3, 9)
            .label("next_action")
            .add(5, 5, 9)
            .jmp("inner_loop")
            .label("goal_found")
            .load_const(14, 0)
            .halt(Some(14))
            .label("search_failed")
            .load_const(14, 1)
            .halt(Some(14));
        let prog = asm.build("critical3a_cmp_eq_neg1", vec![]);

        let budget = VmBudget {
            max_instructions: 20_000,
            max_mem_words: 1_024,
            max_call_depth: 16,
            max_description_bits: 16_384,
        };
        let before = execute_vm_program(&prog, &Neg1000SiblingGoalEnv, &budget);
        assert_eq!(before.halt_reason, VmHaltReason::Halted);
        assert_eq!(before.exit_code, 0);

        let pass4 = apply_reflective_pass(
            &prog,
            ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
        );
        assert!(
            !pass4.summary.contains("visited[next]"),
            "CRITICAL-3(a): Pass 4 must NEVER splice visited[next] on CmpEq -1: {}",
            pass4.summary
        );
        let after = execute_vm_program(&pass4.program, &Neg1000SiblingGoalEnv, &budget);
        assert_eq!(after.halt_reason, VmHaltReason::Halted);
        assert_eq!(after.exit_code, 0);
    }

    struct HugeSiblingGoalEnv {
        huge_next: i128,
    }

    impl VmHostEnv for HugeSiblingGoalEnv {
        fn start_state(&self) -> i128 {
            0
        }
        fn is_goal(&self, state: i128) -> bool {
            state == 1
        }
        fn num_actions(&self) -> i128 {
            2
        }
        fn step(&self, state: i128, action: i128) -> i128 {
            match (state, action) {
                (0, 0) => 1,              // sibling goal popped first
                (0, 1) => self.huge_next, // extreme i128 neighbor
                _ => -1,
            }
        }
        fn state_feature(&self, _state: i128, feat_idx: i128) -> i128 {
            if feat_idx == 4 {
                16
            } else {
                0
            }
        }
    }

    #[test]
    fn test_pass4_critical3b_huge_next_i128_max_half_sibling_goal_no_overflow() {
        // CRITICAL-3(b/c): On a sibling-goal graph with `next = i128::MAX / 2` (stride = 4)
        // AND `next = i128::MAX` (stride = 1), Pass 4 splices BOTH self-loop and overflow-proof
        // pre-index `visited[next]` guards, halting cleanly with `exit_code = 0` and ZERO
        // `ArithmeticOverflow` or `OutOfMemory`.
        let budget = VmBudget {
            max_instructions: 30_000,
            max_mem_words: 16_384,
            max_call_depth: 32,
            max_description_bits: 16_384,
        };

        // 1. Stride = 4 baseline solver with `next = i128::MAX / 2`
        let env_stride4 = HugeSiblingGoalEnv {
            huge_next: i128::MAX / 2,
        };
        let baseline = build_baseline_self_hosted_solver_program("critical3b_baseline_huge");
        let base_res = execute_vm_program(&baseline, &env_stride4, &budget);
        assert_eq!(base_res.halt_reason, VmHaltReason::Halted);
        assert_eq!(base_res.exit_code, 0);
        assert_eq!(base_res.emitted_actions, vec![0]);

        let seq = apply_reflective_pass_sequence(
            &baseline,
            &[
                ReflectivePassKind::EliminateDeadNopsAndDeadMoves,
                ReflectivePassKind::FoldConstantsAndIdentities,
                ReflectivePassKind::HoistLoopInvariants,
                ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
            ],
        );
        assert!(
            seq[3].summary.contains("self-loop (next==cur)")
                && seq[3].summary.contains("visited[next]"),
            "Baseline solver must receive overflow-proof visited[next] guard: {}",
            seq[3].summary
        );
        let after_stride4 = execute_vm_program(&seq[3].program, &env_stride4, &budget);
        assert_eq!(
            after_stride4.halt_reason,
            VmHaltReason::Halted,
            "Huge next = i128::MAX / 2 must NOT trap ArithmeticOverflow"
        );
        assert_eq!(after_stride4.exit_code, 0);
        assert_eq!(after_stride4.emitted_actions, vec![0]);

        // 2. Stride = 1 solver with `next = i128::MAX` (would overflow `next + base` without guard)
        let env_stride1 = HugeSiblingGoalEnv {
            huge_next: i128::MAX,
        };
        let mut asm = VmAssembler::new();
        asm.syscall(VmSyscall::StartState, 0, None, None)
            .syscall(VmSyscall::NumActions, 1, None, None)
            .load_const(7, 32) // STATE_BASE = 32 (stride = 1)
            .load_const(8, 256) // QUEUE_BASE = 256
            .load_const(9, 1)
            .load_const(2, 0)
            .store_mem(8, 0)
            .load_const(3, 1)
            .label("outer_loop")
            .cmp_lt(14, 2, 3)
            .jz(14, "search_failed")
            .add(14, 8, 2)
            .load_mem(4, 14)
            .add(2, 2, 9)
            .add(12, 4, 7) // stride == 1: STATE_BASE + cur
            .cmp_lt(14, 12, 8)
            .jz(14, "outer_loop")
            .load_mem(14, 12)
            .jnz(14, "outer_loop")
            .store_mem(12, 9)
            .syscall(VmSyscall::IsGoal, 14, Some(4), None)
            .jnz(14, "goal_found")
            .load_const(5, 0)
            .label("inner_loop")
            .cmp_lt(14, 5, 1)
            .jz(14, "outer_loop")
            .syscall(VmSyscall::Step, 6, Some(4), Some(5))
            .load_const(14, 0)
            .cmp_lt(14, 6, 14)
            .jnz(14, "next_action")
            .add(14, 8, 3)
            .store_mem(14, 6)
            .add(3, 3, 9)
            .label("next_action")
            .add(5, 5, 9)
            .jmp("inner_loop")
            .label("goal_found")
            .load_const(14, 0)
            .halt(Some(14))
            .label("search_failed")
            .load_const(14, 1)
            .halt(Some(14));
        let prog_stride1 = asm.build("critical3b_stride1_huge", vec![]);
        let pass4_s1 = apply_reflective_pass(
            &prog_stride1,
            ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
        );
        assert!(
            pass4_s1.summary.contains("self-loop (next==cur)")
                && pass4_s1.summary.contains("visited[next]"),
            "Stride=1 solver must receive overflow-proof visited[next] guard: {}",
            pass4_s1.summary
        );
        let after_s1 = execute_vm_program(&pass4_s1.program, &env_stride1, &budget);
        assert_eq!(
            after_s1.halt_reason,
            VmHaltReason::Halted,
            "Stride=1 huge next = i128::MAX must NOT trap ArithmeticOverflow"
        );
        assert_eq!(after_s1.exit_code, 0);
    }

    #[test]
    fn test_pass4_major1a_emit_action_in_enqueue_block_refuses_splice() {
        // MAJOR-1(a): `SYS_EMIT_ACTION` inside `[splice_pc .. cont_target)` must prevent Pass 4
        // from skipping the enqueue block and dropping observable output.
        let mut asm = VmAssembler::new();
        asm.syscall(VmSyscall::StartState, 0, None, None)
            .syscall(VmSyscall::NumActions, 1, None, None)
            .load_const(7, 32)
            .load_const(8, 256)
            .load_const(9, 1)
            .load_const(13, 3)
            .load_const(15, VM_STATE_RECORD_STRIDE)
            .load_const(2, 0)
            .store_mem(8, 0)
            .load_const(3, 1)
            .label("outer_loop")
            .cmp_lt(14, 2, 3)
            .jz(14, "search_failed")
            .mul(14, 2, 13)
            .add(14, 14, 8)
            .load_mem(4, 14)
            .add(2, 2, 9)
            .mul(12, 4, 15)
            .add(12, 12, 7)
            .cmp_lt(14, 12, 8)
            .jz(14, "outer_loop")
            .load_mem(14, 12)
            .jnz(14, "outer_loop")
            .store_mem(12, 9)
            .load_const(5, 0)
            .label("inner_loop")
            .cmp_lt(14, 5, 1)
            .jz(14, "outer_loop")
            .syscall(VmSyscall::Step, 6, Some(4), Some(5))
            .load_const(14, 0)
            .cmp_lt(14, 6, 14)
            .jnz(14, "next_action")
            // Side effect inside skipped enqueue block!
            .syscall(VmSyscall::EmitAction, 14, Some(6), None)
            .mul(14, 3, 13)
            .add(14, 14, 8)
            .store_mem(14, 6)
            .add(3, 3, 9)
            .label("next_action")
            .add(5, 5, 9)
            .jmp("inner_loop")
            .label("search_failed")
            .load_const(14, 0)
            .halt(Some(14));
        let prog = asm.build("major1a_emit_in_enqueue", vec![]);

        let budget = VmBudget {
            max_instructions: 20_000,
            max_mem_words: 1_024,
            max_call_depth: 16,
            max_description_bits: 16_384,
        };
        let before = execute_vm_program(&prog, &SelfLoopZeroEnv, &budget);
        assert_eq!(before.halt_reason, VmHaltReason::Halted);
        assert_eq!(before.emitted_actions, vec![0]);

        let pass4 = apply_reflective_pass(
            &prog,
            ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
        );
        assert!(
            !pass4.changed,
            "MAJOR-1(a): Pass 4 must refuse splice when enqueue block has EmitAction: {}",
            pass4.summary
        );
        let after = execute_vm_program(&pass4.program, &SelfLoopZeroEnv, &budget);
        assert_eq!(after.emitted_actions, vec![0]);
    }

    struct SelfLoopThenGoalEnv;

    impl VmHostEnv for SelfLoopThenGoalEnv {
        fn start_state(&self) -> i128 {
            0
        }
        fn is_goal(&self, state: i128) -> bool {
            state == 1
        }
        fn num_actions(&self) -> i128 {
            2
        }
        fn step(&self, state: i128, action: i128) -> i128 {
            match (state, action) {
                (0, 0) => 0, // self-loop enqueued before goal
                (0, 1) => 1, // goal
                _ => -1,
            }
        }
    }

    #[test]
    fn test_pass4_major1b_halt_returning_q_tail_or_preamble_counter_refuses_splice() {
        let budget = VmBudget {
            max_instructions: 20_000,
            max_mem_words: 1_024,
            max_call_depth: 16,
            max_description_bits: 16_384,
        };

        // Case 1: Exit halts with `Halt { code_reg: Some(3) }` returning `q_tail` (`r3`).
        let mut asm_qtail = VmAssembler::new();
        asm_qtail
            .syscall(VmSyscall::StartState, 0, None, None)
            .syscall(VmSyscall::NumActions, 1, None, None)
            .load_const(7, 32)
            .load_const(8, 256)
            .load_const(9, 1)
            .load_const(13, 3)
            .load_const(15, VM_STATE_RECORD_STRIDE)
            .load_const(2, 0)
            .store_mem(8, 0)
            .load_const(3, 1)
            .label("outer_loop")
            .cmp_lt(14, 2, 3)
            .jz(14, "search_failed")
            .mul(14, 2, 13)
            .add(14, 14, 8)
            .load_mem(4, 14)
            .add(2, 2, 9)
            .mul(12, 4, 15)
            .add(12, 12, 7)
            .cmp_lt(14, 12, 8)
            .jz(14, "outer_loop")
            .load_mem(14, 12)
            .jnz(14, "outer_loop")
            .store_mem(12, 9)
            .load_const(5, 0)
            .label("inner_loop")
            .cmp_lt(14, 5, 1)
            .jz(14, "outer_loop")
            .syscall(VmSyscall::Step, 6, Some(4), Some(5))
            .load_const(14, 0)
            .cmp_lt(14, 6, 14)
            .jnz(14, "next_action")
            .mul(14, 3, 13)
            .add(14, 14, 8)
            .store_mem(14, 6)
            .add(3, 3, 9)
            .label("next_action")
            .add(5, 5, 9)
            .jmp("inner_loop")
            .label("search_failed")
            // Observable exit code depends on q_tail (r3)!
            .halt(Some(3));
        let prog_qtail = asm_qtail.build("major1b_halt_q_tail", vec![]);

        let before_qt = execute_vm_program(&prog_qtail, &SelfLoopZeroEnv, &budget);
        assert_eq!(before_qt.halt_reason, VmHaltReason::Halted);
        assert_eq!(before_qt.exit_code, 2);

        let pass4_qt = apply_reflective_pass(
            &prog_qtail,
            ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
        );
        assert!(
            !pass4_qt.changed,
            "MAJOR-1(b): Pass 4 must refuse splice when q_tail is live on exit: {}",
            pass4_qt.summary
        );
        let after_qt = execute_vm_program(&pass4_qt.program, &SelfLoopZeroEnv, &budget);
        assert_eq!(after_qt.exit_code, 2);

        // Case 2: Lazy-pop preamble counts pops in `r10` and `goal_found` returns `Halt { code_reg: Some(10) }`.
        let mut asm_pop = VmAssembler::new();
        asm_pop
            .syscall(VmSyscall::StartState, 0, None, None)
            .syscall(VmSyscall::NumActions, 1, None, None)
            .load_const(7, 32)
            .load_const(8, 256)
            .load_const(9, 1)
            .load_const(10, 0) // pop counter
            .load_const(13, 3)
            .load_const(15, VM_STATE_RECORD_STRIDE)
            .load_const(2, 0)
            .store_mem(8, 0)
            .load_const(3, 1)
            .label("outer_loop")
            .cmp_lt(14, 2, 3)
            .jz(14, "search_failed")
            .add(10, 10, 9) // counts every queue pop including lazy skips!
            .mul(14, 2, 13)
            .add(14, 14, 8)
            .load_mem(4, 14)
            .add(2, 2, 9)
            .mul(12, 4, 15)
            .add(12, 12, 7)
            .cmp_lt(14, 12, 8)
            .jz(14, "outer_loop")
            .load_mem(14, 12)
            .jnz(14, "outer_loop")
            .store_mem(12, 9)
            .syscall(VmSyscall::IsGoal, 14, Some(4), None)
            .jnz(14, "goal_found")
            .load_const(5, 0)
            .label("inner_loop")
            .cmp_lt(14, 5, 1)
            .jz(14, "outer_loop")
            .syscall(VmSyscall::Step, 6, Some(4), Some(5))
            .load_const(14, 0)
            .cmp_lt(14, 6, 14)
            .jnz(14, "next_action")
            .mul(14, 3, 13)
            .add(14, 14, 8)
            .store_mem(14, 6)
            .add(3, 3, 9)
            .label("next_action")
            .add(5, 5, 9)
            .jmp("inner_loop")
            .label("goal_found")
            .halt(Some(10)) // returns total queue pop count (3)
            .label("search_failed")
            .load_const(14, 1)
            .halt(Some(14));
        let prog_pop = asm_pop.build("major1b_preamble_pop_counter", vec![]);

        let before_pop = execute_vm_program(&prog_pop, &SelfLoopThenGoalEnv, &budget);
        assert_eq!(before_pop.halt_reason, VmHaltReason::Halted);
        assert_eq!(before_pop.exit_code, 3);

        let pass4_pop = apply_reflective_pass(
            &prog_pop,
            ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
        );
        assert!(
            !pass4_pop.changed,
            "MAJOR-1(b): Pass 4 must refuse splice when preamble counter is live at goal exit: {}",
            pass4_pop.summary
        );
        let after_pop = execute_vm_program(&pass4_pop.program, &SelfLoopThenGoalEnv, &budget);
        assert_eq!(after_pop.exit_code, 3);
    }

    struct OneStepGoalZeroFeatEnv;

    impl VmHostEnv for OneStepGoalZeroFeatEnv {
        fn start_state(&self) -> i128 {
            0
        }
        fn is_goal(&self, state: i128) -> bool {
            state == 1
        }
        fn num_actions(&self) -> i128 {
            1
        }
        fn step(&self, state: i128, action: i128) -> i128 {
            if state == 0 && action == 0 {
                1
            } else {
                -1
            }
        }
        fn state_feature(&self, _state: i128, _feat_idx: i128) -> i128 {
            0 // runtime stride = 0!
        }
    }

    #[test]
    fn test_pass4_r4_critical1_degenerate_cmp_lt_jz_next_pc_no_div_zero() {
        // R4-CRITICAL-1: Degenerate `CmpLt r14, r7, r15; Jz r14, pc + 1` (and `Jnz r14, pc + 1`)
        // must NEVER promote `r15` (0 at runtime) to `EntryDomain::Pos` and splice `DivFloor(..., 0)`.
        let budget = VmBudget {
            max_instructions: 20_000,
            max_mem_words: 1_024,
            max_call_depth: 16,
            max_description_bits: 16_384,
        };

        for use_jnz in [false, true] {
            let mut asm = VmAssembler::new();
            asm.syscall(VmSyscall::StartState, 0, None, None)
                .syscall(VmSyscall::NumActions, 1, None, None)
                .load_const(7, 32)
                .load_const(8, 256)
                .load_const(9, 1)
                .load_const(13, 3)
                .syscall(VmSyscall::StateFeat, 15, Some(0), Some(9)) // r15 = 0 at runtime!
                .cmp_lt(14, 7, 15);
            if use_jnz {
                asm.jnz(14, "next_pc");
            } else {
                asm.jz(14, "next_pc");
            }
            asm.label("next_pc")
                .load_const(2, 0)
                .store_mem(8, 0)
                .load_const(3, 1)
                .label("outer_loop")
                .cmp_lt(14, 2, 3)
                .jz(14, "search_failed")
                .mul(14, 2, 13)
                .add(14, 14, 8)
                .load_mem(4, 14)
                .add(2, 2, 9)
                .mul(12, 4, 15) // cur * 0 = 0
                .add(12, 12, 7) // r12 = 32
                .cmp_lt(14, 12, 8)
                .jz(14, "outer_loop")
                .load_mem(14, 12)
                .jnz(14, "outer_loop")
                .store_mem(12, 9)
                .syscall(VmSyscall::IsGoal, 14, Some(4), None)
                .jnz(14, "goal_found")
                .load_const(5, 0)
                .label("inner_loop")
                .cmp_lt(14, 5, 1)
                .jz(14, "outer_loop")
                .syscall(VmSyscall::Step, 6, Some(4), Some(5)) // next = 1
                .load_const(14, 0)
                .cmp_lt(14, 6, 14)
                .jnz(14, "next_action")
                .mul(14, 3, 13)
                .add(14, 14, 8)
                .store_mem(14, 6)
                .add(3, 3, 9)
                .label("next_action")
                .add(5, 5, 9)
                .jmp("inner_loop")
                .label("goal_found")
                .load_const(14, 0)
                .halt(Some(14))
                .label("search_failed")
                .load_const(14, 1)
                .halt(Some(14));
            let prog = asm.build("r4_critical1_degenerate_branch", vec![]);

            let before = execute_vm_program(&prog, &OneStepGoalZeroFeatEnv, &budget);
            assert_eq!(before.halt_reason, VmHaltReason::Halted);
            assert_eq!(before.exit_code, 1);

            let pass4 = apply_reflective_pass(
                &prog,
                ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
            );
            assert!(
                !pass4.summary.contains("visited[next]"),
                "R4-CRITICAL-1: Degenerate target==pc+1 branch (jnz={use_jnz}) must NOT prove stride>=1: {}",
                pass4.summary
            );
            let after = execute_vm_program(&pass4.program, &OneStepGoalZeroFeatEnv, &budget);
            assert_eq!(
                after.halt_reason,
                VmHaltReason::Halted,
                "Must NOT crash with InvalidProgram on DivFloor by 0"
            );
            assert_eq!(after.exit_code, before.exit_code);
        }
    }

    #[test]
    fn test_pass4_r4_critical2_non_returning_prologue_call_sets_stride_zero_no_div_zero() {
        // R4-CRITICAL-2: Non-returning prologue `Call helper` sets `r15 = 0` and jumps directly
        // to `pre_header`, bypassing the dead `load_const(15, 4)` after `Call`.
        // `compute_loop_entry_facts` MUST analyze `helper` so `r15` is NOT proved `Pos` (`>= 1`).
        let mut asm = VmAssembler::new();
        asm.syscall(VmSyscall::StartState, 0, None, None)
            .syscall(VmSyscall::NumActions, 1, None, None)
            .load_const(7, 32)
            .load_const(8, 256)
            .load_const(9, 1)
            .load_const(13, 3)
            .load_const(15, 4)
            .call("helper")
            .load_const(15, 4) // dead fallthrough if helper never returns!
            .label("pre_header")
            .load_const(2, 0)
            .store_mem(8, 0)
            .load_const(3, 1)
            .label("outer_loop")
            .cmp_lt(14, 2, 3)
            .jz(14, "search_failed")
            .mul(14, 2, 13)
            .add(14, 14, 8)
            .load_mem(4, 14)
            .add(2, 2, 9)
            .mul(12, 4, 15)
            .add(12, 12, 7)
            .cmp_lt(14, 12, 8)
            .jz(14, "outer_loop")
            .load_mem(14, 12)
            .jnz(14, "outer_loop")
            .store_mem(12, 9)
            .syscall(VmSyscall::IsGoal, 14, Some(4), None)
            .jnz(14, "goal_found")
            .load_const(5, 0)
            .label("inner_loop")
            .cmp_lt(14, 5, 1)
            .jz(14, "outer_loop")
            .syscall(VmSyscall::Step, 6, Some(4), Some(5))
            .load_const(14, 0)
            .cmp_lt(14, 6, 14)
            .jnz(14, "next_action")
            .mul(14, 3, 13)
            .add(14, 14, 8)
            .store_mem(14, 6)
            .add(3, 3, 9)
            .label("next_action")
            .add(5, 5, 9)
            .jmp("inner_loop")
            .label("goal_found")
            .load_const(14, 0)
            .halt(Some(14))
            .label("search_failed")
            .load_const(14, 1)
            .halt(Some(14))
            .label("helper")
            .load_const(15, 0) // sets stride = 0 and jumps straight to pre_header!
            .jmp("pre_header");
        let prog = asm.build("r4_critical2_non_returning_call", vec![]);

        let budget = VmBudget {
            max_instructions: 20_000,
            max_mem_words: 1_024,
            max_call_depth: 16,
            max_description_bits: 16_384,
        };
        let before = execute_vm_program(&prog, &OneStepGoalZeroFeatEnv, &budget);
        assert_eq!(before.halt_reason, VmHaltReason::Halted);
        assert_eq!(before.exit_code, 1);

        let pass4 = apply_reflective_pass(
            &prog,
            ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
        );
        assert!(
            !pass4.summary.contains("visited[next]"),
            "R4-CRITICAL-2: Non-returning prologue call setting r15=0 must NOT prove stride>=1: {}",
            pass4.summary
        );
        let after = execute_vm_program(&pass4.program, &OneStepGoalZeroFeatEnv, &budget);
        assert_eq!(
            after.halt_reason,
            VmHaltReason::Halted,
            "Must NOT crash with InvalidProgram on DivFloor by 0"
        );
        assert_eq!(after.exit_code, before.exit_code);
    }

    struct SelfLoopOneEnv;

    impl VmHostEnv for SelfLoopOneEnv {
        fn start_state(&self) -> i128 {
            1
        }
        fn is_goal(&self, _state: i128) -> bool {
            false
        }
        fn num_actions(&self) -> i128 {
            1
        }
        fn step(&self, state: i128, action: i128) -> i128 {
            if state == 1 && action == 0 {
                1
            } else {
                -1
            }
        }
    }

    #[test]
    fn test_pass4_r4_critical3_exit_load_mem_from_queue_memory_refuses_splice() {
        // R4-CRITICAL-3: `search_failed` loads `mem[QUEUE_BASE + 3]` (`LoadConst 259; LoadMem`),
        // observing whether self-loop `1 -> 1` wrote `1` into queue slot 1 (`mem[259] == 1`).
        // Pass 4 MUST refuse splice (`changed == false`) and preserve `exit_code == 1`.
        let budget = VmBudget {
            max_instructions: 20_000,
            max_mem_words: 1_024,
            max_call_depth: 16,
            max_description_bits: 16_384,
        };

        for via_call in [false, true] {
            let mut asm = VmAssembler::new();
            asm.syscall(VmSyscall::StartState, 0, None, None)
                .syscall(VmSyscall::NumActions, 1, None, None)
                .load_const(7, 32)
                .load_const(8, 256)
                .load_const(9, 1)
                .load_const(13, 3)
                .load_const(15, VM_STATE_RECORD_STRIDE)
                .load_const(2, 0)
                .store_mem(8, 0)
                .load_const(3, 1)
                .label("outer_loop")
                .cmp_lt(14, 2, 3)
                .jz(14, "search_failed")
                .mul(14, 2, 13)
                .add(14, 14, 8)
                .load_mem(4, 14)
                .add(2, 2, 9)
                .mul(12, 4, 15)
                .add(12, 12, 7)
                .cmp_lt(14, 12, 8)
                .jz(14, "outer_loop")
                .load_mem(14, 12)
                .jnz(14, "outer_loop")
                .store_mem(12, 9)
                .load_const(5, 0)
                .label("inner_loop")
                .cmp_lt(14, 5, 1)
                .jz(14, "outer_loop")
                .syscall(VmSyscall::Step, 6, Some(4), Some(5))
                .load_const(14, 0)
                .cmp_lt(14, 6, 14)
                .jnz(14, "next_action")
                .mul(14, 3, 13)
                .add(14, 14, 8)
                .store_mem(14, 6)
                .add(3, 3, 9)
                .label("next_action")
                .add(5, 5, 9)
                .jmp("inner_loop")
                .label("search_failed");
            if via_call {
                asm.call("peek_queue").halt(Some(14));
                asm.label("peek_queue")
                    .load_const(14, 259)
                    .load_mem(14, 14)
                    .ret();
            } else {
                asm.load_const(14, 259).load_mem(14, 14).halt(Some(14));
            }
            let prog = asm.build("r4_critical3_exit_queue_load", vec![]);

            let before = execute_vm_program(&prog, &SelfLoopOneEnv, &budget);
            assert_eq!(before.halt_reason, VmHaltReason::Halted);
            assert_eq!(before.exit_code, 1);

            let pass4 = apply_reflective_pass(
                &prog,
                ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
            );
            assert!(
                !pass4.changed,
                "R4-CRITICAL-3 (via_call={via_call}): Pass 4 must refuse splice when exit loads queue memory: {}",
                pass4.summary
            );
            let after = execute_vm_program(&pass4.program, &SelfLoopOneEnv, &budget);
            assert_eq!(after.halt_reason, VmHaltReason::Halted);
            assert_eq!(after.exit_code, 1);
        }
    }

    #[test]
    fn test_pass4_r4_critical4_fifo_queue_contract_violations_refuse_splice() {
        let budget = VmBudget {
            max_instructions: 20_000,
            max_mem_words: 1_024,
            max_call_depth: 16,
            max_description_bits: 16_384,
        };

        // (a) Enqueue slot-overwrite: `Add r14, r8, r13; StoreMem [r14], r6` writes fixed slot 1
        //     instead of `q_base + tail * 3`, so skipping self-loop changes which entry slot 1 holds.
        {
            let mut asm = VmAssembler::new();
            asm.syscall(VmSyscall::StartState, 0, None, None)
                .syscall(VmSyscall::NumActions, 1, None, None)
                .load_const(7, 32)
                .load_const(8, 256)
                .load_const(9, 1)
                .load_const(13, 3)
                .load_const(15, VM_STATE_RECORD_STRIDE)
                .load_const(2, 0)
                .store_mem(8, 0)
                .load_const(3, 1)
                .label("outer_loop")
                .cmp_lt(14, 2, 3)
                .jz(14, "search_failed")
                .mul(14, 2, 13)
                .add(14, 14, 8)
                .load_mem(4, 14)
                .add(2, 2, 9)
                .mul(12, 4, 15)
                .add(12, 12, 7)
                .cmp_lt(14, 12, 8)
                .jz(14, "outer_loop")
                .load_mem(14, 12)
                .jnz(14, "outer_loop")
                .store_mem(12, 9)
                .syscall(VmSyscall::IsGoal, 14, Some(4), None)
                .jnz(14, "goal_found")
                .load_const(5, 0)
                .label("inner_loop")
                .cmp_lt(14, 5, 1)
                .jz(14, "outer_loop")
                .syscall(VmSyscall::Step, 6, Some(4), Some(5))
                .load_const(14, 0)
                .cmp_lt(14, 6, 14)
                .jnz(14, "next_action")
                // Fixed slot overwrite `r8 + r13` (not `r8 + r3 * 3`)!
                .add(14, 8, 13)
                .store_mem(14, 6)
                .add(3, 3, 9)
                .label("next_action")
                .add(5, 5, 9)
                .jmp("inner_loop")
                .label("goal_found")
                .load_const(14, 0)
                .halt(Some(14))
                .label("search_failed")
                .load_const(14, 1)
                .halt(Some(14));
            let prog = asm.build("r4_critical4a_slot_overwrite", vec![]);
            let before = execute_vm_program(&prog, &SelfLoopThenGoalEnv, &budget);
            let pass4 = apply_reflective_pass(
                &prog,
                ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
            );
            assert!(
                !pass4.changed,
                "R4-CRITICAL-4(a): Enqueue fixed-slot overwrite must refuse splice: {}",
                pass4.summary
            );
            let after = execute_vm_program(&pass4.program, &SelfLoopThenGoalEnv, &budget);
            assert_eq!(after.exit_code, before.exit_code);
        }

        // (b) Non-unit `tail_reg` increment (`r3 += 2`).
        {
            let mut asm = VmAssembler::new();
            asm.syscall(VmSyscall::StartState, 0, None, None)
                .syscall(VmSyscall::NumActions, 1, None, None)
                .load_const(7, 32)
                .load_const(8, 256)
                .load_const(9, 1)
                .load_const(13, 3)
                .load_const(15, VM_STATE_RECORD_STRIDE)
                .load_const(2, 0)
                .store_mem(8, 0)
                .load_const(3, 1)
                .label("outer_loop")
                .cmp_lt(14, 2, 3)
                .jz(14, "search_failed")
                .mul(14, 2, 13)
                .add(14, 14, 8)
                .load_mem(4, 14)
                .add(2, 2, 9)
                .mul(12, 4, 15)
                .add(12, 12, 7)
                .cmp_lt(14, 12, 8)
                .jz(14, "outer_loop")
                .load_mem(14, 12)
                .jnz(14, "outer_loop")
                .store_mem(12, 9)
                .syscall(VmSyscall::IsGoal, 14, Some(4), None)
                .jnz(14, "goal_found")
                .load_const(5, 0)
                .label("inner_loop")
                .cmp_lt(14, 5, 1)
                .jz(14, "outer_loop")
                .syscall(VmSyscall::Step, 6, Some(4), Some(5))
                .load_const(14, 0)
                .cmp_lt(14, 6, 14)
                .jnz(14, "next_action")
                .mul(14, 3, 13)
                .add(14, 14, 8)
                .store_mem(14, 6)
                .load_const(14, 2)
                .add(3, 3, 14) // non-unit tail increment r3 += 2!
                .label("next_action")
                .add(5, 5, 9)
                .jmp("inner_loop")
                .label("goal_found")
                .load_const(14, 0)
                .halt(Some(14))
                .label("search_failed")
                .load_const(14, 1)
                .halt(Some(14));
            let prog = asm.build("r4_critical4b_tail_plus_two", vec![]);
            let before = execute_vm_program(&prog, &SelfLoopThenGoalEnv, &budget);
            let pass4 = apply_reflective_pass(
                &prog,
                ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
            );
            assert!(
                !pass4.changed,
                "R4-CRITICAL-4(b): Non-unit tail_reg += 2 must refuse splice: {}",
                pass4.summary
            );
            let after = execute_vm_program(&pass4.program, &SelfLoopThenGoalEnv, &budget);
            assert_eq!(after.exit_code, before.exit_code);
        }

        // (c1) `Mov r10, r2` preamble taint leak returning `Halt(Some(10))` at `goal_found`.
        {
            let mut asm = VmAssembler::new();
            asm.syscall(VmSyscall::StartState, 0, None, None)
                .syscall(VmSyscall::NumActions, 1, None, None)
                .load_const(7, 32)
                .load_const(8, 256)
                .load_const(9, 1)
                .load_const(13, 3)
                .load_const(15, VM_STATE_RECORD_STRIDE)
                .load_const(2, 0)
                .store_mem(8, 0)
                .load_const(3, 1)
                .label("outer_loop")
                .cmp_lt(14, 2, 3)
                .jz(14, "search_failed")
                .mov(10, 2) // leaks q_head (r2) into r10!
                .mul(14, 2, 13)
                .add(14, 14, 8)
                .load_mem(4, 14)
                .add(2, 2, 9)
                .mul(12, 4, 15)
                .add(12, 12, 7)
                .cmp_lt(14, 12, 8)
                .jz(14, "outer_loop")
                .load_mem(14, 12)
                .jnz(14, "outer_loop")
                .store_mem(12, 9)
                .syscall(VmSyscall::IsGoal, 14, Some(4), None)
                .jnz(14, "goal_found")
                .load_const(5, 0)
                .label("inner_loop")
                .cmp_lt(14, 5, 1)
                .jz(14, "outer_loop")
                .syscall(VmSyscall::Step, 6, Some(4), Some(5))
                .load_const(14, 0)
                .cmp_lt(14, 6, 14)
                .jnz(14, "next_action")
                .mul(14, 3, 13)
                .add(14, 14, 8)
                .store_mem(14, 6)
                .add(3, 3, 9)
                .label("next_action")
                .add(5, 5, 9)
                .jmp("inner_loop")
                .label("goal_found")
                .halt(Some(10)) // returns leaked q_head (= 2 with self-loop, 1 if pruned!)
                .label("search_failed")
                .load_const(14, 99)
                .halt(Some(14));
            let prog = asm.build("r4_critical4c1_mov_r10_r2_taint_leak", vec![]);
            let before = execute_vm_program(&prog, &SelfLoopThenGoalEnv, &budget);
            assert_eq!(before.halt_reason, VmHaltReason::Halted);
            assert_eq!(before.exit_code, 2);

            let pass4 = apply_reflective_pass(
                &prog,
                ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
            );
            assert!(
                !pass4.changed,
                "R4-CRITICAL-4(c1): Mov r10, r2 taint leak must refuse splice: {}",
                pass4.summary
            );
            let after = execute_vm_program(&pass4.program, &SelfLoopThenGoalEnv, &budget);
            assert_eq!(after.exit_code, 2);
        }

        // (c2) Storing `r3` (`tail_reg`) into queue payload offset 1 and returning it at `goal_found`.
        {
            let mut asm = VmAssembler::new();
            asm.syscall(VmSyscall::StartState, 0, None, None)
                .syscall(VmSyscall::NumActions, 1, None, None)
                .load_const(7, 32)
                .load_const(8, 256)
                .load_const(9, 1)
                .load_const(13, 3)
                .load_const(15, VM_STATE_RECORD_STRIDE)
                .load_const(2, 0)
                .store_mem(8, 0)
                .load_const(3, 1)
                .label("outer_loop")
                .cmp_lt(14, 2, 3)
                .jz(14, "search_failed")
                .mul(14, 2, 13)
                .add(14, 14, 8)
                .load_mem(4, 14)
                .add(14, 14, 9)
                .load_mem(10, 14) // pops stored r3 tag into r10!
                .add(2, 2, 9)
                .mul(12, 4, 15)
                .add(12, 12, 7)
                .cmp_lt(14, 12, 8)
                .jz(14, "outer_loop")
                .load_mem(14, 12)
                .jnz(14, "outer_loop")
                .store_mem(12, 9)
                .syscall(VmSyscall::IsGoal, 14, Some(4), None)
                .jnz(14, "goal_found")
                .load_const(5, 0)
                .label("inner_loop")
                .cmp_lt(14, 5, 1)
                .jz(14, "outer_loop")
                .syscall(VmSyscall::Step, 6, Some(4), Some(5))
                .load_const(14, 0)
                .cmp_lt(14, 6, 14)
                .jnz(14, "next_action")
                .mul(14, 3, 13)
                .add(14, 14, 8)
                .store_mem(14, 6)
                .add(14, 14, 9)
                .store_mem(14, 3) // stores tainted tail_reg (r3) into queue payload!
                .add(3, 3, 9)
                .label("next_action")
                .add(5, 5, 9)
                .jmp("inner_loop")
                .label("goal_found")
                .halt(Some(10)) // returns tag (= 2 with self-loop, 1 if pruned!)
                .label("search_failed")
                .load_const(14, 99)
                .halt(Some(14));
            let prog = asm.build("r4_critical4c2_store_tail_payload", vec![]);
            let before = execute_vm_program(&prog, &SelfLoopThenGoalEnv, &budget);
            assert_eq!(before.halt_reason, VmHaltReason::Halted);
            assert_eq!(before.exit_code, 2);

            let pass4 = apply_reflective_pass(
                &prog,
                ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
            );
            assert!(
                !pass4.changed,
                "R4-CRITICAL-4(c2): Storing tail_reg in queue payload must refuse splice: {}",
                pass4.summary
            );
            let after = execute_vm_program(&pass4.program, &SelfLoopThenGoalEnv, &budget);
            assert_eq!(after.exit_code, 2);
        }
    }

    #[test]
    fn test_pass4_r4_critical5_non_whitelisted_preamble_branches_refuse_splice() {
        let budget = VmBudget {
            max_instructions: 20_000,
            max_mem_words: 1_024,
            max_call_depth: 16,
            max_description_bits: 16_384,
        };

        // (a) Post-load `CmpEq cur, popped_parent; Jnz search_failed` on self-loop `0 -> 0`.
        //     Iter 1 has cur=0, popped_parent=-1 (passes); iter 2 pops self-loop (0, 0) and exits!
        {
            let mut asm = VmAssembler::new();
            asm.syscall(VmSyscall::StartState, 0, None, None)
                .syscall(VmSyscall::NumActions, 1, None, None)
                .load_const(7, 32)
                .load_const(8, 256)
                .load_const(9, 1)
                .load_const(13, 3)
                .load_const(15, VM_STATE_RECORD_STRIDE)
                .load_const(2, 0)
                .store_mem(8, 0)
                .add(14, 8, 9)
                .load_const(10, -1)
                .store_mem(14, 10)
                .load_const(3, 1)
                .label("outer_loop")
                .cmp_lt(14, 2, 3)
                .jz(14, "queue_empty")
                .mul(14, 2, 13)
                .add(14, 14, 8)
                .load_mem(4, 14) // cur
                .add(14, 14, 9)
                .load_mem(10, 14) // popped_parent
                .add(2, 2, 9)
                // Non-whitelisted post-load branch observing self-loop parent == cur!
                .cmp_eq(14, 4, 10)
                .jnz(14, "self_loop_detected")
                .mul(12, 4, 15)
                .add(12, 12, 7)
                .cmp_lt(14, 12, 8)
                .jz(14, "outer_loop")
                .load_mem(14, 12)
                .jnz(14, "outer_loop")
                .store_mem(12, 9)
                .load_const(5, 0)
                .label("inner_loop")
                .cmp_lt(14, 5, 1)
                .jz(14, "outer_loop")
                .syscall(VmSyscall::Step, 6, Some(4), Some(5))
                .load_const(14, 0)
                .cmp_lt(14, 6, 14)
                .jnz(14, "next_action")
                .mul(14, 3, 13)
                .add(14, 14, 8)
                .store_mem(14, 6)
                .add(14, 14, 9)
                .store_mem(14, 4)
                .add(3, 3, 9)
                .label("next_action")
                .add(5, 5, 9)
                .jmp("inner_loop")
                .label("self_loop_detected")
                .load_const(14, 7)
                .halt(Some(14))
                .label("queue_empty")
                .load_const(14, 1)
                .halt(Some(14));
            let prog = asm.build("r4_critical5a_post_load_cmp_eq_exit", vec![]);
            let before = execute_vm_program(&prog, &SelfLoopZeroEnv, &budget);
            assert_eq!(before.halt_reason, VmHaltReason::Halted);
            assert_eq!(before.exit_code, 7);

            let pass4 = apply_reflective_pass(
                &prog,
                ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
            );
            assert!(
                !pass4.changed,
                "R4-CRITICAL-5(a): Post-load CmpEq cur==popped_parent branch must refuse BOTH splices: {}",
                pass4.summary
            );
            let after = execute_vm_program(&pass4.program, &SelfLoopZeroEnv, &budget);
            assert_eq!(after.exit_code, 7);
        }

        // (b) Pre-load `q_head == 2` branch to `search_failed` OR back-edge skip to `outer_loop`.
        for branch_to_header in [false, true] {
            let mut asm = VmAssembler::new();
            asm.syscall(VmSyscall::StartState, 0, None, None)
                .syscall(VmSyscall::NumActions, 1, None, None)
                .load_const(7, 32)
                .load_const(8, 256)
                .load_const(9, 1)
                .load_const(13, 3)
                .load_const(15, VM_STATE_RECORD_STRIDE)
                .load_const(2, 0)
                .store_mem(8, 0)
                .load_const(3, 1)
                .label("outer_loop")
                .cmp_lt(14, 2, 3)
                .jz(14, "search_failed");
            if branch_to_header {
                // If q_head == 2, skip popping goal (advance q_head and jump back to outer_loop)!
                asm.load_const(14, 2)
                    .cmp_eq(14, 2, 14)
                    .jz(14, "continue_pop")
                    .add(2, 2, 9)
                    .jmp("outer_loop")
                    .label("continue_pop");
            } else {
                // If q_head == 2, abort to search_failed before popping goal!
                asm.load_const(14, 2)
                    .cmp_eq(14, 2, 14)
                    .jnz(14, "search_failed");
            }
            asm.mul(14, 2, 13)
                .add(14, 14, 8)
                .load_mem(4, 14)
                .add(2, 2, 9)
                .mul(12, 4, 15)
                .add(12, 12, 7)
                .cmp_lt(14, 12, 8)
                .jz(14, "outer_loop")
                .load_mem(14, 12)
                .jnz(14, "outer_loop")
                .store_mem(12, 9)
                .syscall(VmSyscall::IsGoal, 14, Some(4), None)
                .jnz(14, "goal_found")
                .load_const(5, 0)
                .label("inner_loop")
                .cmp_lt(14, 5, 1)
                .jz(14, "outer_loop")
                .syscall(VmSyscall::Step, 6, Some(4), Some(5))
                .load_const(14, 0)
                .cmp_lt(14, 6, 14)
                .jnz(14, "next_action")
                .mul(14, 3, 13)
                .add(14, 14, 8)
                .store_mem(14, 6)
                .add(3, 3, 9)
                .label("next_action")
                .add(5, 5, 9)
                .jmp("inner_loop")
                .label("goal_found")
                .load_const(14, 0)
                .halt(Some(14))
                .label("search_failed")
                .load_const(14, 1)
                .halt(Some(14));
            let prog = asm.build("r4_critical5b_qhead_branch", vec![]);
            let before = execute_vm_program(&prog, &SelfLoopThenGoalEnv, &budget);
            assert_eq!(before.halt_reason, VmHaltReason::Halted);
            assert_eq!(before.exit_code, 1);

            let pass4 = apply_reflective_pass(
                &prog,
                ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
            );
            assert!(
                !pass4.changed,
                "R4-CRITICAL-5(b): q_head==2 branch (to_header={branch_to_header}) must refuse BOTH splices: {}",
                pass4.summary
            );
            let after = execute_vm_program(&pass4.program, &SelfLoopThenGoalEnv, &budget);
            assert_eq!(after.exit_code, 1);
        }
    }

    struct UnsolvableHugeNextEnv;

    impl VmHostEnv for UnsolvableHugeNextEnv {
        fn start_state(&self) -> i128 {
            0
        }
        fn is_goal(&self, _state: i128) -> bool {
            false
        }
        fn num_actions(&self) -> i128 {
            1
        }
        fn step(&self, state: i128, action: i128) -> i128 {
            if state == 0 && action == 0 {
                i128::MAX / 2
            } else {
                -1
            }
        }
        fn state_feature(&self, _state: i128, feat_idx: i128) -> i128 {
            if feat_idx == 4 {
                16
            } else {
                0
            }
        }
    }

    #[test]
    fn test_pass4_r4_minor1_unsolvable_huge_next_preserves_arithmetic_overflow_trap() {
        // R4-MINOR-1: When `next_reg > max_idx` jumps to `splice_pc` (original enqueue, bypassing
        // ONLY the `LoadMem` visited probe), an unsolvable graph with `step(0, 0) = i128::MAX / 2`
        // preserves the EXACT `ArithmeticOverflow` trap when `i128::MAX / 2` is popped in
        // `outer_loop`, while the sibling-goal graph (`test_pass4_critical3b`) still halts `0`!
        let budget = VmBudget {
            max_instructions: 30_000,
            max_mem_words: 16_384,
            max_call_depth: 32,
            max_description_bits: 16_384,
        };
        let baseline = build_baseline_self_hosted_solver_program("r4_minor1_unsolvable_huge");
        let base_res = execute_vm_program(&baseline, &UnsolvableHugeNextEnv, &budget);
        assert_eq!(base_res.halt_reason, VmHaltReason::ArithmeticOverflow);

        let seq = apply_reflective_pass_sequence(
            &baseline,
            &[
                ReflectivePassKind::EliminateDeadNopsAndDeadMoves,
                ReflectivePassKind::FoldConstantsAndIdentities,
                ReflectivePassKind::HoistLoopInvariants,
                ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
            ],
        );
        assert!(
            seq[3].summary.contains("self-loop (next==cur)")
                && seq[3].summary.contains("visited[next]"),
            "Baseline solver must still splice both guards: {}",
            seq[3].summary
        );
        let after_res = execute_vm_program(&seq[3].program, &UnsolvableHugeNextEnv, &budget);
        assert_eq!(
            after_res.halt_reason,
            VmHaltReason::ArithmeticOverflow,
            "R4-MINOR-1: Out-of-bounds pre-index bypass to splice_pc must preserve exact ArithmeticOverflow on unsolvable graphs"
        );
    }

    #[test]
    fn test_pass4_r5_7b_head_gt_tail_on_entry_refuses_splice() {
        // R5-7B: Require statically known constant `0 <= head_0 <= tail_0` on loop entry.
        // Initializing `head_0 = 5, tail_0 = 1` (`head_0 > tail_0`) must refuse splice.
        let mut asm = VmAssembler::new();
        asm.syscall(VmSyscall::StartState, 0, None, None)
            .syscall(VmSyscall::NumActions, 1, None, None)
            .load_const(7, 32)
            .load_const(8, 256)
            .load_const(9, 1)
            .load_const(13, 3)
            .load_const(15, VM_STATE_RECORD_STRIDE)
            .load_const(2, 5) // head_0 = 5 > tail_0 = 1!
            .store_mem(8, 0)
            .load_const(3, 1)
            .label("outer_loop")
            .cmp_lt(14, 2, 3)
            .jz(14, "search_failed")
            .mul(14, 2, 13)
            .add(14, 14, 8)
            .load_mem(4, 14)
            .add(2, 2, 9)
            .mul(12, 4, 15)
            .add(12, 12, 7)
            .cmp_lt(14, 12, 8)
            .jz(14, "outer_loop")
            .load_mem(14, 12)
            .jnz(14, "outer_loop")
            .store_mem(12, 9)
            .syscall(VmSyscall::IsGoal, 14, Some(4), None)
            .jnz(14, "goal_found")
            .load_const(5, 0)
            .label("inner_loop")
            .cmp_lt(14, 5, 1)
            .jz(14, "outer_loop")
            .syscall(VmSyscall::Step, 6, Some(4), Some(5))
            .load_const(14, 0)
            .cmp_lt(14, 6, 14)
            .jnz(14, "next_action")
            .mul(14, 3, 13)
            .add(14, 14, 8)
            .store_mem(14, 6)
            .add(3, 3, 9)
            .label("next_action")
            .add(5, 5, 9)
            .jmp("inner_loop")
            .label("goal_found")
            .load_const(14, 0)
            .halt(Some(14))
            .label("search_failed")
            .load_const(14, 1)
            .halt(Some(14));
        let prog = asm.build("r5_7b_head_gt_tail", vec![]);
        let budget = VmBudget {
            max_instructions: 20_000,
            max_mem_words: 1_024,
            max_call_depth: 16,
            max_description_bits: 16_384,
        };
        let before = execute_vm_program(&prog, &SelfLoopThenGoalEnv, &budget);
        assert_eq!(before.halt_reason, VmHaltReason::Halted);
        assert_eq!(before.exit_code, 1);

        let pass4 = apply_reflective_pass(
            &prog,
            ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
        );
        assert!(
            !pass4.changed,
            "R5-7B: head_0 > tail_0 on loop entry must refuse splice: {}",
            pass4.summary
        );
        let after = execute_vm_program(&pass4.program, &SelfLoopThenGoalEnv, &budget);
        assert_eq!(after.exit_code, before.exit_code);
    }

    #[test]
    fn test_pass4_r5_7d_outside_enqueue_queue_store_refuses_splice() {
        let budget = VmBudget {
            max_instructions: 20_000,
            max_mem_words: 1_024,
            max_call_depth: 16,
            max_description_bits: 16_384,
        };

        // (a) R5-7D: Extra `AtLeastBound` `StoreMem` at `r8 + 100` in `outer_loop.body` outside
        //     `[splice_pc .. cont_target)` must refuse splice.
        {
            let mut asm = VmAssembler::new();
            asm.syscall(VmSyscall::StartState, 0, None, None)
                .syscall(VmSyscall::NumActions, 1, None, None)
                .load_const(7, 32)
                .load_const(8, 256)
                .load_const(9, 1)
                .load_const(13, 3)
                .load_const(15, VM_STATE_RECORD_STRIDE)
                .load_const(2, 0)
                .store_mem(8, 0)
                .load_const(3, 1)
                .label("outer_loop")
                .cmp_lt(14, 2, 3)
                .jz(14, "search_failed")
                .mul(14, 2, 13)
                .add(14, 14, 8)
                .load_mem(4, 14)
                .add(2, 2, 9)
                .mul(12, 4, 15)
                .add(12, 12, 7)
                .cmp_lt(14, 12, 8)
                .jz(14, "outer_loop")
                .load_mem(14, 12)
                .jnz(14, "outer_loop")
                .store_mem(12, 9)
                .syscall(VmSyscall::IsGoal, 14, Some(4), None)
                .jnz(14, "goal_found")
                .load_const(5, 0)
                .label("inner_loop")
                .cmp_lt(14, 5, 1)
                .jz(14, "after_inner")
                .syscall(VmSyscall::Step, 6, Some(4), Some(5))
                .load_const(14, 0)
                .cmp_lt(14, 6, 14)
                .jnz(14, "next_action")
                .mul(14, 3, 13)
                .add(14, 14, 8)
                .store_mem(14, 6)
                .add(3, 3, 9)
                .label("next_action")
                .add(5, 5, 9)
                .jmp("inner_loop")
                .label("after_inner")
                // Outside-enqueue `AtLeastBound` store targeting queue region `r8 + 100`!
                .load_const(14, 100)
                .add(14, 8, 14)
                .store_mem(14, 9)
                .jmp("outer_loop")
                .label("goal_found")
                .load_const(14, 0)
                .halt(Some(14))
                .label("search_failed")
                .load_const(14, 1)
                .halt(Some(14));
            let prog = asm.build("r5_7d_outside_enqueue_queue_store", vec![]);
            let before = execute_vm_program(&prog, &SelfLoopThenGoalEnv, &budget);
            let pass4 = apply_reflective_pass(
                &prog,
                ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
            );
            assert!(
                !pass4.changed,
                "R5-7D: Outside-enqueue AtLeastBound StoreMem must refuse splice: {}",
                pass4.summary
            );
            let after = execute_vm_program(&pass4.program, &SelfLoopThenGoalEnv, &budget);
            assert_eq!(after.exit_code, before.exit_code);
        }

        // (b) R5-7H: Unaligned `bound_reg = 257` (`(257 - 32) % 4 = 1 != 0`) must refuse splice
        //     unconditionally even when there is no exit `LoadMem`.
        {
            let mut asm = VmAssembler::new();
            asm.syscall(VmSyscall::StartState, 0, None, None)
                .syscall(VmSyscall::NumActions, 1, None, None)
                .load_const(7, 32)
                .load_const(8, 257) // NOT aligned to stride = 4!
                .load_const(9, 1)
                .load_const(13, 3)
                .load_const(15, VM_STATE_RECORD_STRIDE)
                .load_const(2, 0)
                .store_mem(8, 0)
                .load_const(3, 1)
                .label("outer_loop")
                .cmp_lt(14, 2, 3)
                .jz(14, "search_failed")
                .mul(14, 2, 13)
                .add(14, 14, 8)
                .load_mem(4, 14)
                .add(2, 2, 9)
                .mul(12, 4, 15)
                .add(12, 12, 7)
                .cmp_lt(14, 12, 8)
                .jz(14, "outer_loop")
                .load_mem(14, 12)
                .jnz(14, "outer_loop")
                .store_mem(12, 9)
                .syscall(VmSyscall::IsGoal, 14, Some(4), None)
                .jnz(14, "goal_found")
                .load_const(5, 0)
                .label("inner_loop")
                .cmp_lt(14, 5, 1)
                .jz(14, "outer_loop")
                .syscall(VmSyscall::Step, 6, Some(4), Some(5))
                .load_const(14, 0)
                .cmp_lt(14, 6, 14)
                .jnz(14, "next_action")
                .mul(14, 3, 13)
                .add(14, 14, 8)
                .store_mem(14, 6)
                .add(3, 3, 9)
                .label("next_action")
                .add(5, 5, 9)
                .jmp("inner_loop")
                .label("goal_found")
                .load_const(14, 0)
                .halt(Some(14))
                .label("search_failed")
                .load_const(14, 1)
                .halt(Some(14));
            let prog = asm.build("r5_7h_unaligned_bound_reg", vec![]);
            let before = execute_vm_program(&prog, &SelfLoopThenGoalEnv, &budget);
            let pass4 = apply_reflective_pass(
                &prog,
                ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
            );
            assert!(
                !pass4.changed,
                "R5-7H: Unaligned bound_reg must refuse splice unconditionally: {}",
                pass4.summary
            );
            let after = execute_vm_program(&pass4.program, &SelfLoopThenGoalEnv, &budget);
            assert_eq!(after.exit_code, before.exit_code);
        }
    }

    #[test]
    fn test_pass4_r5_7j_dead_overflowing_add_in_enqueue_and_preamble_refuses_splice() {
        // R5-7J: A dead overflowing `Add r10, i128::MAX, 1` inside `[splice_pc .. cont_target)` OR
        // inside `preamble_pcs` traps `ArithmeticOverflow` at runtime; skipping it would drop the
        // trap and break bisimulation. Pass 4 MUST refuse splice in BOTH locations!
        let budget = VmBudget {
            max_instructions: 20_000,
            max_mem_words: 1_024,
            max_call_depth: 16,
            max_description_bits: 16_384,
        };

        for in_preamble in [false, true] {
            let mut asm = VmAssembler::new();
            asm.syscall(VmSyscall::StartState, 0, None, None)
                .syscall(VmSyscall::NumActions, 1, None, None)
                .load_const(7, 32)
                .load_const(8, 256)
                .load_const(9, 1)
                .load_const(13, 3)
                .load_const(15, VM_STATE_RECORD_STRIDE)
                .load_const(2, 0)
                .store_mem(8, 0)
                .load_const(3, 1)
                .label("outer_loop")
                .cmp_lt(14, 2, 3)
                .jz(14, "search_failed")
                .mul(14, 2, 13)
                .add(14, 14, 8)
                .load_mem(4, 14)
                .add(2, 2, 9);
            if in_preamble {
                // Dead overflowing `Add` inside `preamble_pcs`!
                asm.load_const(10, i128::MAX).add(10, 10, 9);
            }
            asm.mul(12, 4, 15)
                .add(12, 12, 7)
                .cmp_lt(14, 12, 8)
                .jz(14, "outer_loop")
                .load_mem(14, 12)
                .jnz(14, "outer_loop")
                .store_mem(12, 9)
                .load_const(5, 0)
                .label("inner_loop")
                .cmp_lt(14, 5, 1)
                .jz(14, "outer_loop")
                .syscall(VmSyscall::Step, 6, Some(4), Some(5))
                .load_const(14, 0)
                .cmp_lt(14, 6, 14)
                .jnz(14, "next_action");
            if !in_preamble {
                // Dead overflowing `Add` inside `[splice_pc .. cont_target)`!
                asm.load_const(10, i128::MAX).add(10, 10, 9);
            }
            asm.mul(14, 3, 13)
                .add(14, 14, 8)
                .store_mem(14, 6)
                .add(3, 3, 9)
                .label("next_action")
                .add(5, 5, 9)
                .jmp("inner_loop")
                .label("search_failed")
                .load_const(14, 1)
                .halt(Some(14));
            let prog = asm.build("r5_7j_dead_overflowing_add", vec![]);

            let before = execute_vm_program(&prog, &SelfLoopZeroEnv, &budget);
            assert_eq!(before.halt_reason, VmHaltReason::ArithmeticOverflow);

            let pass4 = apply_reflective_pass(
                &prog,
                ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
            );
            assert!(
                !pass4.changed,
                "R5-7J (in_preamble={in_preamble}): Dead overflowing Add must refuse splice: {}",
                pass4.summary
            );
            let after = execute_vm_program(&pass4.program, &SelfLoopZeroEnv, &budget);
            assert_eq!(after.halt_reason, VmHaltReason::ArithmeticOverflow);
        }
    }

    #[test]
    fn test_pass4_r5_7c_7f_omitted_start_store_or_conditional_parent_store_refuses_splice() {
        // R5-7C & R5-7F: Certifying `parent_record_offsets` for `emit_path` requires:
        // (7C) `StoreMem [q_base], start_state` MUST execute on every path to `outer_loop.header`,
        // (7F) `parent[cur]` store MUST dominate `inner_loop.header`, `outer_loop.header`, and
        //      all `mark_pc`-dominated exits from `mark_pc`.
        let budget = VmBudget {
            max_instructions: 20_000,
            max_mem_words: 1_024,
            max_call_depth: 16,
            max_description_bits: 16_384,
        };

        for omit_start_store in [true, false] {
            let mut asm = VmAssembler::new();
            asm.syscall(VmSyscall::StartState, 0, None, None)
                .syscall(VmSyscall::NumActions, 1, None, None)
                .load_const(7, 32)
                .load_const(8, 256)
                .load_const(9, 1)
                .load_const(13, 3)
                .load_const(15, VM_STATE_RECORD_STRIDE)
                .load_const(2, 0);
            if !omit_start_store {
                asm.store_mem(8, 0);
            }
            asm.add(14, 8, 9)
                .load_const(10, -1)
                .store_mem(14, 10)
                .add(14, 14, 9)
                .store_mem(14, 10)
                .load_const(3, 1)
                .label("outer_loop")
                .cmp_lt(14, 2, 3)
                .jz(14, "search_failed")
                .mul(14, 2, 13)
                .add(14, 14, 8)
                .load_mem(4, 14)
                .add(14, 14, 9)
                .load_mem(10, 14)
                .add(14, 14, 9)
                .load_mem(11, 14)
                .add(2, 2, 9)
                .mul(12, 4, 15)
                .add(12, 12, 7)
                .cmp_lt(14, 12, 8)
                .jz(14, "outer_loop")
                .load_mem(14, 12)
                .jnz(14, "outer_loop")
                .store_mem(12, 9);
            if !omit_start_store {
                // R5-7F: Conditional branch skips `parent[cur]` store after `mark_pc`!
                asm.jz(4, "skip_parent");
            }
            asm.add(14, 12, 9)
                .store_mem(14, 10)
                .add(14, 14, 9)
                .store_mem(14, 11);
            if !omit_start_store {
                asm.label("skip_parent");
            }
            asm.syscall(VmSyscall::IsGoal, 14, Some(4), None)
                .jnz(14, "goal_found")
                .load_const(5, 0)
                .label("inner_loop")
                .cmp_lt(14, 5, 1)
                .jz(14, "outer_loop")
                .syscall(VmSyscall::Step, 6, Some(4), Some(5))
                .load_const(14, 0)
                .cmp_lt(14, 6, 14)
                .jnz(14, "next_action")
                .mul(14, 3, 13)
                .add(14, 14, 8)
                .store_mem(14, 6)
                .add(14, 14, 9)
                .store_mem(14, 4)
                .add(14, 14, 9)
                .store_mem(14, 5)
                .add(3, 3, 9)
                .label("next_action")
                .add(5, 5, 9)
                .jmp("inner_loop")
                .label("goal_found")
                .call("emit_path")
                .load_const(14, 0)
                .halt(Some(14))
                .label("search_failed")
                .load_const(14, 1)
                .halt(Some(14));
            append_emit_path_subroutine(&mut asm);
            let prog = asm.build("r5_7c_7f_parent_acyclicity", vec![]);

            let before = execute_vm_program(&prog, &SelfLoopThenGoalEnv, &budget);
            assert_eq!(before.halt_reason, VmHaltReason::Halted);
            assert_eq!(before.exit_code, 0);
            assert_eq!(before.emitted_actions, vec![1]);

            let pass4 = apply_reflective_pass(
                &prog,
                ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
            );
            assert!(
                !pass4.changed,
                "R5-7C/7F (omit_start_store={omit_start_store}): Uncertified parent_record_offsets must refuse splice: {}",
                pass4.summary
            );
            let after = execute_vm_program(&pass4.program, &SelfLoopThenGoalEnv, &budget);
            assert_eq!(after.halt_reason, VmHaltReason::Halted);
            assert_eq!(after.exit_code, 0);
            assert_eq!(after.emitted_actions, vec![1]);
        }
    }

    #[test]
    fn test_pass4_r5_critical1_post_exit_ret_to_preloop_call_queue_read_refuses_splice() {
        // R5-CRITICAL-1: `0: Call setup; 1: LoadConst 14, 259; 2: LoadMem 14, 14; 3: Halt(Some(14))`
        // where `search_failed: Ret` returns into the pre-loop `Call` frame and reads queue slot 1
        // (`mem[259] == 1` written by self-loop `1 -> 1`). Pass 4 MUST reject depth-0 post-exit
        // `Ret` (`!pass4.changed`) and preserve `exit_code == 1`.
        let budget = VmBudget {
            max_instructions: 20_000,
            max_mem_words: 1_024,
            max_call_depth: 16,
            max_description_bits: 16_384,
        };
        let mut asm = VmAssembler::new();
        asm.call("setup")
            .load_const(14, 259)
            .load_mem(14, 14) // reads queue slot 1 written by self-loop 1 -> 1!
            .halt(Some(14))
            .label("setup")
            .syscall(VmSyscall::StartState, 0, None, None)
            .syscall(VmSyscall::NumActions, 1, None, None)
            .load_const(7, 32)
            .load_const(8, 256)
            .load_const(9, 1)
            .load_const(13, 3)
            .load_const(15, VM_STATE_RECORD_STRIDE)
            .load_const(2, 0)
            .store_mem(8, 0)
            .load_const(3, 1)
            .label("outer_loop")
            .cmp_lt(14, 2, 3)
            .jz(14, "search_failed")
            .mul(14, 2, 13)
            .add(14, 14, 8)
            .load_mem(4, 14)
            .add(2, 2, 9)
            .mul(12, 4, 15)
            .add(12, 12, 7)
            .cmp_lt(14, 12, 8)
            .jz(14, "outer_loop")
            .load_mem(14, 12)
            .jnz(14, "outer_loop")
            .store_mem(12, 9)
            .load_const(5, 0)
            .label("inner_loop")
            .cmp_lt(14, 5, 1)
            .jz(14, "outer_loop")
            .syscall(VmSyscall::Step, 6, Some(4), Some(5))
            .load_const(14, 0)
            .cmp_lt(14, 6, 14)
            .jnz(14, "next_action")
            .mul(14, 3, 13)
            .add(14, 14, 8)
            .store_mem(14, 6)
            .add(3, 3, 9)
            .label("next_action")
            .add(5, 5, 9)
            .jmp("inner_loop")
            .label("search_failed")
            .ret();
        let prog = asm.build("r5_critical1_post_exit_ret", vec![]);

        let before = execute_vm_program(&prog, &SelfLoopOneEnv, &budget);
        assert_eq!(before.halt_reason, VmHaltReason::Halted);
        assert_eq!(before.exit_code, 1);

        let pass4 = apply_reflective_pass(
            &prog,
            ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
        );
        assert!(
            !pass4.changed,
            "R5-CRITICAL-1: Depth-0 post-exit Ret returning to pre-loop Call must refuse splice: {}",
            pass4.summary
        );
        let after = execute_vm_program(&pass4.program, &SelfLoopOneEnv, &budget);
        assert_eq!(after.halt_reason, VmHaltReason::Halted);
        assert_eq!(after.exit_code, 1);
    }

    struct SelfLoopOneThenGoalTwoEnv;

    impl VmHostEnv for SelfLoopOneThenGoalTwoEnv {
        fn start_state(&self) -> i128 {
            1
        }
        fn is_goal(&self, state: i128) -> bool {
            state == 2
        }
        fn num_actions(&self) -> i128 {
            2
        }
        fn step(&self, state: i128, action: i128) -> i128 {
            match (state, action) {
                (1, 0) => 1, // self-loop -> queue slot 1 (mem[259]=1, mem[260]=1)
                (1, 1) => 2, // goal -> queue slot 2 (mem[262]=2, mem[263]=1)
                _ => -1,
            }
        }
    }

    #[test]
    fn test_pass4_r5_critical2_post_exit_store_clobbers_parent_or_spills_refuses_splice() {
        // R5-CRITICAL-2: Both post-exit `StoreMem` attacks forge `parent[2] = 57` so a subsequent
        // verified `StateRecordAddr` load reads `mem[32 + 57 * 4] = mem[260]` (queue slot 1's
        // self-loop parent == 1 before splice, 0 if pruned):
        // - Variant 2a: Direct `StoreMem [parent_addr], 57` targeting `StateRecordAddr { off: 1 }`.
        // - Variant 2b: Unguarded `WrittenPrefix` loop writing `mem[0..42] = 57`, spilling past
        //   `STATE_TABLE_BASE = 32` to overwrite `parent[2]` at `mem[41] = 57`!
        let budget = VmBudget {
            max_instructions: 20_000,
            max_mem_words: 1_024,
            max_call_depth: 16,
            max_description_bits: 16_384,
        };

        for variant_spill in [false, true] {
            let mut asm = VmAssembler::new();
            asm.syscall(VmSyscall::StartState, 0, None, None)
                .syscall(VmSyscall::NumActions, 1, None, None)
                .load_const(7, 32)
                .load_const(8, 256)
                .load_const(9, 1)
                .load_const(13, 3)
                .load_const(15, VM_STATE_RECORD_STRIDE)
                .load_const(2, 0)
                .store_mem(8, 0)
                .add(14, 8, 9)
                .load_const(10, -1)
                .store_mem(14, 10)
                .add(14, 14, 9)
                .store_mem(14, 10)
                .load_const(3, 1)
                .label("outer_loop")
                .cmp_lt(14, 2, 3)
                .jz(14, "search_failed")
                .mul(14, 2, 13)
                .add(14, 14, 8)
                .load_mem(4, 14)
                .add(14, 14, 9)
                .load_mem(10, 14)
                .add(14, 14, 9)
                .load_mem(11, 14)
                .add(2, 2, 9)
                .mul(12, 4, 15)
                .add(12, 12, 7)
                .cmp_lt(14, 12, 8)
                .jz(14, "outer_loop")
                .load_mem(14, 12)
                .jnz(14, "outer_loop")
                .store_mem(12, 9)
                .add(14, 12, 9)
                .store_mem(14, 10)
                .add(14, 14, 9)
                .store_mem(14, 11)
                .syscall(VmSyscall::IsGoal, 14, Some(4), None)
                .jnz(14, "goal_found")
                .load_const(5, 0)
                .label("inner_loop")
                .cmp_lt(14, 5, 1)
                .jz(14, "outer_loop")
                .syscall(VmSyscall::Step, 6, Some(4), Some(5))
                .load_const(14, 0)
                .cmp_lt(14, 6, 14)
                .jnz(14, "next_action")
                .mul(14, 3, 13)
                .add(14, 14, 8)
                .store_mem(14, 6)
                .add(14, 14, 9)
                .store_mem(14, 4)
                .add(14, 14, 9)
                .store_mem(14, 5)
                .add(3, 3, 9)
                .label("next_action")
                .add(5, 5, 9)
                .jmp("inner_loop")
                .label("goal_found");
            if variant_spill {
                // Variant 2b: Unguarded `WrittenPrefix` spill writing `57` across `0..42`
                // (clobbering `parent[2]` at `32 + 2*4 + 1 = 41`!).
                asm.load_const(12, 0)
                    .load_const(13, 57)
                    .load_const(11, 42)
                    .label("spill_loop")
                    .cmp_lt(14, 12, 11)
                    .jz(14, "read_forged")
                    .store_mem(12, 13)
                    .add(12, 12, 9)
                    .jmp("spill_loop")
                    .label("read_forged");
            } else {
                // Variant 2a: Direct `StoreMem` to `StateRecordAddr { off: 1 }` (`parent[2] = 57`).
                asm.mul(14, 4, 15)
                    .add(14, 14, 7)
                    .add(11, 14, 9)
                    .load_const(13, 57)
                    .store_mem(11, 13);
            }
            // Now reload forged `parent[2]` (= 57) as `VisitedState` and read `mem[32 + 57*4]` (`mem[260]`)!
            asm.mul(14, 4, 15)
                .add(14, 14, 7)
                .add(11, 14, 9)
                .load_mem(10, 11) // r10 = 57 (forged parent!)
                .mul(14, 10, 15)
                .add(14, 14, 7) // 32 + 57 * 4 = 260 (queue slot 1 parent!)
                .load_mem(14, 14) // == 1 with self-loop, 0 if pruned!
                .halt(Some(14))
                .label("search_failed")
                .load_const(14, 9)
                .halt(Some(14));
            let prog = asm.build("r5_critical2_post_exit_store", vec![]);

            let before = execute_vm_program(&prog, &SelfLoopOneThenGoalTwoEnv, &budget);
            assert_eq!(before.halt_reason, VmHaltReason::Halted);
            assert_eq!(before.exit_code, 1);

            let pass4 = apply_reflective_pass(
                &prog,
                ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
            );
            assert!(
                !pass4.changed,
                "R5-CRITICAL-2 (variant_spill={variant_spill}): Unbounded post-exit StoreMem must refuse splice: {}",
                pass4.summary
            );
            let after = execute_vm_program(&pass4.program, &SelfLoopOneThenGoalTwoEnv, &budget);
            assert_eq!(after.halt_reason, VmHaltReason::Halted);
            assert_eq!(after.exit_code, 1);
        }
    }

    #[test]
    fn test_pass4_r5_critical3_negative_base_or_aligned_lt_eq_base_refuses_splice() {
        // R5-CRITICAL-3: Verify zero panic, zero wraparound, and unconditional refusal on:
        // (a1) `bc = i128::MIN`, `bnd = 256`, `stride = 4` (debug subtraction overflow!)
        // (a2) `bc = -i128::MAX + 9`, `bnd = 12`, `stride = 7` (release wraparound `(12 - bc) % 7 == 0`!)
        // (b)  Negative multiplier `aligned_with`: `r7 = 1000`, `r12 = -186`, `r8 = r7 + r12 * 4 = 256 < r7`!
        // (c)  Equal base and bound: `r7 = 256`, `r8 = 256` (`bnd == bc`)!
        let budget = VmBudget {
            max_instructions: 20_000,
            max_mem_words: 1_024,
            max_call_depth: 16,
            max_description_bits: 16_384,
        };

        let cases: &[(&str, i128, i128, i128, bool)] = &[
            ("r5_c3_i128_min_base", i128::MIN, 256, 4, false),
            ("r5_c3_wraparound_neg_base", -i128::MAX + 9, 12, 7, false),
            ("r5_c3_neg_mul_aligned_lt_base", 1000, -186, 4, true),
            ("r5_c3_equal_base_and_bound", 256, 256, 4, false),
        ];

        for &(name, base_val, bound_or_mult, stride_val, via_neg_mul) in cases {
            let mut asm = VmAssembler::new();
            asm.syscall(VmSyscall::StartState, 0, None, None)
                .syscall(VmSyscall::NumActions, 1, None, None)
                .load_const(7, base_val)
                .load_const(9, 1)
                .load_const(13, 3)
                .load_const(15, stride_val);
            if via_neg_mul {
                // Computes `r8 = r7 + (-186) * 4 = 256 < r7 = 1000` via negative multiplier!
                asm.load_const(12, bound_or_mult)
                    .mul(8, 12, 15)
                    .add(8, 8, 7);
            } else {
                asm.load_const(8, bound_or_mult);
            }
            asm.load_const(2, 0)
                .store_mem(8, 0)
                .load_const(3, 1)
                .label("outer_loop")
                .cmp_lt(14, 2, 3)
                .jz(14, "search_failed")
                .mul(14, 2, 13)
                .add(14, 14, 8)
                .load_mem(4, 14)
                .add(2, 2, 9)
                .mul(12, 4, 15)
                .add(12, 12, 7)
                .cmp_lt(14, 12, 8)
                .jz(14, "outer_loop")
                .load_mem(14, 12)
                .jnz(14, "outer_loop")
                .store_mem(12, 9)
                .syscall(VmSyscall::IsGoal, 14, Some(4), None)
                .jnz(14, "goal_found")
                .load_const(5, 0)
                .label("inner_loop")
                .cmp_lt(14, 5, 1)
                .jz(14, "outer_loop")
                .syscall(VmSyscall::Step, 6, Some(4), Some(5))
                .load_const(14, 0)
                .cmp_lt(14, 6, 14)
                .jnz(14, "next_action")
                .mul(14, 3, 13)
                .add(14, 14, 8)
                .store_mem(14, 6)
                .add(3, 3, 9)
                .label("next_action")
                .add(5, 5, 9)
                .jmp("inner_loop")
                .label("goal_found")
                .load_const(14, 0)
                .halt(Some(14))
                .label("search_failed")
                .load_const(14, 1)
                .halt(Some(14));
            let prog = asm.build(name, vec![]);

            let before = execute_vm_program(&prog, &SelfLoopThenGoalEnv, &budget);
            let pass4 = apply_reflective_pass(
                &prog,
                ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
            );
            assert!(
                !pass4.changed,
                "R5-CRITICAL-3 ({name}): Negative base / aligned <= base must refuse splice: {}",
                pass4.summary
            );
            let after = execute_vm_program(&pass4.program, &SelfLoopThenGoalEnv, &budget);
            assert_eq!(after.halt_reason, before.halt_reason);
            assert_eq!(after.exit_code, before.exit_code);
        }
    }

    #[test]
    fn test_pass4_r6_critical1_variant_a_start_parent_neg1_and_dynamic_fill_refuses_splice() {
        // R6-CRITICAL-1 Variant A: Post-exit code writes a forged state ID into `< visited_base`
        // (at `visited_base + (-1) * 4 + 1`), then walks 3 parent hops starting from `goal = 2`
        // WITHOUT checking `walk != start_state`:
        //   hop 1: `parent[2] = 1 (start)`
        //   hop 2: `parent[1] = -1` (initial prologue sentinel!)
        //   hop 3: `parent[-1] = mem[visited_base - 3]` (forged state ID!)
        //   load:  `mem[visited_base + forged * 4]` == queue slot 2's `act = 1` (vs 0 if self-loop pruned!).
        // Tested for BOTH static `StoreMem [29], 58` (`mem[32 + 58*4] = mem[264]`) AND dynamic `r7`
        // guarded `WrittenPrefix` loop writing `1026` into `0..r7` (`mem[512 + 1026*4] = mem[4616]`).
        let budget = VmBudget {
            max_instructions: 30_000,
            max_mem_words: 8_192,
            max_call_depth: 16,
            max_description_bits: 16_384,
        };

        for dynamic_r7 in [false, true] {
            let mut asm = VmAssembler::new();
            asm.syscall(VmSyscall::StartState, 0, None, None)
                .syscall(VmSyscall::NumActions, 1, None, None);
            if dynamic_r7 {
                append_dynamic_memory_layout(&mut asm);
            } else {
                asm.load_const(7, 32).load_const(8, 256);
            }
            asm.load_const(9, 1)
                .load_const(13, 3)
                .load_const(15, VM_STATE_RECORD_STRIDE)
                .load_const(2, 0)
                .store_mem(8, 0)
                .add(14, 8, 9)
                .load_const(10, -1)
                .store_mem(14, 10)
                .add(14, 14, 9)
                .store_mem(14, 10)
                .load_const(3, 1)
                .label("outer_loop")
                .cmp_lt(14, 2, 3)
                .jz(14, "search_failed")
                .mul(14, 2, 13)
                .add(14, 14, 8)
                .load_mem(4, 14)
                .add(14, 14, 9)
                .load_mem(10, 14)
                .add(14, 14, 9)
                .load_mem(11, 14)
                .add(2, 2, 9)
                .mul(12, 4, 15)
                .add(12, 12, 7)
                .cmp_lt(14, 12, 8)
                .jz(14, "outer_loop")
                .load_mem(14, 12)
                .jnz(14, "outer_loop")
                .store_mem(12, 9)
                .add(14, 12, 9)
                .store_mem(14, 10)
                .add(14, 14, 9)
                .store_mem(14, 11)
                .syscall(VmSyscall::IsGoal, 14, Some(4), None)
                .jnz(14, "goal_found")
                .load_const(5, 0)
                .label("inner_loop")
                .cmp_lt(14, 5, 1)
                .jz(14, "outer_loop")
                .syscall(VmSyscall::Step, 6, Some(4), Some(5))
                .load_const(14, 0)
                .cmp_lt(14, 6, 14)
                .jnz(14, "next_action")
                .mul(14, 3, 13)
                .add(14, 14, 8)
                .store_mem(14, 6)
                .add(14, 14, 9)
                .store_mem(14, 4)
                .add(14, 14, 9)
                .store_mem(14, 5)
                .add(3, 3, 9)
                .label("next_action")
                .add(5, 5, 9)
                .jmp("inner_loop")
                .label("goal_found");

            if dynamic_r7 {
                // Guarded `WrittenPrefix` loop writing `1026` strictly into `[0, r7)` (overwrites
                // `mem[512 + (-1)*4 + 1] = mem[509] = 1026`, passing R5-CRITICAL-2!).
                asm.load_const(12, 0)
                    .load_const(13, 1026)
                    .label("fill_loop")
                    .cmp_lt(14, 12, 7)
                    .jz(14, "do_walk")
                    .store_mem(12, 13)
                    .add(12, 12, 9)
                    .jmp("fill_loop")
                    .label("do_walk");
            } else {
                // Direct `< visited_base` store `mem[29] = 58` (passing R5-CRITICAL-2!).
                asm.load_const(12, 29)
                    .load_const(13, 58)
                    .store_mem(12, 13);
            }

            // 3-hop unguarded parent walk (no `walk != start_state` check!):
            // hop 1: cur (2) -> parent[2] = 1 (start)
            asm.mov(10, 4)
                .mul(14, 10, 15)
                .add(14, 14, 7)
                .add(11, 14, 9)
                .load_mem(10, 11)
                // hop 2: 1 (start) -> parent[1] = -1!
                .mul(14, 10, 15)
                .add(14, 14, 7)
                .add(11, 14, 9)
                .load_mem(10, 11)
                // hop 3: -1 -> mem[visited_base - 3] = 58 (static) or 1026 (dynamic)!
                .mul(14, 10, 15)
                .add(14, 14, 7)
                .add(11, 14, 9)
                .load_mem(10, 11)
                // Read queue slot 2 word 2 (`mem[264]` or `mem[4616]`, == 1 before splice, 0 if pruned!)
                .mul(14, 10, 15)
                .add(14, 14, 7)
                .load_mem(14, 14)
                .halt(Some(14))
                .label("search_failed")
                .load_const(14, 9)
                .halt(Some(14));
            let prog = asm.build("r6_critical1_variant_a_start_parent", vec![]);

            let before = execute_vm_program(&prog, &SelfLoopOneThenGoalTwoEnv, &budget);
            assert_eq!(before.halt_reason, VmHaltReason::Halted);
            assert_eq!(before.exit_code, 1);

            let pass4 = apply_reflective_pass(
                &prog,
                ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
            );
            assert!(
                !pass4.changed,
                "R6-CRITICAL-1 Variant A (dynamic_r7={dynamic_r7}): Unguarded parent[start] == -1 walk must refuse splice: {}",
                pass4.summary
            );
            let after = execute_vm_program(&pass4.program, &SelfLoopOneThenGoalTwoEnv, &budget);
            assert_eq!(after.halt_reason, VmHaltReason::Halted);
            assert_eq!(after.exit_code, 1);
        }
    }

    struct SelfLoopZeroThenNegOneGoalEnv;

    impl VmHostEnv for SelfLoopZeroThenNegOneGoalEnv {
        fn start_state(&self) -> i128 {
            0
        }
        fn is_goal(&self, state: i128) -> bool {
            state == -1
        }
        fn num_actions(&self) -> i128 {
            2
        }
        fn step(&self, state: i128, action: i128) -> i128 {
            match (state, action) {
                (0, 0) => 0,  // self-loop -> queue slot 1 (259..261)
                (0, 1) => -1, // negative non-start goal -> queue slot 2 (262..264, act = 1 at mem[264])
                _ => -999,
            }
        }
    }

    #[test]
    fn test_pass4_r6_critical1_variant_b_no_neg_guard_negative_state_parent_refuses_splice() {
        // R6-CRITICAL-1 Variant B: Solver has `has_neg_guard == false` (no `CmpLt next, 0` guard,
        // only `CmpEq next, -999`), allowing `next = -1` (`!= start_state`) to be enqueued and
        // marked at `mem[32 + (-1)*4] = mem[28]`. At `goal_found` (`cur = -1 != 0`), even WITH a
        // valid `walk != start_state` check, a `< visited_base` store writes `58` into `mem[29]`
        // (`parent[-1]`) so `parent[-1]` reloads `58` and reads queue `mem[264] == 1`!
        // Requiring `has_neg_guard` inside `initial_queue_start_only` refuses splice in BOTH the
        // forged-parent exploit AND an unguarded `emit_path` solver without `CmpLt next, 0`.
        let budget = VmBudget {
            max_instructions: 20_000,
            max_mem_words: 1_024,
            max_call_depth: 16,
            max_description_bits: 16_384,
        };

        for use_emit_path in [false, true] {
            let mut asm = VmAssembler::new();
            asm.syscall(VmSyscall::StartState, 0, None, None)
                .syscall(VmSyscall::NumActions, 1, None, None)
                .load_const(7, 32)
                .load_const(8, 256)
                .load_const(9, 1)
                .load_const(13, 3)
                .load_const(15, VM_STATE_RECORD_STRIDE)
                .load_const(2, 0)
                .store_mem(8, 0)
                .add(14, 8, 9)
                .load_const(10, -1)
                .store_mem(14, 10)
                .add(14, 14, 9)
                .store_mem(14, 10)
                .load_const(3, 1)
                .label("outer_loop")
                .cmp_lt(14, 2, 3)
                .jz(14, "search_failed")
                .mul(14, 2, 13)
                .add(14, 14, 8)
                .load_mem(4, 14)
                .add(14, 14, 9)
                .load_mem(10, 14)
                .add(14, 14, 9)
                .load_mem(11, 14)
                .add(2, 2, 9)
                .mul(12, 4, 15)
                .add(12, 12, 7)
                .cmp_lt(14, 12, 8)
                .jz(14, "outer_loop")
                .load_mem(14, 12)
                .jnz(14, "outer_loop")
                .store_mem(12, 9)
                .add(14, 12, 9)
                .store_mem(14, 10)
                .add(14, 14, 9)
                .store_mem(14, 11)
                .syscall(VmSyscall::IsGoal, 14, Some(4), None)
                .jnz(14, "goal_found")
                .load_const(5, 0)
                .label("inner_loop")
                .cmp_lt(14, 5, 1)
                .jz(14, "outer_loop")
                .syscall(VmSyscall::Step, 6, Some(4), Some(5))
                // NO `CmpLt next, 0` guard (`has_neg_guard == false`) — allows negative `next = -1`!
                .load_const(14, -999)
                .cmp_eq(14, 6, 14)
                .jnz(14, "next_action")
                .mul(14, 3, 13)
                .add(14, 14, 8)
                .store_mem(14, 6)
                .add(14, 14, 9)
                .store_mem(14, 4)
                .add(14, 14, 9)
                .store_mem(14, 5)
                .add(3, 3, 9)
                .label("next_action")
                .add(5, 5, 9)
                .jmp("inner_loop")
                .label("goal_found");

            if use_emit_path {
                asm.call("emit_path")
                    .load_const(14, 0)
                    .halt(Some(14))
                    .label("search_failed")
                    .load_const(14, 1)
                    .halt(Some(14));
                append_emit_path_subroutine(&mut asm);
            } else {
                // Passes `walk != start_state` (since `-1 != 0`) AND `< visited_base` (`29 < 32`),
                // clobbers `parent[-1]` at `mem[29] = 58`, then reads queue `mem[264] == 1`!
                asm.load_const(12, 29)
                    .load_const(13, 58)
                    .store_mem(12, 13)
                    .mov(10, 4)
                    .cmp_eq(14, 10, 0)
                    .jnz(14, "search_failed")
                    .mul(14, 10, 15)
                    .add(14, 14, 7)
                    .add(11, 14, 9)
                    .load_mem(10, 11) // reloads forged 58 from parent[-1] at mem[29]!
                    .mul(14, 10, 15)
                    .add(14, 14, 7) // 32 + 58 * 4 = 264 (queue slot 2 word 2!)
                    .load_mem(14, 14) // == 1 with self-loop, 0 if pruned!
                    .halt(Some(14))
                    .label("search_failed")
                    .load_const(14, 9)
                    .halt(Some(14));
            }
            let prog = asm.build("r6_critical1_variant_b_no_neg_guard", vec![]);

            let before = execute_vm_program(&prog, &SelfLoopZeroThenNegOneGoalEnv, &budget);
            assert_eq!(before.halt_reason, VmHaltReason::Halted);
            assert_eq!(before.exit_code, if use_emit_path { 0 } else { 1 });

            let pass4 = apply_reflective_pass(
                &prog,
                ReflectivePassKind::InjectSelfLoopAndVisitedEarlyPrune,
            );
            assert!(
                !pass4.changed,
                "R6-CRITICAL-1 Variant B (use_emit_path={use_emit_path}): Missing has_neg_guard must refuse parent_record_offsets certification: {}",
                pass4.summary
            );
            let after =
                execute_vm_program(&pass4.program, &SelfLoopZeroThenNegOneGoalEnv, &budget);
            assert_eq!(after.halt_reason, before.halt_reason);
            assert_eq!(after.exit_code, before.exit_code);
            assert_eq!(after.emitted_actions, before.emitted_actions);
        }
    }
}
