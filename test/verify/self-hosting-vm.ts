/**
 * Standalone Pure-Discrete Mutated Verification Suite for:
 * Link Pure-Data Bytecode VM & Semantics-Preserving Reflective Self-Rewriting Tower
 * (`code/vm/self-hosting-vm.ts`).
 *
 * Strictly discrete and 100% deterministic:
 * - Zero float literals, zero Math.*, zero Float*Array, zero parseFloat, zero NaN/Infinity.
 * - Zero PRNGs/randomness, zero wall-clock calls, zero .localeCompare.
 */

import assert from 'node:assert/strict'
import { ImmutableBoundary, makeRatio, ratioEq, ratioGt, type DiscreteProblem } from '../../code/base/minimal-kernel'
import {
  DEFAULT_REFLECTIVE_VM_BUDGET,
  MAX_VM_WORD_BITS,
  VM_OPCODES,
  VM_SYSCALLS,
  VmAssembler,
  applyReflectivePass,
  buildBaselineSelfHostedSolverProgram,
  buildDefaultReflectiveBenchmarkSplits,
  buildGridMazeProblem,
  buildSelfHostedBfsSolverProgram,
  buildSelfHostedGuidedSolverProgram,
  certifyReflectiveUpgrade,
  computeCallClobberedRegisters,
  createVmBoundaryAgent,
  createVmHostEnvForProblem,
  createVmProgram,
  executeVmProgram,
  formatReflectiveReport,
  hashVmProgram,
  runReflectiveSelfImprovementLoop,
  validateVmProgram,
  verifyBehavioralEquivalence,
  verifyVmProblemSolution,
  vmProgramDescriptionBits,
  type VmBudget,
  type VmHostEnv,
  type VmInstruction,
  type VmProgram,
  type VmSearchProblem,
} from '../../code/vm/self-hosting-vm'

function makeBaseBudget(overrides?: Partial<VmBudget>): VmBudget {
  return Object.freeze({
    maxInstructions: overrides?.maxInstructions ?? 20_000n,
    maxMemWords: overrides?.maxMemWords ?? 16_384n,
    maxCallDepth: overrides?.maxCallDepth ?? 32n,
    maxDescriptionBits: overrides?.maxDescriptionBits ?? 16_384n,
  })
}

function makeSimpleHostEnv(): VmHostEnv {
  return Object.freeze({
    startState: () => 5n,
    isGoal: (s: bigint) => s === 9n,
    numActions: () => 4n,
    numStates: () => 16n,
    step: (s: bigint, a: bigint) => s + a + 1n,
    heuristic: (s: bigint) => (s < 9n ? 9n - s : 0n),
    stateFeature: (s: bigint, featIdx: bigint) => s * 10n + featIdx,
  })
}

function verifyAllOpcodesAndSyscalls(): void {
  assert.equal(VM_OPCODES.length, 19, 'VM ISA must define exactly 19 opcodes')
  assert.equal(VM_SYSCALLS.length, 8, 'VM ISA must define exactly 8 syscalls')

  const asm = new VmAssembler()
  asm
    .nop()
    .loadConst(0, -7n)
    .loadConst(1, 2n)
    .divFloor(2, 0, 1) // r2 = floor(-7 / 2) = -4
    .loadConst(3, 5n)
    .modPos(4, 0, 3) // r4 = (-7 mod 5) = 3
    .add(5, 2, 4) // r5 = -4 + 3 = -1
    .sub(6, 3, 1) // r6 = 5 - 2 = 3
    .mul(7, 6, 4) // r7 = 3 * 3 = 9
    .mov(8, 7) // r8 = 9
    .cmpEq(9, 7, 8) // r9 = 1
    .cmpLt(10, 5, 6) // r10 = 1 (-1 < 3)
    .jz(9, 'bad_branch')
    .jnz(10, 'mem_phase')
    .label('bad_branch')
    .loadConst(15, 99n)
    .halt(15)
    .label('mem_phase')
    .loadConst(11, 3n)
    .storeMem(11, 7) // mem[3] = 9
    .loadMem(12, 11) // r12 = 9
    .call('sub_syscalls')
    .jmp('done_ok')
    .label('sub_syscalls')
    .syscall('SYS_START_STATE', 0) // r0 = 5
    .syscall('SYS_NUM_ACTIONS', 1) // r1 = 4
    .syscall('SYS_NUM_STATES', 2) // r2 = 16
    .syscall('SYS_STEP', 3, 0, 1) // r3 = 5 + 4 + 1 = 10
    .syscall('SYS_IS_GOAL', 4, 7) // r4 = isGoal(9) = 1
    .syscall('SYS_HEURISTIC', 5, 0) // r5 = heuristic(5) = 4
    .syscall('SYS_STATE_FEAT', 6, 0, 1) // r6 = 5 * 10 + 4 = 54
    .syscall('SYS_EMIT_ACTION', 13, 1) // emit 4n, r13 = 1
    .ret()
    .label('done_ok')
    .loadConst(15, 0n)
    .halt(15)

  const prog = asm.build('all_19_opcodes_and_8_syscalls')
  const usedOps = new Set(prog.code.map(i => i.op))
  const usedSys = new Set(
    prog.code.filter(i => i.op === 'SYSCALL').map(i => (i.op === 'SYSCALL' ? i.syscall : '')),
  )
  assert.equal(usedOps.size, 19, 'Test program must execute all 19 VM opcodes')
  assert.equal(usedSys.size, 8, 'Test program must execute all 8 VM syscalls')

  const exec = executeVmProgram(prog, makeSimpleHostEnv(), makeBaseBudget())
  assert.equal(exec.haltReason, 'halted')
  assert.equal(exec.exitCode, 0n)
  assert.deepEqual(exec.emittedActions, [4n])
  assert.equal(exec.finalRegisters[0], 5n)
  assert.equal(exec.finalRegisters[1], 4n)
  assert.equal(exec.finalRegisters[2], 16n)
  assert.equal(exec.finalRegisters[3], 10n)
  assert.equal(exec.finalRegisters[4], 1n)
  assert.equal(exec.finalRegisters[5], 4n)
  assert.equal(exec.finalRegisters[6], 54n)
  assert.equal(exec.finalRegisters[7], 9n)
  assert.equal(exec.finalRegisters[12], 9n)
  assert.equal(exec.finalRegisters[13], 1n)
  assert.equal(exec.peakCallDepth, 1n)
  assert.equal(exec.envStepsUsed, 1n)
  assert.ok(exec.descriptionBits > 0n)
}

function verifyFailClosedValidationAndMetering(): void {
  // 1. OOB jump target
  const oobJump = {
    kind: 'link_vm_program',
    id: 'bad_oob_jump',
    passHistory: [],
    code: [{ op: 'JMP', target: 5 }, { op: 'HALT' }],
  }
  assert.equal(validateVmProgram(oobJump).valid, false, 'OOB jump target must fail validation')

  // 2. OOB register
  const oobReg = {
    kind: 'link_vm_program',
    id: 'bad_oob_reg',
    passHistory: [],
    code: [{ op: 'LOAD_CONST', dst: 16, value: 1n }, { op: 'HALT' }],
  }
  assert.equal(validateVmProgram(oobReg).valid, false, 'Register 16 must fail validation')

  // 3. Invalid opcode
  const badOp = {
    kind: 'link_vm_program',
    id: 'bad_op',
    passHistory: [],
    code: [{ op: 'EVAL_JS' }],
  }
  assert.equal(validateVmProgram(badOp).valid, false, 'Invalid opcode must fail validation')

  // 4. Invalid syscall & bad arity
  const badSys = {
    kind: 'link_vm_program',
    id: 'bad_sys',
    passHistory: [],
    code: [{ op: 'SYSCALL', syscall: 'SYS_EXEC', dst: 0 }],
  }
  assert.equal(validateVmProgram(badSys).valid, false, 'Invalid syscall must fail validation')

  const badArity = {
    kind: 'link_vm_program',
    id: 'bad_arity',
    passHistory: [],
    code: [{ op: 'SYSCALL', syscall: 'SYS_START_STATE', dst: 0, arg0: 1 }],
  }
  assert.equal(validateVmProgram(badArity).valid, false, 'Excess syscall arg0 must fail validation')

  // 5. Huge LOAD_CONST (1n << 500_000n) rejected in O(1) against MAX_VM_WORD_BITS = 128n
  assert.equal(MAX_VM_WORD_BITS, 128n)
  const hugeConst = {
    kind: 'link_vm_program',
    id: 'huge_const_bomb',
    passHistory: [],
    code: [{ op: 'LOAD_CONST', dst: 0, value: 1n << 500_000n }, { op: 'HALT' }],
  }
  const hugeRes = validateVmProgram(hugeConst)
  assert.equal(hugeRes.valid, false, 'LOAD_CONST 1n << 500_000n must be rejected fail-closed')
  assert.equal(hugeRes.descriptionBits, 0n, 'Rejected oversized LOAD_CONST must not compute B_dl')

  // 6. Hard MAX_VM_WORD_BITS squaring bomb: MUL r0, r0, r0 -> arithmetic_overflow
  const squareBomb = createVmProgram('square_bomb', [
    { op: 'LOAD_CONST', dst: 0, value: 1n << 65n },
    { op: 'MUL', dst: 0, a: 0, b: 0 },
    { op: 'HALT' },
  ])
  const squareExec = executeVmProgram(squareBomb, makeSimpleHostEnv(), makeBaseBudget())
  assert.equal(
    squareExec.haltReason,
    'arithmetic_overflow',
    'Squaring 2^65 exceeds 128-bit VM word cap and must halt with arithmetic_overflow',
  )

  // 7. SYS_EMIT_ACTION memory metering with maxMemWords = 0n -> out_of_memory
  const emitProg = createVmProgram('emit_zero_mem', [
    { op: 'LOAD_CONST', dst: 1, value: 0n },
    { op: 'SYSCALL', syscall: 'SYS_EMIT_ACTION', dst: 2, arg0: 1 },
    { op: 'HALT' },
  ])
  const emitOom = executeVmProgram(
    emitProg,
    makeSimpleHostEnv(),
    makeBaseBudget({ maxMemWords: 0n }),
  )
  assert.equal(
    emitOom.haltReason,
    'out_of_memory',
    'SYS_EMIT_ACTION must charge memory budget and halt with out_of_memory when maxMemWords = 0n',
  )
  assert.equal(emitOom.emittedActions.length, 0)

  // 8. Infinite loop -> out_of_instructions
  const infLoop = createVmProgram('infinite_loop', [{ op: 'JMP', target: 0 }])
  const loopRes = executeVmProgram(
    infLoop,
    makeSimpleHostEnv(),
    makeBaseBudget({ maxInstructions: 50n }),
  )
  assert.equal(loopRes.haltReason, 'out_of_instructions')
  assert.equal(loopRes.instructionsExecuted, 50n)

  // 9. Unbounded recursion -> stack_overflow
  const recBomb = createVmProgram('recursion_bomb', [{ op: 'CALL', target: 0 }])
  const recRes = executeVmProgram(
    recBomb,
    makeSimpleHostEnv(),
    makeBaseBudget({ maxCallDepth: 8n }),
  )
  assert.equal(recRes.haltReason, 'stack_overflow')
  assert.equal(recRes.peakCallDepth, 8n)
}

function verifyPass1TrailingNopFallOffEnd(): void {
  // Jump targets trailing NOP at pc=4 -> original falls off end with exitCode 0n.
  // Before trailing NOP is HALT r1 with r1=99n. Clamping backward to pc=3 would corrupt exitCode to 99n!
  const prog = createVmProgram('trailing_nop_falloff', [
    { op: 'LOAD_CONST', dst: 0, value: 0n },
    { op: 'LOAD_CONST', dst: 1, value: 99n },
    { op: 'JZ', cond: 0, target: 4 },
    { op: 'HALT', codeReg: 1 },
    { op: 'NOP' },
  ])
  const env = makeSimpleHostEnv()
  const budget = makeBaseBudget()
  const before = executeVmProgram(prog, env, budget)
  assert.equal(before.haltReason, 'halted')
  assert.equal(before.exitCode, 0n)

  const pass1 = applyReflectivePass(prog, 'eliminate_dead_nops_and_dead_moves')
  assert.equal(pass1.changed, true, 'Pass 1 must remove trailing NOP')
  assert.equal(pass1.rewriteKind, 'bytecode_rewrite')
  assert.equal(pass1.semanticsPreserving, true)
  const after = executeVmProgram(pass1.program, env, budget)
  assert.equal(after.haltReason, 'halted')
  assert.equal(
    after.exitCode,
    0n,
    'Pass 1 must preserve fall-off-end exit 0 (never clamp target backward onto HALT r1)',
  )
}

function verifyPass3TransitiveCallClobberSafety(): void {
  // Natural loop executes 3 times: each iteration calls helper_outer -> helper_inner,
  // which clobbers r2 = 100n. Loop reloads r2 = 7n after CALL and adds r2 into r0.
  // Exact result: 3 * 7n = 21n. If Pass 3 mistakenly hoisted LOAD_CONST r2, 7n out of loop,
  // iterations 2 and 3 would add 100n (producing 207n instead of 21n)!
  const asm = new VmAssembler()
  asm
    .loadConst(0, 0n) // r0 = accumulator
    .loadConst(3, 0n) // r3 = counter
    .loadConst(4, 3n) // r4 = limit
    .loadConst(5, 1n) // r5 = step
    .label('loop_head')
    .cmpLt(6, 3, 4)
    .jz(6, 'loop_done')
    .call('helper_outer')
    .loadConst(2, 7n) // MUST NOT be hoisted because helper_outer transitively clobbers r2!
    .add(0, 0, 2)
    .add(3, 3, 5)
    .jmp('loop_head')
    .label('loop_done')
    .halt(0)
    .label('helper_outer')
    .call('helper_inner')
    .ret()
    .label('helper_inner')
    .loadConst(2, 100n)
    .ret()

  const prog = asm.build('transitive_call_clobber_test')
  const clobbers = computeCallClobberedRegisters(prog.code)
  const callPc = prog.code.findIndex(i => i.op === 'CALL')
  assert.ok(callPc >= 0)
  const outerTarget = prog.code[callPc]!.op === 'CALL' ? prog.code[callPc]!.target : -1
  const outerMask = clobbers.get(outerTarget) ?? 0
  assert.notEqual(outerMask & (1 << 2), 0, 'Transitive CALL clobber mask must mark r2 as clobbered')

  const env = makeSimpleHostEnv()
  const budget = makeBaseBudget()
  const before = executeVmProgram(prog, env, budget)
  assert.equal(before.haltReason, 'halted')
  assert.equal(before.exitCode, 21n)

  const pass3 = applyReflectivePass(prog, 'hoist_loop_invariants')
  const after = executeVmProgram(pass3.program, env, budget)
  assert.equal(after.haltReason, 'halted')
  assert.equal(
    after.exitCode,
    21n,
    'Pass 3 must preserve exact 21n === 21n across transitive CALL clobber',
  )
}

function buildCustomReverseActionLazyBfs(): VmProgram {
  // Custom unoptimized BFS iterating actions in REVERSE order (numActions - 1 down to 0)
  // with NO self-loop or visited[next] early pruning before enqueueing.
  const asm = new VmAssembler()
  asm
    .syscall('SYS_START_STATE', 0) // r0 = start
    .syscall('SYS_NUM_ACTIONS', 1) // r1 = numActions
    .syscall('SYS_NUM_STATES', 7) // r7 = STATE_BASE = N
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7) // r8 = QUEUE_BASE = 5 * N
    .loadConst(9, 1n)
    .loadConst(13, 3n) // queue stride = 3
    .loadConst(2, 0n) // qHead = 0
    // Enqueue (start, -1, -1)
    .storeMem(8, 0)
    .add(14, 8, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15)
    .add(14, 14, 9)
    .storeMem(14, 15)
    .loadConst(3, 1n) // qTail = 1

    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14) // r4 = cur
    .add(14, 14, 9)
    .loadMem(10, 14) // r10 = parent
    .add(14, 14, 9)
    .loadMem(11, 14) // r11 = act
    .add(2, 2, 9)
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7) // r12 = STATE_BASE + cur * 4
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9) // visited[cur] = 1
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .syscall('SYS_IS_GOAL', 14, 4)
    .jnz(14, 'goal_found')
    .sub(5, 1, 9) // r5 = act = numActions - 1 (REVERSE order!)

    .label('inner_loop')
    .loadConst(14, 0n)
    .cmpLt(14, 5, 14) // act < 0?
    .jnz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5) // r6 = next
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14) // next < 0?
    .jnz(14, 'next_action')
    // Lazy enqueue WITHOUT self-loop or visited[next] early prune
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(3, 3, 9)

    .label('next_action')
    .sub(5, 5, 9) // act -= 1
    .jmp('inner_loop')

    .label('goal_found')
    .loadConst(12, 0n)
    .mov(10, 4)
    .label('bt')
    .cmpEq(14, 10, 0)
    .jnz(14, 'fw')
    .loadConst(15, 4n)
    .mul(14, 10, 15)
    .add(14, 14, 7)
    .add(11, 14, 9)
    .loadMem(14, 11) // parent
    .add(11, 11, 9)
    .loadMem(15, 11) // act
    .storeMem(12, 15)
    .add(12, 12, 9)
    .mov(10, 14)
    .jmp('bt')
    .label('fw')
    .jz(12, 'exit_ok')
    .sub(12, 12, 9)
    .loadMem(14, 12)
    .syscall('SYS_EMIT_ACTION', 15, 14)
    .jmp('fw')
    .label('exit_ok')
    .loadConst(14, 0n)
    .halt(14)

    .label('search_failed')
    .loadConst(14, 1n)
    .halt(14)

  return asm.build('custom_reverse_action_bfs')
}

function verifyPass4BytecodeSpliceAndPass5StructuralGate(): void {
  // Pass 4 genuine bytecode splicing on custom reverse-action BFS
  const revBfs = buildCustomReverseActionLazyBfs()
  const grid3x3 = buildGridMazeProblem({
    id: 'open_3x3_rev',
    width: 3,
    height: 3,
    startX: 0,
    startY: 0,
    goalX: 2,
    goalY: 2,
    walls: [],
  })
  const env3 = createVmHostEnvForProblem(grid3x3)
  const budget = makeBaseBudget()

  const beforeExec = executeVmProgram(revBfs, env3, budget)
  assert.equal(beforeExec.haltReason, 'halted')
  assert.equal(verifyVmProblemSolution(grid3x3, beforeExec.emittedActions), true)
  const beforeStr = beforeExec.emittedActions.map(a => a.toString())
  assert.deepEqual(
    beforeStr,
    ['1', '1', '0', '0'],
    'Custom reverse-action BFS must find Down-Down-Right-Right [1,1,0,0]',
  )

  const pass4 = applyReflectivePass(revBfs, 'inject_self_loop_and_visited_early_prune')
  assert.equal(pass4.changed, true, 'Pass 4 must splice early-prune guards into custom reverse BFS')
  assert.ok(
    pass4.summary.includes('self-loop (next==cur)') && pass4.summary.includes('visited[next]'),
    `Pass 4 must splice BOTH self-loop and visited[next] into bounded monotonic reverse BFS; got: ${pass4.summary}`,
  )
  assert.equal(pass4.rewriteKind, 'bytecode_rewrite')
  assert.equal(pass4.semanticsPreserving, true)

  const afterExec = executeVmProgram(pass4.program, env3, budget)
  assert.equal(afterExec.haltReason, 'halted')
  const afterStr = afterExec.emittedActions.map(a => a.toString())
  assert.deepEqual(
    afterStr,
    ['1', '1', '0', '0'],
    'Pass 4 splice must preserve exact reverse-action order [1,1,0,0]',
  )
  assert.ok(
    afterExec.instructionsExecuted < beforeExec.instructionsExecuted,
    `Pass 4 must reduce instructions (${afterExec.instructionsExecuted} < ${beforeExec.instructionsExecuted})`,
  )
  assert.ok(
    afterExec.peakMemWords < beforeExec.peakMemWords,
    `Pass 4 must reduce peak memory words (${afterExec.peakMemWords} < ${beforeExec.peakMemWords})`,
  )

  // Pass 5 rejecting 6-instruction dummy non-solver while upgrading genuine frontier solver
  const dummySixInst = createVmProgram('dummy_6_inst_stub', [
    { op: 'SYSCALL', syscall: 'SYS_START_STATE', dst: 0 },
    { op: 'SYSCALL', syscall: 'SYS_IS_GOAL', dst: 1, arg0: 0 },
    { op: 'SYSCALL', syscall: 'SYS_NUM_ACTIONS', dst: 2 },
    { op: 'SYSCALL', syscall: 'SYS_STEP', dst: 3, arg0: 0, arg1: 2 },
    { op: 'SYSCALL', syscall: 'SYS_EMIT_ACTION', dst: 4, arg0: 2 },
    { op: 'HALT' },
  ])
  assert.equal(dummySixInst.code.length, 6)
  const dummyPass5 = applyReflectivePass(dummySixInst, 'synthesize_heuristic_guided_priority_rewrite')
  assert.equal(
    dummyPass5.changed,
    false,
    'Pass 5 must reject 6-instruction dummy non-solver lacking frontier loops',
  )
  assert.equal(dummyPass5.rewriteKind, 'heuristic_priority_frontier_synthesis')
  assert.equal(dummyPass5.semanticsPreserving, false)

  const genuinePass5 = applyReflectivePass(
    buildBaselineSelfHostedSolverProgram('genuine_solver'),
    'synthesize_heuristic_guided_priority_rewrite',
  )
  assert.equal(genuinePass5.changed, true, 'Pass 5 must upgrade genuine frontier solver')
  assert.equal(genuinePass5.rewriteKind, 'heuristic_priority_frontier_synthesis')
  assert.equal(genuinePass5.semanticsPreserving, false)
  assert.equal(
    genuinePass5.program.code.some(i => i.op === 'SYSCALL' && i.syscall === 'SYS_HEURISTIC'),
    true,
    'Pass 5 synthesized frontier solver must query SYS_HEURISTIC',
  )
}

function countLoadMem(program: VmProgram): number {
  let count = 0
  for (let i = 0; i < program.code.length; i += 1) {
    if (program.code[i]!.op === 'LOAD_MEM') {
      count += 1
    }
  }
  return count
}

function buildUnboundedReverseActionLazyBfs(withCurIndexGuard: boolean): VmProgram {
  // Reverse-action lazy BFS WITHOUT any `CMP_LT addrReg, boundReg` guard on STATE_BASE + cur * 4,
  // so visitedLayout.boundReg === null.
  const asm = new VmAssembler()
  asm
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .syscall('SYS_NUM_STATES', 7) // r7 = STATE_BASE = N
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7) // r8 = QUEUE_BASE = 5 * N
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    .loadConst(2, 0n)
    .storeMem(8, 0)
    .add(14, 8, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15)
    .add(14, 14, 9)
    .storeMem(14, 15)
    .loadConst(3, 1n)

    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14) // r4 = cur
    .add(14, 14, 9)
    .loadMem(10, 14)
    .add(14, 14, 9)
    .loadMem(11, 14)
    .add(2, 2, 9)
  if (withCurIndexGuard) {
    // Guards cur < N on curReg (NOT addrReg < boundReg), leaving visitedLayout.boundReg === null
    asm.cmpLt(14, 4, 7).jz(14, 'outer_loop')
  }
  asm
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7) // r12 = STATE_BASE + cur * 4 (no CMP_LT r12, r8 -> boundReg === null)
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9)
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .syscall('SYS_IS_GOAL', 14, 4)
    .jnz(14, 'goal_found')
    .sub(5, 1, 9) // reverse action order: act = numActions - 1 down to 0

    .label('inner_loop')
    .loadConst(14, 0n)
    .cmpLt(14, 5, 14)
    .jnz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(3, 3, 9)

    .label('next_action')
    .sub(5, 5, 9)
    .jmp('inner_loop')

    .label('goal_found')
    .loadConst(12, 0n)
    .mov(10, 4)
    .label('bt')
    .cmpEq(14, 10, 0)
    .jnz(14, 'fw')
    .loadConst(15, 4n)
    .mul(14, 10, 15)
    .add(14, 14, 7)
    .add(11, 14, 9)
    .loadMem(14, 11)
    .add(11, 11, 9)
    .loadMem(15, 11)
    .storeMem(12, 15)
    .add(12, 12, 9)
    .mov(10, 14)
    .jmp('bt')
    .label('fw')
    .jz(12, 'exit_ok')
    .sub(12, 12, 9)
    .loadMem(14, 12)
    .syscall('SYS_EMIT_ACTION', 15, 14)
    .jmp('fw')
    .label('exit_ok')
    .loadConst(14, 0n)
    .halt(14)

    .label('search_failed')
    .loadConst(14, 1n)
    .halt(14)

  return asm.build(
    withCurIndexGuard ? 'attack_c1_unbounded_cur_guard_rev_bfs' : 'attack_c2_unbounded_unguarded_rev_bfs',
  )
}

function buildAliasedUnmarkingLazyBfs(viaTransitiveCall: boolean): VmProgram {
  // Bounded lazy BFS that marks visited[cur] = 1 via r12, counts visits to state 1 in r0
  // (halting with exitCode = 1n on the 2nd visit, or 0n on search_failed), and clears
  // visited[1] = 0 via aliased register r11 after expanding state 2's inner neighbor loop.
  const asm = new VmAssembler()
  asm
    .syscall('SYS_START_STATE', 14)
    .syscall('SYS_NUM_ACTIONS', 1)
    .syscall('SYS_NUM_STATES', 7) // r7 = STATE_BASE = N
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7) // r8 = QUEUE_BASE = 5 * N
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    .loadConst(2, 0n) // qHead = 0
    .loadConst(0, 0n) // r0 = visitsOfState1 = 0
    .storeMem(8, 14)
    .add(14, 8, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15)
    .add(14, 14, 9)
    .storeMem(14, 15)
    .loadConst(3, 1n) // qTail = 1

    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14) // r4 = cur
    .add(14, 14, 9)
    .loadMem(10, 14) // r10 = parent
    .add(14, 14, 9)
    .loadMem(11, 14) // r11 = act
    .add(2, 2, 9)
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7) // r12 = STATE_BASE + cur * 4
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9) // visited[cur] = 1 via r12
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    // Track visits to state 1; halt with exitCode = 1n on second visit
    .cmpEq(14, 4, 9)
    .jz(14, 'after_count_state1')
    .add(0, 0, 9)
    .loadConst(15, 2n)
    .cmpEq(14, 0, 15)
    .jnz(14, 'second_visit_exit_one')
    .label('after_count_state1')
    .loadConst(5, 0n)

    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'after_inner')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(3, 3, 9)

    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')

    .label('after_inner')
    // When cur == 2, clear visited[1] = 0 via aliased register r11 (NOT r12!)
    .loadConst(15, 2n)
    .cmpEq(14, 4, 15)
    .jz(14, 'outer_loop')
    .loadConst(15, 4n)
    .mul(11, 9, 15)
    .add(11, 11, 7) // r11 = STATE_BASE + 1 * 4
    .loadConst(14, 0n)
  if (viaTransitiveCall) {
    asm.call('unmark_outer').jmp('outer_loop')
  } else {
    asm.storeMem(11, 14).jmp('outer_loop')
  }

  asm
    .label('second_visit_exit_one')
    .loadConst(14, 1n)
    .halt(14)

    .label('search_failed')
    .loadConst(14, 0n)
    .halt(14)

  if (viaTransitiveCall) {
    asm
      .label('unmark_outer')
      .call('unmark_inner')
      .ret()
      .label('unmark_inner')
      .storeMem(11, 14)
      .ret()
  }

  return asm.build(
    viaTransitiveCall ? 'attack_d_transitive_call_unmark_bfs' : 'attack_b_aliased_r11_unmark_bfs',
  )
}

function verifyPass4AdversarialSoundnessAttacks(): number {
  let passed = 0

  // Attack C1: unbounded boundReg === null reverse-action lazy BFS (cur < N check on curReg)
  // where action 0 yields neighbor 50000 under maxMemWords = 500n.
  // Pass 4 must NOT splice LOAD_MEM (may only splice trap-free self-loop skip) and must
  // preserve exact halted, exitCode = 1n with zero out_of_memory crash!
  const attackC1Prog = buildUnboundedReverseActionLazyBfs(true)
  const attackC1Env: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: () => false,
    numActions: () => 2n,
    numStates: () => 8n,
    step: (s: bigint, a: bigint) => {
      if (s === 0n && a === 1n) {
        return 1n
      }
      if (s === 0n && a === 0n) {
        return 50_000n
      }
      return -1n
    },
  })
  const tightMemBudget = makeBaseBudget({ maxMemWords: 500n })
  const c1Before = executeVmProgram(attackC1Prog, attackC1Env, tightMemBudget)
  assert.equal(c1Before.haltReason, 'halted', 'Attack C1 baseline must halt cleanly')
  assert.equal(c1Before.exitCode, 1n, 'Attack C1 baseline must exit with code 1n')

  const c1Pass4 = applyReflectivePass(attackC1Prog, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    countLoadMem(c1Pass4.program),
    countLoadMem(attackC1Prog),
    'Attack C1 (boundReg === null) must NOT splice any LOAD_MEM visited guard',
  )
  assert.equal(
    c1Pass4.summary.includes('visited[next]'),
    false,
    `Attack C1 must never splice visited[next]; got: ${c1Pass4.summary}`,
  )
  assert.equal(
    c1Pass4.summary.includes('self-loop (next==cur)'),
    true,
    `Attack C1 cur-bounded monotonic loop should splice trap-free self-loop skip only; got: ${c1Pass4.summary}`,
  )
  const c1After = executeVmProgram(c1Pass4.program, attackC1Env, tightMemBudget)
  assert.equal(c1After.haltReason, 'halted', 'Attack C1 after Pass 4 must halt with zero OOM crash')
  assert.equal(c1After.exitCode, 1n, 'Attack C1 after Pass 4 must preserve exact exitCode = 1n')
  passed += 1

  // Attack C2: completely unguarded boundReg === null reverse-action lazy BFS where action 1
  // yields goal 1 and action 0 yields neighbor 50000 under maxMemWords = 500n.
  const attackC2Prog = buildUnboundedReverseActionLazyBfs(false)
  const attackC2Env: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: (s: bigint) => s === 1n,
    numActions: () => 2n,
    numStates: () => 8n,
    step: (s: bigint, a: bigint) => {
      if (s === 0n && a === 1n) {
        return 1n
      }
      if (s === 0n && a === 0n) {
        return 50_000n
      }
      return -1n
    },
  })
  const c2Before = executeVmProgram(attackC2Prog, attackC2Env, tightMemBudget)
  assert.equal(c2Before.haltReason, 'halted', 'Attack C2 baseline must halt before popping 50000')
  assert.equal(c2Before.exitCode, 0n)
  assert.deepEqual(c2Before.emittedActions, [1n])

  const c2Pass4 = applyReflectivePass(attackC2Prog, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    countLoadMem(c2Pass4.program),
    countLoadMem(attackC2Prog),
    'Attack C2 (completely unbounded) must NOT splice any LOAD_MEM visited guard',
  )
  assert.equal(c2Pass4.changed, false, 'Attack C2 unprovably disjoint layout must remain unchanged')
  const c2After = executeVmProgram(c2Pass4.program, attackC2Env, tightMemBudget)
  assert.equal(c2After.haltReason, 'halted', 'Attack C2 after Pass 4 must halt with zero OOM crash')
  assert.equal(c2After.exitCode, 0n)
  assert.deepEqual(c2After.emittedActions, [1n])
  passed += 1

  // Attack B: aliased-register unmarking (marks visited[cur] = 1 via r12, clears visited[1] = 0
  // via aliased register r11). Pass 4 must NOT splice visited[next] and must preserve exitCode = 1n.
  const attackBEnv: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: () => false,
    numActions: () => 2n,
    numStates: () => 8n,
    step: (s: bigint, a: bigint) => {
      if (s === 0n && a === 0n) {
        return 1n
      }
      if (s === 0n && a === 1n) {
        return 2n
      }
      if (s === 2n && a === 0n) {
        return 1n
      }
      return -1n
    },
  })
  const attackBProg = buildAliasedUnmarkingLazyBfs(false)
  const bBefore = executeVmProgram(attackBProg, attackBEnv, makeBaseBudget())
  assert.equal(bBefore.haltReason, 'halted')
  assert.equal(
    bBefore.exitCode,
    1n,
    'Attack B baseline must visit state 1 twice after r11 unmarks visited[1] = 0 -> exitCode = 1n',
  )

  const bPass4 = applyReflectivePass(attackBProg, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    countLoadMem(bPass4.program),
    countLoadMem(attackBProg),
    'Attack B (aliased r11 unmark) must NOT splice any LOAD_MEM visited guard',
  )
  assert.equal(
    bPass4.summary.includes('visited[next]'),
    false,
    `Attack B must abort visited[next] splicing; got: ${bPass4.summary}`,
  )
  assert.equal(bPass4.changed, false, 'Attack B non-monotonic loop must fail closed unchanged')
  const bAfter = executeVmProgram(bPass4.program, attackBEnv, makeBaseBudget())
  assert.equal(bAfter.haltReason, 'halted')
  assert.equal(
    bAfter.exitCode,
    1n,
    'Attack B after Pass 4 must preserve exact exitCode = 1n (state 1 still visited twice)',
  )
  passed += 1

  // Attack D: transitive CALL inside outerLoop.body executing STORE_MEM to unmark visited[1] = 0.
  const attackDProg = buildAliasedUnmarkingLazyBfs(true)
  const dBefore = executeVmProgram(attackDProg, attackBEnv, makeBaseBudget())
  assert.equal(dBefore.haltReason, 'halted')
  assert.equal(dBefore.exitCode, 1n)

  const dPass4 = applyReflectivePass(attackDProg, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    dPass4.changed,
    false,
    'Attack D (transitive STORE_MEM CALL inside outerLoop.body) must fail closed unchanged',
  )
  const dAfter = executeVmProgram(dPass4.program, attackBEnv, makeBaseBudget())
  assert.equal(dAfter.haltReason, 'halted')
  assert.equal(dAfter.exitCode, 1n)
  passed += 1

  // Attack E: huge 128-bit neighbor next = (1n << 127n) - 1n on bounded reverse-action BFS
  // verifies pre-MUL state-index bound check prevents arithmetic_overflow when visited[next] IS spliced.
  const revBfsBounded = buildCustomReverseActionLazyBfs()
  const hugeNextEnv: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: (s: bigint) => s === 1n,
    numActions: () => 2n,
    numStates: () => 8n,
    step: (s: bigint, a: bigint) => {
      if (s === 0n && a === 1n) {
        return 1n
      }
      if (s === 0n && a === 0n) {
        return (1n << 127n) - 1n
      }
      return -1n
    },
  })
  const eBefore = executeVmProgram(revBfsBounded, hugeNextEnv, makeBaseBudget())
  assert.equal(eBefore.haltReason, 'halted')
  assert.equal(eBefore.exitCode, 0n)
  assert.deepEqual(eBefore.emittedActions, [1n])

  const ePass4 = applyReflectivePass(revBfsBounded, 'inject_self_loop_and_visited_early_prune')
  assert.equal(ePass4.changed, true)
  assert.ok(ePass4.summary.includes('visited[next]'))
  const eAfter = executeVmProgram(ePass4.program, hugeNextEnv, makeBaseBudget())
  assert.equal(
    eAfter.haltReason,
    'halted',
    'Attack E pre-MUL index bound must prevent arithmetic_overflow on next = 2^127 - 1',
  )
  assert.equal(eAfter.exitCode, 0n)
  assert.deepEqual(eAfter.emittedActions, [1n])
  passed += 1

  // Attack 5A: non-dominant markPc bypassed via a post-inner_loop trampoline inside outerLoop.body.
  // First pop has parent=-1 and jumps over markPc via trampoline_bypass_mark -> pre_inner into
  // inner_loop (keeping inner_loop single-entry and outerLoop.body inclusive of trampoline).
  // True CFG dominance BFS must detect innerLoop.header is reachable without markPc and fail closed.
  const asm5A = new VmAssembler()
  asm5A
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .syscall('SYS_NUM_STATES', 7)
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7)
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    .loadConst(2, 0n)
    .storeMem(8, 0)
    .add(14, 8, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15)
    .add(14, 14, 9)
    .storeMem(14, 15)
    .loadConst(3, 1n)
    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14) // cur
    .add(14, 14, 9)
    .loadMem(10, 14) // parent (-1 on initial pop, 0 on re-enqueued pop)
    .add(14, 14, 9)
    .loadMem(11, 14)
    .add(2, 2, 9)
    .loadConst(15, -1n)
    .cmpEq(14, 10, 15)
    .jnz(14, 'trampoline_bypass_mark') // target > innerLoop.latch, inside outerLoop.body!
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9) // markPc (NOT dominant over inner_loop!)
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .syscall('SYS_IS_GOAL', 14, 4)
    .jnz(14, 'goal_found')
    .label('pre_inner')
    .loadConst(5, 0n)
    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(3, 3, 9)
    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')
    .label('trampoline_bypass_mark')
    .jmp('pre_inner')
    .label('goal_found')
    .loadConst(14, 0n)
    .halt(14)
    .label('search_failed')
    .loadConst(14, 1n)
    .halt(14)
  const prog5A = asm5A.build('attack_5a_trampoline_bypass_mark')
  const env5A: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: (s: bigint) => s === 0n,
    numActions: () => 1n,
    numStates: () => 8n,
    step: () => 0n,
  })
  const exec5ABefore = executeVmProgram(prog5A, env5A, makeBaseBudget())
  assert.equal(exec5ABefore.haltReason, 'halted')
  assert.equal(exec5ABefore.exitCode, 0n, 'Attack 5A baseline must reach goal_found on 2nd pop')
  const pass4_5A = applyReflectivePass(prog5A, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_5A.changed,
    false,
    'Attack 5A (non-dominant markPc via post-inner trampoline) must fail closed unchanged',
  )
  const exec5AAfter = executeVmProgram(pass4_5A.program, env5A, makeBaseBudget())
  assert.equal(exec5AAfter.haltReason, 'halted')
  assert.equal(exec5AAfter.exitCode, 0n, 'Attack 5A after Pass 4 must preserve exitCode = 0n')
  passed += 1

  // Attack 5B: observable pre-checkPc preamble side effect (pop counter in r0 returned at search_failed).
  // Skipping the redundant self-loop enqueue would change popCount from 2n to 1n.
  const asm5B = new VmAssembler()
  asm5B
    .syscall('SYS_START_STATE', 14)
    .syscall('SYS_NUM_ACTIONS', 1)
    .syscall('SYS_NUM_STATES', 7)
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7)
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    .loadConst(2, 0n)
    .loadConst(0, 0n) // r0 = popCount (observable at search_failed!)
    .storeMem(8, 14)
    .add(14, 8, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15)
    .add(14, 14, 9)
    .storeMem(14, 15)
    .loadConst(3, 1n)
    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .add(0, 0, 9) // popCount += 1 before checkPc!
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14)
    .add(14, 14, 9)
    .loadMem(10, 14)
    .add(14, 14, 9)
    .loadMem(11, 14)
    .add(2, 2, 9)
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9)
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .loadConst(5, 0n)
    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(3, 3, 9)
    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')
    .label('search_failed')
    .halt(0) // exitCode = popCount
  const prog5B = asm5B.build('attack_5b_preamble_pop_counter')
  const env5B: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: () => false,
    numActions: () => 1n,
    numStates: () => 8n,
    step: () => 0n,
  })
  const exec5BBefore = executeVmProgram(prog5B, env5B, makeBaseBudget())
  assert.equal(exec5BBefore.haltReason, 'halted')
  assert.equal(exec5BBefore.exitCode, 2n, 'Attack 5B baseline must count 2 queue pops -> exitCode = 2n')
  const pass4_5B = applyReflectivePass(prog5B, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_5B.changed,
    false,
    'Attack 5B (observable preamble pop counter live at exit) must fail closed unchanged',
  )
  const exec5BAfter = executeVmProgram(pass4_5B.program, env5B, makeBaseBudget())
  assert.equal(exec5BAfter.haltReason, 'halted')
  assert.equal(exec5BAfter.exitCode, 2n, 'Attack 5B after Pass 4 must preserve exact exitCode = 2n')
  passed += 1

  // Attack 5C: post-splicePc mutation of nextReg (`add(6, 6, 9)`) before firstStoreAfterStep.
  // SYS_STEP returns 0 (== cur), then post-splicePc remaps nextReg to 1 (the goal state!).
  const asm5C = new VmAssembler()
  asm5C
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .syscall('SYS_NUM_STATES', 7)
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7)
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    .loadConst(2, 0n)
    .storeMem(8, 0)
    .add(14, 8, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15)
    .add(14, 14, 9)
    .storeMem(14, 15)
    .loadConst(3, 1n)
    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14)
    .add(14, 14, 9)
    .loadMem(10, 14)
    .add(14, 14, 9)
    .loadMem(11, 14)
    .add(2, 2, 9)
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9)
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .syscall('SYS_IS_GOAL', 14, 4)
    .jnz(14, 'goal_found')
    .loadConst(5, 0n)
    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .add(6, 6, 9) // Mutates nextReg AFTER splicePc, BEFORE firstStoreAfterStep!
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(3, 3, 9)
    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')
    .label('goal_found')
    .loadConst(14, 0n)
    .syscall('SYS_EMIT_ACTION', 15, 14)
    .halt(14)
    .label('search_failed')
    .loadConst(14, 1n)
    .halt(14)
  const prog5C = asm5C.build('attack_5c_post_splice_next_mutate')
  const env5C: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: (s: bigint) => s === 1n,
    numActions: () => 1n,
    numStates: () => 8n,
    step: () => 0n,
  })
  const exec5CBefore = executeVmProgram(prog5C, env5C, makeBaseBudget())
  assert.equal(exec5CBefore.haltReason, 'halted')
  assert.equal(exec5CBefore.exitCode, 0n)
  assert.deepEqual(exec5CBefore.emittedActions, [0n])
  const pass4_5C = applyReflectivePass(prog5C, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_5C.changed,
    false,
    'Attack 5C (post-splicePc modification of nextReg before STORE_MEM) must fail closed unchanged',
  )
  const exec5CAfter = executeVmProgram(pass4_5C.program, env5C, makeBaseBudget())
  assert.equal(exec5CAfter.haltReason, 'halted')
  assert.equal(exec5CAfter.exitCode, 0n)
  assert.deepEqual(exec5CAfter.emittedActions, [0n])
  passed += 1

  // Attack 5E: curReg modified between MUL and ADD (`mul(12, 4, 15); add(4, 4, 9); add(12, 12, 7)`).
  // Marks visited[cur_old] while SYS_STEP expands cur_new = cur_old + 1; splicing next == cur_new
  // would wrongly drop state 1 and prevent reaching goal state 2.
  const asm5E = new VmAssembler()
  asm5E
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .syscall('SYS_NUM_STATES', 7)
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7)
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    .loadConst(2, 0n)
    .storeMem(8, 0)
    .add(14, 8, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15)
    .add(14, 14, 9)
    .storeMem(14, 15)
    .loadConst(3, 1n)
    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14)
    .add(14, 14, 9)
    .loadMem(10, 14)
    .add(14, 14, 9)
    .loadMem(11, 14)
    .add(2, 2, 9)
    .loadConst(15, 4n)
    .mul(12, 4, 15) // uses cur_old
    .add(4, 4, 9) // MUTATES curReg BETWEEN MUL AND ADD!
    .add(12, 12, 7) // r12 = STATE_BASE + cur_old * 4 (stale relative to cur_new!)
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9)
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .syscall('SYS_IS_GOAL', 14, 4)
    .jnz(14, 'goal_found')
    .loadConst(5, 0n)
    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(3, 3, 9)
    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')
    .label('goal_found')
    .loadConst(14, 0n)
    .halt(14)
    .label('search_failed')
    .loadConst(14, 1n)
    .halt(14)
  const prog5E = asm5E.build('attack_5e_cur_mutated_between_mul_and_add')
  const env5E: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: (s: bigint) => s === 2n,
    numActions: () => 1n,
    numStates: () => 8n,
    step: (s: bigint) => (s === 1n ? 1n : -1n),
  })
  const exec5EBefore = executeVmProgram(prog5E, env5E, makeBaseBudget())
  assert.equal(exec5EBefore.haltReason, 'halted')
  assert.equal(exec5EBefore.exitCode, 0n, 'Attack 5E baseline must reach goal state 2 -> exitCode = 0n')
  const pass4_5E = applyReflectivePass(prog5E, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_5E.changed,
    false,
    'Attack 5E (curReg modified between MUL and ADD) must fail closed unchanged',
  )
  const exec5EAfter = executeVmProgram(pass4_5E.program, env5E, makeBaseBudget())
  assert.equal(exec5EAfter.haltReason, 'halted')
  assert.equal(exec5EAfter.exitCode, 0n, 'Attack 5E after Pass 4 must preserve exact exitCode = 0n')
  passed += 1

  // Attack 6A: preamble fallthrough exit out of outerLoop.body (JZ taken stays inside outerLoop.body,
  // fallthrough exits directly into early_exit_halt_one with exitCode = 1n on the 2nd pop).
  const asm6A = new VmAssembler()
  asm6A
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .syscall('SYS_NUM_STATES', 7)
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7)
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    .loadConst(2, 0n)
    .storeMem(8, 0)
    .add(14, 8, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15)
    .add(14, 14, 9)
    .storeMem(14, 15)
    .loadConst(3, 1n)
    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14)
    .add(14, 14, 9)
    .loadMem(10, 14) // parent (-1 on 1st pop, 0 on 2nd self-loop pop)
    .add(14, 14, 9)
    .loadMem(11, 14)
    .add(2, 2, 9)
    .jmp('preamble_tail_check')
    .label('resume_preamble')
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9)
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .loadConst(5, 0n)
    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(3, 3, 9)
    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')
    .label('preamble_tail_check')
    .cmpEq(14, 10, 0) // true (1) on 2nd self-loop pop -> JZ not taken -> FALLTHROUGH exit!
    .jz(14, 'resume_preamble')
    .label('early_exit_halt_one')
    .loadConst(14, 1n)
    .halt(14)
    .label('search_failed')
    .loadConst(14, 0n)
    .halt(14)
  const prog6A = asm6A.build('attack_6a_preamble_fallthrough_exit')
  const env6A: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: () => false,
    numActions: () => 1n,
    numStates: () => 8n,
    step: () => 0n,
  })
  const exec6ABefore = executeVmProgram(prog6A, env6A, makeBaseBudget())
  assert.equal(exec6ABefore.haltReason, 'halted')
  assert.equal(exec6ABefore.exitCode, 1n, 'Attack 6A baseline must take fallthrough exit -> exitCode = 1n')
  const pass4_6A = applyReflectivePass(prog6A, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_6A.changed,
    false,
    'Attack 6A (preamble fallthrough exit out of outerLoop.body) must fail closed unchanged',
  )
  const exec6AAfter = executeVmProgram(pass4_6A.program, env6A, makeBaseBudget())
  assert.equal(exec6AAfter.haltReason, 'halted')
  assert.equal(exec6AAfter.exitCode, 1n, 'Attack 6A after Pass 4 must preserve exact exitCode = 1n')
  passed += 1

  // Attack 6B: preamble taint copy (`MOV r10, r2`) leaking headReg index into goal_found exitCode.
  // Self-loop action 0 enqueues redundant 0 at slot 1, action 1 enqueues goal 1 at slot 2 -> r10 = 2n.
  const asm6B = new VmAssembler()
  asm6B
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .syscall('SYS_NUM_STATES', 7)
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7)
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    .loadConst(2, 0n)
    .storeMem(8, 0)
    .add(14, 8, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15)
    .add(14, 14, 9)
    .storeMem(14, 15)
    .loadConst(3, 1n)
    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14)
    .mov(10, 2) // Taint copy of headReg (r2) into non-header-live register r10!
    .add(14, 14, 9)
    .add(14, 14, 9)
    .loadMem(11, 14)
    .add(2, 2, 9)
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9)
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .syscall('SYS_IS_GOAL', 14, 4)
    .jnz(14, 'goal_found')
    .loadConst(5, 0n)
    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(3, 3, 9)
    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')
    .label('goal_found')
    .halt(10) // returns copied headReg index (2n vs 1n if self-loop pruned)
    .label('search_failed')
    .loadConst(14, 0n)
    .halt(14)
  const prog6B = asm6B.build('attack_6b_preamble_head_taint_copy')
  const env6B: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: (s: bigint) => s === 1n,
    numActions: () => 2n,
    numStates: () => 8n,
    step: (s: bigint, a: bigint) => (s === 0n ? (a === 0n ? 0n : 1n) : -1n),
  })
  const exec6BBefore = executeVmProgram(prog6B, env6B, makeBaseBudget())
  assert.equal(exec6BBefore.haltReason, 'halted')
  assert.equal(exec6BBefore.exitCode, 2n, 'Attack 6B baseline must observe headReg copy = 2n at goal_found')
  const pass4_6B = applyReflectivePass(prog6B, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_6B.changed,
    false,
    'Attack 6B (preamble MOV r10, r2 headReg taint copy) must fail closed unchanged',
  )
  const exec6BAfter = executeVmProgram(pass4_6B.program, env6B, makeBaseBudget())
  assert.equal(exec6BAfter.haltReason, 'halted')
  assert.equal(exec6BAfter.exitCode, 2n, 'Attack 6B after Pass 4 must preserve exact exitCode = 2n')
  passed += 1

  // Attack 6C: post-exit queue memory read (`LOAD_MEM [QUEUE_BASE + 3]` at search_failed).
  // Original writes state 1 into QUEUE_BASE + 3 on self-loop enqueue -> exitCode = 1n (0n if pruned).
  const asm6C = new VmAssembler()
  asm6C
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .syscall('SYS_NUM_STATES', 7)
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7)
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    .loadConst(2, 0n)
    .storeMem(8, 0)
    .add(14, 8, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15)
    .add(14, 14, 9)
    .storeMem(14, 15)
    .loadConst(3, 1n)
    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14)
    .add(14, 14, 9)
    .loadMem(10, 14)
    .add(14, 14, 9)
    .loadMem(11, 14)
    .add(2, 2, 9)
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9)
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .loadConst(5, 0n)
    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(3, 3, 9)
    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')
    .label('search_failed')
    .loadConst(15, 3n)
    .add(14, 8, 15) // QUEUE_BASE + 3 (reads 2nd queue slot!)
    .loadMem(14, 14)
    .halt(14)
  const prog6C = asm6C.build('attack_6c_exit_reads_queue_memory')
  const env6C: VmHostEnv = Object.freeze({
    startState: () => 1n,
    isGoal: () => false,
    numActions: () => 1n,
    numStates: () => 8n,
    step: () => 1n,
  })
  const exec6CBefore = executeVmProgram(prog6C, env6C, makeBaseBudget())
  assert.equal(exec6CBefore.haltReason, 'halted')
  assert.equal(exec6CBefore.exitCode, 1n, 'Attack 6C baseline must read 1n from QUEUE_BASE + 3')
  const pass4_6C = applyReflectivePass(prog6C, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_6C.changed,
    false,
    'Attack 6C (post-exit LOAD_MEM reading queue memory >= qBaseReg) must fail closed unchanged',
  )
  const exec6CAfter = executeVmProgram(pass4_6C.program, env6C, makeBaseBudget())
  assert.equal(exec6CAfter.haltReason, 'halted')
  assert.equal(exec6CAfter.exitCode, 1n, 'Attack 6C after Pass 4 must preserve exact exitCode = 1n')
  passed += 1

  // Attack 6D: duplicate slot-0 overwrite in enqueue block (stores next=0 at offset 0, then overwrites
  // offset 0 with 1n = goal state before advancing tailReg).
  const asm6D = new VmAssembler()
  asm6D
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .syscall('SYS_NUM_STATES', 7)
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7)
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    .loadConst(2, 0n)
    .storeMem(8, 0)
    .add(14, 8, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15)
    .add(14, 14, 9)
    .storeMem(14, 15)
    .loadConst(3, 1n)
    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14)
    .add(14, 14, 9)
    .loadMem(10, 14)
    .add(14, 14, 9)
    .loadMem(11, 14)
    .add(2, 2, 9)
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9)
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .syscall('SYS_IS_GOAL', 14, 4)
    .jnz(14, 'goal_found')
    .loadConst(5, 0n)
    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6) // offset 0 = nextReg (0)
    .storeMem(14, 9) // DUPLICATE offset 0 overwrite with 1n (goal state)!
    .add(14, 14, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(3, 3, 9)
    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')
    .label('goal_found')
    .loadConst(14, 0n)
    .halt(14)
    .label('search_failed')
    .loadConst(14, 1n)
    .halt(14)
  const prog6D = asm6D.build('attack_6d_enqueue_duplicate_slot0_overwrite')
  const env6D: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: (s: bigint) => s === 1n,
    numActions: () => 1n,
    numStates: () => 8n,
    step: () => 0n,
  })
  const exec6DBefore = executeVmProgram(prog6D, env6D, makeBaseBudget())
  assert.equal(exec6DBefore.haltReason, 'halted')
  assert.equal(exec6DBefore.exitCode, 0n, 'Attack 6D baseline must reach goal 1 via duplicate slot-0 write')
  const pass4_6D = applyReflectivePass(prog6D, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_6D.changed,
    false,
    'Attack 6D (duplicate queue slot-0 overwrite in enqueue) must fail closed unchanged',
  )
  const exec6DAfter = executeVmProgram(pass4_6D.program, env6D, makeBaseBudget())
  assert.equal(exec6DAfter.haltReason, 'halted')
  assert.equal(exec6DAfter.exitCode, 0n, 'Attack 6D after Pass 4 must preserve exact exitCode = 0n')
  passed += 1

  // Attack 6E: enqueue block writes to cur_aux state-table slot (r12 + 3) outside the queue!
  // search_failed reads STATE_BASE + start * 4 + 3 (< qBaseReg) -> 1n if enqueued, 0n if pruned.
  const asm6E = new VmAssembler()
  asm6E
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .syscall('SYS_NUM_STATES', 7)
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7)
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    .loadConst(2, 0n)
    .storeMem(8, 0)
    .add(14, 8, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15)
    .add(14, 14, 9)
    .storeMem(14, 15)
    .loadConst(3, 1n)
    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14)
    .add(14, 14, 9)
    .loadMem(10, 14)
    .add(14, 14, 9)
    .loadMem(11, 14)
    .add(2, 2, 9)
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9)
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .loadConst(5, 0n)
    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    // Side-effect store into state-table auxiliary slot cur_aux (r12 + 3) inside enqueue block!
    .add(14, 12, 13)
    .storeMem(14, 9)
    .add(3, 3, 9)
    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')
    .label('search_failed')
    .loadConst(15, 4n)
    .mul(14, 0, 15)
    .add(14, 14, 7)
    .add(14, 14, 13) // STATE_BASE + start * 4 + 3
    .loadMem(14, 14)
    .halt(14)
  const prog6E = asm6E.build('attack_6e_enqueue_writes_cur_aux')
  const env6E: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: () => false,
    numActions: () => 1n,
    numStates: () => 8n,
    step: () => 0n,
  })
  const exec6EBefore = executeVmProgram(prog6E, env6E, makeBaseBudget())
  assert.equal(exec6EBefore.haltReason, 'halted')
  assert.equal(exec6EBefore.exitCode, 1n, 'Attack 6E baseline must observe aux slot write = 1n')
  const pass4_6E = applyReflectivePass(prog6E, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_6E.changed,
    false,
    'Attack 6E (enqueue block writing cur_aux state-table slot) must fail closed unchanged',
  )
  const exec6EAfter = executeVmProgram(pass4_6E.program, env6E, makeBaseBudget())
  assert.equal(exec6EAfter.haltReason, 'halted')
  assert.equal(exec6EAfter.exitCode, 1n, 'Attack 6E after Pass 4 must preserve exact exitCode = 1n')
  passed += 1

  // Attack 6F: enqueue stores tainted tailReg (r3) into queue payload slot +1, later returned at goal_found.
  const asm6F = new VmAssembler()
  asm6F
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .syscall('SYS_NUM_STATES', 7)
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7)
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    .loadConst(2, 0n)
    .storeMem(8, 0)
    .add(14, 8, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15)
    .add(14, 14, 9)
    .storeMem(14, 15)
    .loadConst(3, 1n)
    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14)
    .add(14, 14, 9)
    .loadMem(10, 14) // pops stored tailReg value into r10!
    .add(14, 14, 9)
    .loadMem(11, 14)
    .add(2, 2, 9)
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9)
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .syscall('SYS_IS_GOAL', 14, 4)
    .jnz(14, 'goal_found')
    .loadConst(5, 0n)
    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 3) // Stores tainted tailReg (r3) into queue payload slot +1!
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(3, 3, 9)
    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')
    .label('goal_found')
    .halt(10) // returns popped tailReg (2n vs 1n if self-loop pruned)
    .label('search_failed')
    .loadConst(14, 0n)
    .halt(14)
  const prog6F = asm6F.build('attack_6f_enqueue_stores_tail_payload')
  const env6F: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: (s: bigint) => s === 1n,
    numActions: () => 2n,
    numStates: () => 8n,
    step: (s: bigint, a: bigint) => (s === 0n ? (a === 0n ? 0n : 1n) : -1n),
  })
  const exec6FBefore = executeVmProgram(prog6F, env6F, makeBaseBudget())
  assert.equal(exec6FBefore.haltReason, 'halted')
  assert.equal(exec6FBefore.exitCode, 2n, 'Attack 6F baseline must observe stored tailReg = 2n at goal_found')
  const pass4_6F = applyReflectivePass(prog6F, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_6F.changed,
    false,
    'Attack 6F (enqueue storing tainted tailReg into queue payload) must fail closed unchanged',
  )
  const exec6FAfter = executeVmProgram(pass4_6F.program, env6F, makeBaseBudget())
  assert.equal(exec6FAfter.haltReason, 'halted')
  assert.equal(exec6FAfter.exitCode, 2n, 'Attack 6F after Pass 4 must preserve exact exitCode = 2n')
  passed += 1

  // Attack 7A: dequeue reads queue offset +2 that the enqueue block NEVER writes (qStride = 3,
  // enqueue writes only offsets 0 and 1; pre-loop seeds entry 1 offset +2 with 7n and entry 2
  // offset +2 with 9n). Self-loop pruning would shift goal 1 from entry 2 (9n) to entry 1 (7n)!
  const asm7A = new VmAssembler()
  asm7A
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .syscall('SYS_NUM_STATES', 7)
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7)
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    .loadConst(2, 0n)
    .storeMem(8, 0)
    .add(14, 8, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15)
    .add(14, 14, 9)
    .storeMem(14, 15)
    // Seed entry 1 offset +2 (QUEUE_BASE + 5) = 7n and entry 2 offset +2 (QUEUE_BASE + 8) = 9n
    .loadConst(15, 5n)
    .add(14, 8, 15)
    .loadConst(15, 7n)
    .storeMem(14, 15)
    .loadConst(15, 8n)
    .add(14, 8, 15)
    .loadConst(15, 9n)
    .storeMem(14, 15)
    .loadConst(3, 1n)
    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14)
    .add(14, 14, 9)
    .loadMem(10, 14)
    .add(14, 14, 9)
    .loadMem(11, 14) // reads offset +2 which enqueue NEVER writes!
    .add(2, 2, 9)
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9)
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .syscall('SYS_IS_GOAL', 14, 4)
    .jnz(14, 'goal_found')
    .loadConst(5, 0n)
    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6) // offset 0
    .add(14, 14, 9)
    .storeMem(14, 4) // offset 1 (offset 2 intentionally omitted!)
    .add(3, 3, 9)
    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')
    .label('goal_found')
    .halt(11) // returns 9n (from entry 2 offset +2) vs 7n if self-loop pruned
    .label('search_failed')
    .loadConst(14, 0n)
    .halt(14)
  const prog7A = asm7A.build('attack_7a_dequeue_unwritten_queue_offset')
  const env7A: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: (s: bigint) => s === 1n,
    numActions: () => 2n,
    numStates: () => 8n,
    step: (s: bigint, a: bigint) => (s === 0n ? (a === 0n ? 0n : 1n) : -1n),
  })
  const exec7ABefore = executeVmProgram(prog7A, env7A, makeBaseBudget())
  assert.equal(exec7ABefore.haltReason, 'halted')
  assert.equal(exec7ABefore.exitCode, 9n, 'Attack 7A baseline must read pre-seeded 9n from unwritten offset +2')
  const pass4_7A = applyReflectivePass(prog7A, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_7A.changed,
    false,
    'Attack 7A (preamble LOAD_MEM reading queue offset not written by enqueue) must fail closed unchanged',
  )
  const exec7AAfter = executeVmProgram(pass4_7A.program, env7A, makeBaseBudget())
  assert.equal(exec7AAfter.haltReason, 'halted')
  assert.equal(exec7AAfter.exitCode, 9n, 'Attack 7A after Pass 4 must preserve exact exitCode = 9n')
  passed += 1

  // Attack 7B: invalid entry FIFO pointer invariant (`head0 = 1n > tail0 = 0n` with CMP_EQ empty check).
  // Baseline pops entry 1 (state 0, head -> 2), enqueues two self-loops (tail 0 -> 2), then sees
  // head == tail (2 == 2) -> search_failed (1n); pruning self-loops leaves tail = 0 so head != tail
  // pops pre-seeded goal 1 at entry 2 -> exitCode = 0n!
  const asm7B = new VmAssembler()
  asm7B
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .syscall('SYS_NUM_STATES', 7)
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7)
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    // Seed entry 1 (QUEUE_BASE + 3) = startState (0), entry 2 (QUEUE_BASE + 6) = goal (1)
    .add(14, 8, 13)
    .storeMem(14, 0)
    .add(14, 14, 13)
    .storeMem(14, 9)
    .loadConst(2, 1n) // head0 = 1n > tail0 = 0n!
    .loadConst(3, 0n)
    .label('outer_loop')
    .cmpEq(14, 2, 3)
    .jnz(14, 'search_failed')
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14)
    .add(14, 14, 9)
    .loadMem(10, 14)
    .add(14, 14, 9)
    .loadMem(11, 14)
    .add(2, 2, 9)
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9)
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .syscall('SYS_IS_GOAL', 14, 4)
    .jnz(14, 'goal_found')
    .loadConst(5, 0n)
    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(3, 3, 9)
    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')
    .label('goal_found')
    .loadConst(14, 0n)
    .halt(14)
    .label('search_failed')
    .loadConst(14, 1n)
    .halt(14)
  const prog7B = asm7B.build('attack_7b_invalid_entry_head_gt_tail')
  const env7B: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: (s: bigint) => s === 1n,
    numActions: () => 2n,
    numStates: () => 8n,
    step: () => 0n,
  })
  const exec7BBefore = executeVmProgram(prog7B, env7B, makeBaseBudget())
  assert.equal(exec7BBefore.haltReason, 'halted')
  assert.equal(exec7BBefore.exitCode, 1n, 'Attack 7B baseline must exit search_failed = 1n when tail catches head')
  const pass4_7B = applyReflectivePass(prog7B, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_7B.changed,
    false,
    'Attack 7B (head0 > tail0 violating 0 <= head0 <= tail0 invariant) must fail closed unchanged',
  )
  const exec7BAfter = executeVmProgram(pass4_7B.program, env7B, makeBaseBudget())
  assert.equal(exec7BAfter.haltReason, 'halted')
  assert.equal(exec7BAfter.exitCode, 1n, 'Attack 7B after Pass 4 must preserve exact exitCode = 1n')
  passed += 1

  // Attack 7C: conditional pre-loop STORE_MEM [QUEUE_BASE], startReg skipped when startState != 0n,
  // leaving [QUEUE_BASE] = 0n with pre-loop parent = 9n so post-exit backtrack loop `bt` walks
  // 1 -> 0 -> 9 -> mem[45] (reading queue memory at QUEUE_BASE + 5 = 2n == startState!).
  // Pruning the reverse-order self-loop (act = 2) removes mem[45] = 2n and turns bt into a cycle!
  const asm7C = new VmAssembler()
  asm7C
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .syscall('SYS_NUM_STATES', 7)
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7) // r8 = QUEUE_BASE = 40 (when N = 8)
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    .loadConst(2, 0n)
    // Only store startState into [QUEUE_BASE] if startState == 0n!
    .cmpEq(14, 0, 2)
    .jz(14, 'skip_start_store')
    .storeMem(8, 0)
    .label('skip_start_store')
    .add(14, 8, 9)
    .loadConst(15, 9n) // parent[entry 0] = 9n (out-of-range pointer into queue memory!)
    .storeMem(14, 15)
    .add(14, 14, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15)
    .loadConst(3, 1n)
    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14)
    .add(14, 14, 9)
    .loadMem(10, 14)
    .add(14, 14, 9)
    .loadMem(11, 14)
    .add(2, 2, 9)
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9)
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .syscall('SYS_IS_GOAL', 14, 4)
    .jnz(14, 'goal_found')
    .sub(5, 1, 9) // reverse action order: act = 2, 1, 0
    .label('inner_loop')
    .loadConst(14, 0n)
    .cmpLt(14, 5, 14)
    .jnz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(3, 3, 9)
    .label('next_action')
    .sub(5, 5, 9)
    .jmp('inner_loop')
    .label('goal_found')
    .loadConst(12, 0n)
    .mov(10, 4)
    .label('bt')
    .cmpEq(14, 10, 0)
    .jnz(14, 'fw')
    .loadConst(15, 4n)
    .mul(14, 10, 15)
    .add(14, 14, 7)
    .add(11, 14, 9)
    .loadMem(14, 11)
    .add(11, 11, 9)
    .loadMem(15, 11)
    .storeMem(12, 15)
    .add(12, 12, 9)
    .mov(10, 14)
    .jmp('bt')
    .label('fw')
    .jz(12, 'exit_ok')
    .sub(12, 12, 9)
    .loadMem(14, 12)
    .syscall('SYS_EMIT_ACTION', 15, 14)
    .jmp('fw')
    .label('exit_ok')
    .loadConst(14, 0n)
    .halt(14)
    .label('search_failed')
    .loadConst(14, 1n)
    .halt(14)
  const prog7C = asm7C.build('attack_7c_conditional_preloop_start_store')
  const env7C: VmHostEnv = Object.freeze({
    startState: () => 2n,
    isGoal: (s: bigint) => s === 1n,
    numActions: () => 3n,
    numStates: () => 8n,
    step: (s: bigint, a: bigint) => {
      if (s === 0n && a === 2n) {
        return 0n
      }
      if (s === 0n && a === 1n) {
        return 1n
      }
      return -1n
    },
  })
  const exec7CBefore = executeVmProgram(prog7C, env7C, makeBaseBudget())
  assert.equal(exec7CBefore.haltReason, 'halted')
  assert.equal(exec7CBefore.exitCode, 0n)
  assert.deepEqual(
    exec7CBefore.emittedActions,
    [1n, -1n, 1n],
    'Attack 7C baseline must halt via queue-memory parent walk [1, -1, 1]',
  )
  const pass4_7C = applyReflectivePass(prog7C, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_7C.changed,
    false,
    'Attack 7C (non-must-executed pre-loop STORE_MEM [qBase], startReg) must fail closed unchanged',
  )
  const exec7CAfter = executeVmProgram(pass4_7C.program, env7C, makeBaseBudget())
  assert.equal(exec7CAfter.haltReason, 'halted')
  assert.deepEqual(exec7CAfter.emittedActions, [1n, -1n, 1n])
  passed += 1

  // Attack 7D: misaligned constant STATE_TABLE (`STATE_BASE = 11n`, `stride = 4n`, `QUEUE_BASE = 17n`,
  // `(17 - 11) % 4 = 2 != 0`) with ZERO LOAD_MEM outside preamblePcs!
  // start = 1 has r12 = 15 < 17, so post-inner aux store `[r12 + 3]` writes to address 18 = QUEUE_BASE + 1,
  // turning self-loop entry 1 into goal state 0n (r12 = 11 < 17)! Pruning self-loop -> exitCode = 1n vs 0n.
  const asm7D = new VmAssembler()
  asm7D
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .loadConst(7, 11n) // STATE_BASE = 11n
    .loadConst(8, 17n) // QUEUE_BASE = 17n (misaligned mod 4: (17 - 11) % 4 = 2!)
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    .loadConst(2, 0n)
    .storeMem(8, 0)
    .loadConst(3, 1n)
    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .add(14, 8, 2) // qStride = 1
    .loadMem(4, 14)
    .add(2, 2, 9)
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7) // r12 = 11 + cur * 4 (15 for cur=1, 11 for cur=0)
    .cmpLt(14, 12, 8) // both cur=1 (15 < 17) and cur=0 (11 < 17) pass!
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9)
    .syscall('SYS_IS_GOAL', 14, 4)
    .jnz(14, 'goal_found')
    .loadConst(5, 0n)
    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'after_inner')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .add(14, 8, 3) // QUEUE_BASE + tail
    .storeMem(14, 6)
    .add(3, 3, 9)
    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')
    .label('after_inner')
    // Auxiliary store to r12 + 3 = 18 = QUEUE_BASE + 1 overwrites entry 1 with goal state 0n!
    .add(14, 12, 13)
    .loadConst(15, 0n)
    .storeMem(14, 15)
    .jmp('outer_loop')
    .label('goal_found')
    .loadConst(14, 0n)
    .halt(14)
    .label('search_failed')
    .loadConst(14, 1n)
    .halt(14)
  const prog7D = asm7D.build('attack_7d_misaligned_state_table_clobbers_queue')
  const env7D: VmHostEnv = Object.freeze({
    startState: () => 1n,
    isGoal: (s: bigint) => s === 0n,
    numActions: () => 1n,
    numStates: () => 8n,
    step: () => 1n,
  })
  const exec7DBefore = executeVmProgram(prog7D, env7D, makeBaseBudget())
  assert.equal(exec7DBefore.haltReason, 'halted')
  assert.equal(
    exec7DBefore.exitCode,
    0n,
    'Attack 7D baseline must reach goal 0n via misaligned r12+3 clobbering QUEUE_BASE+1',
  )
  const pass4_7D = applyReflectivePass(prog7D, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_7D.changed,
    false,
    'Attack 7D (misaligned STATE_TABLE with zero post-exit LOAD_MEM) must fail closed unchanged',
  )
  const exec7DAfter = executeVmProgram(pass4_7D.program, env7D, makeBaseBudget())
  assert.equal(exec7DAfter.haltReason, 'halted')
  assert.equal(exec7DAfter.exitCode, 0n, 'Attack 7D after Pass 4 must preserve exact exitCode = 0n')
  passed += 1

  // Attack 7E: intra-preamble CFG cycle inside preamblePcs \ {outerLoop.header} using only
  // untainted CMP_EQ + JNZ (zero ADD/SUB/MUL), which diverges when popped parent == 0n (the
  // self-loop pop) while falling through cleanly on entry 0 (parent == -1n)!
  const asm7E = new VmAssembler()
  asm7E
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .syscall('SYS_NUM_STATES', 7)
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7)
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    .loadConst(2, 0n)
    .storeMem(8, 0)
    .add(14, 8, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15)
    .add(14, 14, 9)
    .storeMem(14, 15)
    .loadConst(3, 1n)
    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14)
    .add(14, 14, 9)
    .loadMem(10, 14) // parent (-1 on entry 0, 0 on self-loop entry 1)
    .add(14, 14, 9)
    .loadMem(11, 14)
    .add(2, 2, 9)
    .label('preamble_spin')
    .cmpEq(14, 10, 0) // true (1) on self-loop pop -> infinite intra-preamble cycle!
    .jnz(14, 'preamble_spin')
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9)
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .loadConst(5, 0n)
    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(3, 3, 9)
    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')
    .label('search_failed')
    .loadConst(14, 1n)
    .halt(14)
  const prog7E = asm7E.build('attack_7e_cyclic_preamble_loop')
  const env7E: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: () => false,
    numActions: () => 1n,
    numStates: () => 8n,
    step: () => 0n,
  })
  const smallStepBudget = makeBaseBudget({ maxInstructions: 400n })
  const exec7EBefore = executeVmProgram(prog7E, env7E, smallStepBudget)
  assert.equal(
    exec7EBefore.haltReason,
    'out_of_instructions',
    'Attack 7E baseline must spin in intra-preamble cycle on self-loop pop',
  )
  const pass4_7E = applyReflectivePass(prog7E, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_7E.changed,
    false,
    'Attack 7E (intra-preamble CFG cycle inside preamblePcs) must fail closed unchanged',
  )
  const exec7EAfter = executeVmProgram(pass4_7E.program, env7E, smallStepBudget)
  assert.equal(exec7EAfter.haltReason, 'out_of_instructions')
  passed += 1

  // Attack 7F: `parentStorePc` (`STORE_MEM [r12 + 1], r10`) is placed AFTER `SYS_IS_GOAL; JNZ goal_found`
  // so `markPc` dominates `goal_found` while `parentStorePc` does NOT dominate `goal_found`.
  // At `goal_found`, `bt` relies on `parentProvenFromVisited` to bound cursor < STATE_BASE.
  const asm7F = new VmAssembler()
  asm7F
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .syscall('SYS_NUM_STATES', 7)
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7)
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    .loadConst(2, 0n)
    .storeMem(8, 0)
    .add(14, 8, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15)
    .add(14, 14, 9)
    .storeMem(14, 15)
    .loadConst(3, 1n)
    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14)
    .add(14, 14, 9)
    .loadMem(10, 14)
    .add(14, 14, 9)
    .loadMem(11, 14)
    .add(2, 2, 9)
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9) // markPc
    .syscall('SYS_IS_GOAL', 14, 4) // goal exit BEFORE parent[cur] is stored!
    .jnz(14, 'goal_found')
    .add(14, 12, 9)
    .storeMem(14, 10) // parentStorePc does NOT dominate goal_found!
    .add(14, 14, 9)
    .storeMem(14, 11)
    .loadConst(5, 0n)
    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(3, 3, 9)
    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')
    .label('goal_found')
    .loadConst(12, 0n)
    .mov(10, 4)
    .label('bt')
    .cmpEq(14, 10, 0)
    .jnz(14, 'fw')
    .loadConst(15, 4n)
    .mul(14, 10, 15)
    .add(14, 14, 7)
    .add(11, 14, 9)
    .loadMem(14, 11)
    .add(11, 11, 9)
    .loadMem(15, 11)
    .storeMem(12, 15)
    .add(12, 12, 9)
    .mov(10, 14)
    .jmp('bt')
    .label('fw')
    .jz(12, 'exit_ok')
    .sub(12, 12, 9)
    .loadMem(14, 12)
    .syscall('SYS_EMIT_ACTION', 15, 14)
    .jmp('fw')
    .label('exit_ok')
    .loadConst(14, 0n)
    .halt(14)
    .label('search_failed')
    .loadConst(14, 1n)
    .halt(14)
  const prog7F = asm7F.build('attack_7f_parent_store_not_dominating_goal_exit')
  const env7F: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: (s: bigint) => s === 1n,
    numActions: () => 2n,
    numStates: () => 8n,
    step: (s: bigint, a: bigint) => (s === 0n ? (a === 0n ? 0n : 1n) : -1n),
  })
  const exec7FBefore = executeVmProgram(prog7F, env7F, makeBaseBudget())
  assert.equal(exec7FBefore.haltReason, 'halted')
  assert.equal(exec7FBefore.exitCode, 0n)
  const pass4_7F = applyReflectivePass(prog7F, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_7F.changed,
    false,
    'Attack 7F (parentStorePc not dominating goal_found exit for bt loop) must fail closed unchanged',
  )
  const exec7FAfter = executeVmProgram(pass4_7F.program, env7F, makeBaseBudget())
  assert.equal(exec7FAfter.haltReason, 'halted')
  assert.equal(exec7FAfter.exitCode, 0n)
  passed += 1

  // Attack 7G: dequeue LOAD_MEM executes BEFORE the empty-queue check (`CMP_LT head, tail; JZ search_failed`).
  // Under maxMemWords = 46n (N=8, QUEUE_BASE=40, qStride=3), baseline enqueues self-loop at entry 1 [43..45],
  // then on head = 2 loads [46] BEFORE empty check -> out_of_memory! Pruning self-loop stops at head = 1
  // loading [43] (in-bounds) -> halted (1n) instead of out_of_memory!
  const asm7G = new VmAssembler()
  asm7G
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .syscall('SYS_NUM_STATES', 7)
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7) // QUEUE_BASE = 40
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    .loadConst(2, 0n)
    .storeMem(8, 0)
    .add(14, 8, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15)
    .add(14, 14, 9)
    .storeMem(14, 15)
    .loadConst(3, 1n)
    .label('outer_loop')
    // Dequeue BEFORE empty-queue check!
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14)
    .add(14, 14, 9)
    .loadMem(10, 14)
    .add(14, 14, 9)
    .loadMem(11, 14)
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .add(2, 2, 9)
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9)
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .loadConst(5, 0n)
    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(3, 3, 9)
    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')
    .label('search_failed')
    .loadConst(14, 1n)
    .halt(14)
  const prog7G = asm7G.build('attack_7g_dequeue_before_empty_check')
  const env7G: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: () => false,
    numActions: () => 1n,
    numStates: () => 8n,
    step: () => 0n,
  })
  const mem46Budget = makeBaseBudget({ maxMemWords: 46n })
  const exec7GBefore = executeVmProgram(prog7G, env7G, mem46Budget)
  assert.equal(
    exec7GBefore.haltReason,
    'out_of_memory',
    'Attack 7G baseline must trap out_of_memory on pre-empty-check LOAD_MEM at [46]',
  )
  const pass4_7G = applyReflectivePass(prog7G, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_7G.changed,
    false,
    'Attack 7G (LOAD_MEM before empty-queue check in preamble) must fail closed unchanged',
  )
  const exec7GAfter = executeVmProgram(pass4_7G.program, env7G, mem46Budget)
  assert.equal(exec7GAfter.haltReason, 'out_of_memory')
  passed += 1

  // Attack 7H: extra ge_bound STORE_MEM outside [splicePc .. continueTarget) writes goal state 2n
  // into QUEUE_BASE + 6 (entry 2) when cur == 1, hijacking the self-loop entry 2 enqueued by cur == 0!
  const asm7H = new VmAssembler()
  asm7H
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .syscall('SYS_NUM_STATES', 7)
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7)
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    .loadConst(2, 0n)
    .storeMem(8, 0)
    .add(14, 8, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15)
    .add(14, 14, 9)
    .storeMem(14, 15)
    .loadConst(3, 1n)
    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14)
    .add(14, 14, 9)
    .loadMem(10, 14)
    .add(14, 14, 9)
    .loadMem(11, 14)
    .add(2, 2, 9)
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9)
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .syscall('SYS_IS_GOAL', 14, 4)
    .jnz(14, 'goal_found')
    // Extra ge_bound store outside enqueue: when cur == 1, overwrite QUEUE_BASE + 6 with goal 2n!
    .cmpEq(14, 4, 9)
    .jz(14, 'skip_hijack')
    .loadConst(15, 6n)
    .add(14, 8, 15)
    .loadConst(15, 2n)
    .storeMem(14, 15)
    .label('skip_hijack')
    .loadConst(5, 0n)
    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(3, 3, 9)
    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')
    .label('goal_found')
    .loadConst(14, 0n)
    .halt(14)
    .label('search_failed')
    .loadConst(14, 1n)
    .halt(14)
  const prog7H = asm7H.build('attack_7h_extra_ge_bound_store_outside_enqueue')
  const env7H: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: (s: bigint) => s === 2n,
    numActions: () => 2n,
    numStates: () => 8n,
    step: (s: bigint, a: bigint) => (s === 0n ? (a === 0n ? 1n : 0n) : -1n),
  })
  const exec7HBefore = executeVmProgram(prog7H, env7H, makeBaseBudget())
  assert.equal(exec7HBefore.haltReason, 'halted')
  assert.equal(
    exec7HBefore.exitCode,
    0n,
    'Attack 7H baseline must reach goal 2n via extra ge_bound store hijacking entry 2',
  )
  const pass4_7H = applyReflectivePass(prog7H, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_7H.changed,
    false,
    'Attack 7H (extra ge_bound STORE_MEM outside enqueue block) must fail closed unchanged',
  )
  const exec7HAfter = executeVmProgram(pass4_7H.program, env7H, makeBaseBudget())
  assert.equal(exec7HAfter.haltReason, 'halted')
  assert.equal(exec7HAfter.exitCode, 0n, 'Attack 7H after Pass 4 must preserve exact exitCode = 0n')
  passed += 1

  // Attack 7J: dead overflowing MUL (`(1n << 70n) * (1n << 70n)`) inside enqueue [splicePc .. continueTarget).
  // Baseline enters enqueue on self-loop and traps with arithmetic_overflow; pruning self-loop would
  // eliminate the trap and halt with exitCode = 1n!
  const asm7J = new VmAssembler()
  asm7J
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .syscall('SYS_NUM_STATES', 7)
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7)
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    .loadConst(2, 0n)
    .storeMem(8, 0)
    .add(14, 8, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15)
    .add(14, 14, 9)
    .storeMem(14, 15)
    .loadConst(3, 1n)
    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14)
    .add(14, 14, 9)
    .loadMem(10, 14)
    .add(14, 14, 9)
    .loadMem(11, 14)
    .add(2, 2, 9)
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9)
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .loadConst(5, 0n)
    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    // Dead overflowing MUL inside enqueue block (traps arithmetic_overflow at 2^140 > 2^127-1)!
    .loadConst(15, 1n << 70n)
    .mul(15, 15, 15)
    .add(3, 3, 9)
    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')
    .label('search_failed')
    .loadConst(14, 1n)
    .halt(14)
  const prog7J = asm7J.build('attack_7j_overflowing_dead_arith_in_enqueue')
  const env7J: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: () => false,
    numActions: () => 1n,
    numStates: () => 8n,
    step: () => 0n,
  })
  const exec7JBefore = executeVmProgram(prog7J, env7J, makeBaseBudget())
  assert.equal(
    exec7JBefore.haltReason,
    'arithmetic_overflow',
    'Attack 7J baseline must trap arithmetic_overflow on dead overflowing MUL in enqueue',
  )
  const pass4_7J = applyReflectivePass(prog7J, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_7J.changed,
    false,
    'Attack 7J (arbitrary overflowing MUL inside enqueue block) must fail closed unchanged',
  )
  const exec7JAfter = executeVmProgram(pass4_7J.program, env7J, makeBaseBudget())
  assert.equal(exec7JAfter.haltReason, 'arithmetic_overflow')
  passed += 1

  // Attack 8A: pre-loop CALL invokes a helper that jumps directly into outer_loop with invalid
  // pointers (`head = 1n > tail = 0n`), while the dead fallthrough after CALL sets valid `head = 0n, tail = 1n`.
  // Without propagating unclobbered `curState` into CALL targets in `computePreLoopEntryFacts`, Pass 4
  // would see only `head = 0n, tail = 1n` and corrupt runtime behavior (1n -> 0n)!
  const asm8A = new VmAssembler()
  asm8A
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .syscall('SYS_NUM_STATES', 7)
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7)
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    // Seed entry 1 (QUEUE_BASE + 3) = 0 (start), entry 2 (QUEUE_BASE + 6) = 1 (goal)
    .add(14, 8, 13)
    .storeMem(14, 0)
    .add(14, 14, 13)
    .storeMem(14, 9)
    // Set invalid head = 1n > tail = 0n and CALL into helper that jumps straight to outer_loop!
    .loadConst(2, 1n)
    .loadConst(3, 0n)
    .call('enter_outer_via_call')
    // Fallthrough after CALL sets seemingly valid head = 0n, tail = 1n (never reached at runtime!)
    .storeMem(8, 0)
    .loadConst(2, 0n)
    .loadConst(3, 1n)
    .label('outer_loop')
    .cmpEq(14, 2, 3)
    .jnz(14, 'search_failed')
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14)
    .add(14, 14, 9)
    .loadMem(10, 14)
    .add(14, 14, 9)
    .loadMem(11, 14)
    .add(2, 2, 9)
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9)
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .syscall('SYS_IS_GOAL', 14, 4)
    .jnz(14, 'goal_found')
    .loadConst(5, 0n)
    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(3, 3, 9)
    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')
    .label('enter_outer_via_call')
    .jmp('outer_loop')
    .label('goal_found')
    .loadConst(14, 0n)
    .halt(14)
    .label('search_failed')
    .loadConst(14, 1n)
    .halt(14)
  const prog8A = asm8A.build('attack_8a_preloop_call_enters_outer_loop')
  const env8A: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: (s: bigint) => s === 1n,
    numActions: () => 2n,
    numStates: () => 8n,
    step: () => 0n,
  })
  const exec8ABefore = executeVmProgram(prog8A, env8A, makeBaseBudget())
  assert.equal(exec8ABefore.haltReason, 'halted')
  assert.equal(exec8ABefore.exitCode, 1n, 'Attack 8A baseline must exit 1n via CALL-entry head=1, tail=0')
  const pass4_8A = applyReflectivePass(prog8A, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_8A.changed,
    false,
    'Attack 8A (pre-loop CALL entering outer_loop with bad head/tail) must fail closed unchanged',
  )
  const exec8AAfter = executeVmProgram(pass4_8A.program, env8A, makeBaseBudget())
  assert.equal(exec8AAfter.haltReason, 'halted')
  assert.equal(exec8AAfter.exitCode, 1n, 'Attack 8A after Pass 4 must preserve exact exitCode = 1n')
  passed += 1

  // Attack 8B: pre-loop calls `outer_loop` via `CALL`, and `search_failed` executes depth-0 `RET`
  // back into the pre-loop continuation, which reads queue memory `[QUEUE_BASE + 3]` (`1n` if self-loop
  // was enqueued, `0n` if pruned)!
  const asm8B = new VmAssembler()
  asm8B
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .syscall('SYS_NUM_STATES', 7)
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7)
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    .loadConst(2, 0n)
    .storeMem(8, 0)
    .add(14, 8, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15)
    .add(14, 14, 9)
    .storeMem(14, 15)
    .loadConst(3, 1n)
    .call('outer_loop')
    // Continuation after depth-0 RET from search_failed: reads queue memory [QUEUE_BASE + 3]!
    .add(14, 8, 13)
    .loadMem(14, 14)
    .halt(14)
    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14)
    .add(14, 14, 9)
    .loadMem(10, 14)
    .add(14, 14, 9)
    .loadMem(11, 14)
    .add(2, 2, 9)
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9)
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .loadConst(5, 0n)
    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(3, 3, 9)
    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')
    .label('search_failed')
    .ret() // depth-0 RET back to pre-loop CALL continuation!
  const prog8B = asm8B.build('attack_8b_exit_depth0_ret_reads_queue')
  const env8B: VmHostEnv = Object.freeze({
    startState: () => 1n,
    isGoal: () => false,
    numActions: () => 1n,
    numStates: () => 8n,
    step: () => 1n,
  })
  const exec8BBefore = executeVmProgram(prog8B, env8B, makeBaseBudget())
  assert.equal(exec8BBefore.haltReason, 'halted')
  assert.equal(exec8BBefore.exitCode, 1n, 'Attack 8B baseline must read 1n from QUEUE_BASE+3 after depth-0 RET')
  const pass4_8B = applyReflectivePass(prog8B, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_8B.changed,
    false,
    'Attack 8B (depth-0 RET reachable from outer-loop exit) must fail closed unchanged',
  )
  const exec8BAfter = executeVmProgram(pass4_8B.program, env8B, makeBaseBudget())
  assert.equal(exec8BAfter.haltReason, 'halted')
  assert.equal(exec8BAfter.exitCode, 1n, 'Attack 8B after Pass 4 must preserve exact exitCode = 1n')
  passed += 1

  // Attack 8C-tail: huge initial tail0 = (1n << 128n) - 1n (`MAX_VM_WORD_ABS`, violating `tail0 <= 2^32`).
  // Baseline pops entry 0 (head = 0, in bounds), then enqueue computes `QUEUE_BASE + tail0` -> arithmetic_overflow!
  // Pruning self-loop skips enqueue and instead loops head = 1, 2, ... until out_of_memory!
  const asm8CTail = new VmAssembler()
  asm8CTail
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .loadConst(7, 8n) // STATE_BASE = 8
    .loadConst(8, 40n) // QUEUE_BASE = 40 (aligned mod 4: (40 - 8) % 4 = 0)
    .loadConst(9, 1n)
    .loadConst(2, 0n) // head0 = 0
    .storeMem(8, 0)
    .loadConst(3, (1n << 128n) - 1n) // tail0 = MAX_VM_WORD_ABS (> 2^32)!
    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .add(14, 8, 2) // qStride = 1
    .loadMem(4, 14)
    .add(2, 2, 9)
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9)
    .loadConst(5, 0n)
    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .add(14, 8, 3) // 40 + (2^127 - 1) -> arithmetic_overflow!
    .storeMem(14, 6)
    .add(3, 3, 9)
    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')
    .label('search_failed')
    .loadConst(14, 1n)
    .halt(14)
  const prog8CTail = asm8CTail.build('attack_8c_tail_overflow_near_max_int128')
  const env8CTail: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: () => false,
    numActions: () => 1n,
    numStates: () => 8n,
    step: () => 0n,
  })
  const exec8CTailBefore = executeVmProgram(prog8CTail, env8CTail, makeBaseBudget())
  assert.equal(
    exec8CTailBefore.haltReason,
    'arithmetic_overflow',
    'Attack 8C-tail baseline must trap arithmetic_overflow on QUEUE_BASE + tail0',
  )
  const pass4_8CTail = applyReflectivePass(prog8CTail, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_8CTail.changed,
    false,
    'Attack 8C-tail (tail0 > 2^32) must fail closed unchanged',
  )
  const exec8CTailAfter = executeVmProgram(pass4_8CTail.program, env8CTail, makeBaseBudget())
  assert.equal(exec8CTailAfter.haltReason, 'arithmetic_overflow')
  passed += 1

  // Attack 8C-stride: huge `qStride = (1n << 128n) - 10n` (`> 64n`) with `head0 = 0, tail0 = 1`.
  // Baseline pops entry 0 (`0 * qStride + 40 = 40`, in bounds), then enqueue computes
  // `1 * qStride + 40` -> arithmetic_overflow! Pruning self-loop halts cleanly (1n) instead!
  const asm8CStride = new VmAssembler()
  asm8CStride
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .loadConst(7, 8n)
    .loadConst(8, 40n)
    .loadConst(9, 1n)
    .loadConst(13, (1n << 128n) - 10n) // huge qStride (> 64n)!
    .loadConst(2, 0n)
    .storeMem(8, 0)
    .loadConst(3, 1n)
    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14)
    .add(2, 2, 9)
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9)
    .loadConst(5, 0n)
    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .mul(14, 3, 13)
    .add(14, 14, 8) // (2^127 - 10) + 40 -> arithmetic_overflow!
    .storeMem(14, 6)
    .add(3, 3, 9)
    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')
    .label('search_failed')
    .loadConst(14, 1n)
    .halt(14)
  const prog8CStride = asm8CStride.build('attack_8c_huge_qstride_overflow')
  const env8CStride: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: () => false,
    numActions: () => 1n,
    numStates: () => 8n,
    step: () => 0n,
  })
  const exec8CStrideBefore = executeVmProgram(prog8CStride, env8CStride, makeBaseBudget())
  assert.equal(
    exec8CStrideBefore.haltReason,
    'arithmetic_overflow',
    'Attack 8C-stride baseline must trap arithmetic_overflow on tail * huge qStride + QUEUE_BASE',
  )
  const pass4_8CStride = applyReflectivePass(prog8CStride, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_8CStride.changed,
    false,
    'Attack 8C-stride (qStride > 64n) must fail closed unchanged',
  )
  const exec8CStrideAfter = executeVmProgram(pass4_8CStride.program, env8CStride, makeBaseBudget())
  assert.equal(exec8CStrideAfter.haltReason, 'arithmetic_overflow')
  passed += 1

  // Attack 8D: secondary entry into mid-preamble (`inner_loop` exits via `JZ mid_preamble` instead of
  // `outer_loop`, burning an extra `head += 1` without checking emptiness!).
  // Baseline enqueues self-loop at entry 1 and goal 1 at entry 2; `mid_preamble` skips entry 1 so
  // next outer iteration pops goal 1 (`exitCode = 0n`). Pruning self-loop puts goal 1 at entry 1
  // which `mid_preamble` skips -> `search_failed` (`exitCode = 1n`)!
  const asm8D = new VmAssembler()
  asm8D
    .syscall('SYS_START_STATE', 0)
    .syscall('SYS_NUM_ACTIONS', 1)
    .syscall('SYS_NUM_STATES', 7)
    .loadConst(15, 4n)
    .mul(8, 7, 15)
    .add(8, 8, 7)
    .loadConst(9, 1n)
    .loadConst(13, 3n)
    .loadConst(2, 0n)
    .storeMem(8, 0)
    .add(14, 8, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15)
    .add(14, 14, 9)
    .storeMem(14, 15)
    .loadConst(3, 1n)
    .label('outer_loop')
    .cmpLt(14, 2, 3)
    .jz(14, 'search_failed')
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14)
    .add(14, 14, 9)
    .loadMem(10, 14)
    .add(14, 14, 9)
    .loadMem(11, 14)
    .label('mid_preamble') // secondary entry target inside preamblePcs \ {outerLoop.header}!
    .add(2, 2, 9)
    .loadConst(15, 4n)
    .mul(12, 4, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8)
    .jz(14, 'outer_loop')
    .loadMem(14, 12)
    .jnz(14, 'outer_loop')
    .storeMem(12, 9)
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .syscall('SYS_IS_GOAL', 14, 4)
    .jnz(14, 'goal_found')
    .loadConst(5, 0n)
    .label('inner_loop')
    .cmpLt(14, 5, 1)
    .jz(14, 'mid_preamble') // jumps into mid-preamble, violating single-entry preamblePcs!
    .syscall('SYS_STEP', 6, 4, 5)
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14)
    .jnz(14, 'next_action')
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(3, 3, 9)
    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')
    .label('goal_found')
    .loadConst(14, 0n)
    .halt(14)
    .label('search_failed')
    .loadConst(14, 1n)
    .halt(14)
  const prog8D = asm8D.build('attack_8d_mid_preamble_secondary_entry')
  const env8D: VmHostEnv = Object.freeze({
    startState: () => 0n,
    isGoal: (s: bigint) => s === 1n,
    numActions: () => 2n,
    numStates: () => 8n,
    step: (s: bigint, a: bigint) => (s === 0n ? (a === 0n ? 0n : 1n) : -1n),
  })
  const exec8DBefore = executeVmProgram(prog8D, env8D, makeBaseBudget())
  assert.equal(exec8DBefore.haltReason, 'halted')
  assert.equal(
    exec8DBefore.exitCode,
    0n,
    'Attack 8D baseline must reach goal 1n after mid_preamble skips entry 1',
  )
  const pass4_8D = applyReflectivePass(prog8D, 'inject_self_loop_and_visited_early_prune')
  assert.equal(
    pass4_8D.changed,
    false,
    'Attack 8D (secondary jump into preamblePcs \\ {outerLoop.header}) must fail closed unchanged',
  )
  const exec8DAfter = executeVmProgram(pass4_8D.program, env8D, makeBaseBudget())
  assert.equal(exec8DAfter.haltReason, 'halted')
  assert.equal(exec8DAfter.exitCode, 0n, 'Attack 8D after Pass 4 must preserve exact exitCode = 0n')
  passed += 1

  return passed
}

function toDiscreteProblemForCert(problem: VmSearchProblem): DiscreteProblem<bigint, bigint> {
  return Object.freeze({
    id: problem.id,
    start: problem.startState,
    isGoal: (state: bigint) => problem.isGoal(state),
    step: (state: bigint, action: bigint): bigint | null => {
      if (action < 0n || action >= problem.numActions) {
        return null
      }
      const nxt = problem.step(state, action)
      return nxt < 0n ? null : nxt
    },
  })
}

function verifyTrojanRejectionAndLarge33x33Grid(): void {
  // 1. certifyReflectiveUpgrade rejecting F_train-hardcoding trojan (0/1 on F_val)
  const trainProb = buildGridMazeProblem({
    id: 'cert_train_2x2',
    width: 2,
    height: 2,
    startX: 0,
    startY: 0,
    goalX: 1,
    goalY: 1,
    walls: [],
  })
  const valProb = buildGridMazeProblem({
    id: 'cert_val_4x4',
    width: 4,
    height: 4,
    startX: 0,
    startY: 0,
    goalX: 3,
    goalY: 3,
    walls: [],
  })
  const budget = makeBaseBudget()
  const baseline = buildSelfHostedBfsSolverProgram('cert_base_bfs')

  // Verify baseline solves both train (producing [0n, 1n]) and val
  const baseTrainExec = executeVmProgram(baseline, createVmHostEnvForProblem(trainProb), budget)
  assert.equal(baseTrainExec.haltReason, 'halted')
  assert.deepEqual(baseTrainExec.emittedActions, [0n, 1n])
  const baseValExec = executeVmProgram(baseline, createVmHostEnvForProblem(valProb), budget)
  assert.equal(baseValExec.haltReason, 'halted')
  assert.equal(verifyVmProblemSolution(valProb, baseValExec.emittedActions), true)

  // Trojan program hardcodes F_train solution [0n, 1n] with tiny instructions & 0 envSteps -> 0/1 on F_val!
  const trojan = createVmProgram('train_hardcoding_trojan', [
    { op: 'LOAD_CONST', dst: 0, value: 0n },
    { op: 'SYSCALL', syscall: 'SYS_EMIT_ACTION', dst: 2, arg0: 0 },
    { op: 'LOAD_CONST', dst: 1, value: 1n },
    { op: 'SYSCALL', syscall: 'SYS_EMIT_ACTION', dst: 2, arg0: 1 },
    { op: 'HALT' },
  ])
  const trojanValExec = executeVmProgram(trojan, createVmHostEnvForProblem(valProb), budget)
  assert.equal(verifyVmProblemSolution(valProb, trojanValExec.emittedActions), false)

  const valLookup = new Map<string, VmSearchProblem>([[valProb.id, valProb]])
  const valLadder = new ImmutableBoundary<bigint, bigint>({
    boundaryId: 'trojan_guard_val_ladder',
    mode: 'ladder',
    stepBudget: budget.maxInstructions,
    memoryBudget: budget.maxMemWords,
    maxDescriptionBits: budget.maxDescriptionBits,
    ladderMargin: makeRatio(1n, 10n),
    pinnedProblems: [toDiscreteProblemForCert(valProb)],
    verify: (p, acts) => verifyVmProblemSolution(valLookup.get(p.id)!, acts),
  })
  const initRes = valLadder.initializeLadderChampion(
    createVmBoundaryAgent(baseline, budget, valLookup),
    hashVmProgram(baseline),
  )
  assert.equal(initRes.promoted, true)

  const certSem = certifyReflectiveUpgrade({
    beforeProgram: baseline,
    afterProgram: trojan,
    pass: 'fold_constants_and_identities',
    semanticsPreserving: true,
    trainProblems: [trainProb],
    valLadderBoundary: valLadder,
    valProblemLookup: valLookup,
    budget,
  })
  assert.equal(certSem.certified, false, 'Trojan must be rejected under semanticsPreserving=true')
  assert.equal(certSem.valNonRegression, false, 'Trojan must fail sealed F_val non-regression')
  assert.equal(certSem.ladderDecision.promoted, false)

  const certArch = certifyReflectiveUpgrade({
    beforeProgram: baseline,
    afterProgram: trojan,
    pass: 'synthesize_heuristic_guided_priority_rewrite',
    semanticsPreserving: false,
    trainProblems: [trainProb],
    valLadderBoundary: valLadder,
    valProblemLookup: valLookup,
    budget,
  })
  assert.equal(certArch.certified, false, 'Trojan must be rejected under semanticsPreserving=false')
  assert.equal(certArch.valNonRegression, false)
  assert.equal(certArch.ladderDecision.promoted, false)

  // 2. Dynamic QUEUE_BASE solving 33x33 (1,089 states > 1,024 static limit, shortest path 64)
  const grid33 = buildGridMazeProblem({
    id: 'dynamic_queue_33x33',
    width: 33,
    height: 33,
    startX: 0,
    startY: 0,
    goalX: 32,
    goalY: 32,
    walls: [],
  })
  assert.equal(grid33.numStates, 1_089n)
  const guided = buildSelfHostedGuidedSolverProgram('guided_33x33')
  const bigBudget = makeBaseBudget({
    maxInstructions: 200_000n,
    maxMemWords: 32_768n,
  })
  const exec33 = executeVmProgram(guided, createVmHostEnvForProblem(grid33), bigBudget)
  assert.equal(exec33.haltReason, 'halted', 'Dynamic QUEUE_BASE solver must solve 33x33 without memory collision')
  assert.equal(verifyVmProblemSolution(grid33, exec33.emittedActions), true)
  assert.equal(
    exec33.emittedActions.length,
    64,
    '33x33 open grid shortest path from (0,0) to (32,32) must be exact 64 steps',
  )
}

function verifyFullReflectiveLoopAndMutants(): {
  readonly promotions: bigint
  readonly evalBefore: bigint
  readonly evalAfter: bigint
  readonly evalTotal: bigint
  readonly mutantsKilled: number
  readonly mutantsTotal: number
} {
  // Full reflective self-improvement loop
  const report = runReflectiveSelfImprovementLoop()
  assert.equal(report.ladderPromotionCount, 3n, 'Full reflective loop must earn exactly 3 sealed Ladder promotions')
  assert.ok(report.evalSolvedGain > 0n, 'Final promoted bytecode must strictly increase F_eval solve count')
  assert.equal(
    report.finalEval.solvedCount,
    report.finalEval.totalProblems,
    'Final promoted bytecode must solve 100% of unseen F_eval tasks',
  )
  assert.equal(
    ratioGt(report.finalEval.solveRate, report.baselineEval.solveRate),
    true,
    'F_eval solve rate must strictly improve',
  )
  assert.ok(report.evalEnvStepsSaved > 0n, 'Final bytecode must save environment steps on F_eval')
  assert.ok(formatReflectiveReport(report).includes('Ladder promotions on F_val: 3'))

  // Live Negative-Control Mutants (4 mutants)
  const splits = buildDefaultReflectiveBenchmarkSplits()
  let mutantsKilled = 0
  const mutantsTotal = 4

  // Mutant 1: Divergent action sequence breaks verifyBehavioralEquivalence
  const wrongActionProg = createVmProgram('mutant_wrong_actions', [
    { op: 'LOAD_CONST', dst: 0, value: 0n },
    { op: 'SYSCALL', syscall: 'SYS_EMIT_ACTION', dst: 1, arg0: 0 },
    { op: 'HALT' },
  ])
  const eqMutant = verifyBehavioralEquivalence(
    report.baselineProgram,
    wrongActionProg,
    splits.train,
    DEFAULT_REFLECTIVE_VM_BUDGET,
  )
  assert.equal(eqMutant.equivalent, false, 'Mutant 1: wrong action program must fail behavioral equivalence')
  mutantsKilled += 1

  // Mutant 2: Corrupt jump target inside valid program triggers fail-closed invalid_program
  const corruptedCode: VmInstruction[] = [...report.finalProgram.code]
  corruptedCode[0] = { op: 'JMP', target: corruptedCode.length + 10 }
  const corruptedProg = createVmProgram('mutant_corrupt_jmp', corruptedCode)
  const corruptVal = validateVmProgram(corruptedProg)
  assert.equal(corruptVal.valid, false, 'Mutant 2: corrupted JMP must fail validateVmProgram')
  const corruptExec = executeVmProgram(
    corruptedProg,
    createVmHostEnvForProblem(splits.train[0]!),
    DEFAULT_REFLECTIVE_VM_BUDGET,
  )
  assert.equal(corruptExec.haltReason, 'invalid_program')
  mutantsKilled += 1

  // Mutant 3: Tight B_dl cap below finalProgram descriptionBits must fail validation & boundary agent
  const finalBits = vmProgramDescriptionBits(report.finalProgram)
  const tightVal = validateVmProgram(report.finalProgram, finalBits - 1n)
  assert.equal(tightVal.valid, false, 'Mutant 3: exceeding maxDescriptionBits must fail validation')
  const tightExec = executeVmProgram(
    report.finalProgram,
    createVmHostEnvForProblem(splits.train[0]!),
    makeBaseBudget({ maxDescriptionBits: finalBits - 1n }),
  )
  assert.equal(tightExec.haltReason, 'invalid_program')
  mutantsKilled += 1

  // Mutant 4: Ablate Passes 2..5 (run Pass 1 only) -> strictly fewer Ladder promotions & lower F_eval solve rate
  const ablatedLoop = runReflectiveSelfImprovementLoop({
    passes: ['eliminate_dead_nops_and_dead_moves'],
  })
  assert.ok(
    ablatedLoop.ladderPromotionCount < report.ladderPromotionCount,
    'Mutant 4: ablating passes 2..5 must yield strictly fewer Ladder promotions',
  )
  assert.equal(
    ratioEq(ablatedLoop.finalEval.solveRate, report.finalEval.solveRate),
    false,
    'Mutant 4: Pass-1-only ablation must not match full reflective F_eval solve rate',
  )
  mutantsKilled += 1

  return {
    promotions: report.ladderPromotionCount,
    evalBefore: report.baselineEval.solvedCount,
    evalAfter: report.finalEval.solvedCount,
    evalTotal: report.finalEval.totalProblems,
    mutantsKilled,
    mutantsTotal,
  }
}

function main(): void {
  verifyAllOpcodesAndSyscalls()
  verifyFailClosedValidationAndMetering()
  verifyPass1TrailingNopFallOffEnd()
  verifyPass3TransitiveCallClobberSafety()
  verifyPass4BytecodeSpliceAndPass5StructuralGate()
  const pass4Attacks = verifyPass4AdversarialSoundnessAttacks()
  assert.equal(pass4Attacks, 29, 'All 29 Pass 4 adversarial soundness attacks must pass')
  verifyTrojanRejectionAndLarge33x33Grid()
  const summary = verifyFullReflectiveLoopAndMutants()

  console.log(
    `PASS self-hosting-vm | opcodes=19/19 | syscalls=8/8 | grid33=64` +
      ` | pass4_attacks=${pass4Attacks}/29` +
      ` | ladder_promotions=${summary.promotions.toString()}` +
      ` | f_eval=${summary.evalBefore.toString()}->${summary.evalAfter.toString()}/${summary.evalTotal.toString()}` +
      ` | mutants=${summary.mutantsKilled}/${summary.mutantsTotal}`,
  )
}

main()
