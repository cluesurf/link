/**
 * Deterministic Fail-Closed Verification Gate for @cluesurf/link.
 *
 * Enforces:
 * 1. 100% of test/verify/*.ts files on disk MUST be registered in SUITE_REGISTRY (fail-closed).
 * 2. Runs every registered verification suite sequentially in isolated child processes
 *    with exact pass/fail verdicts and bounded timeout.
 */

import { spawnSync } from 'node:child_process'
import { existsSync, readdirSync } from 'node:fs'
import { dirname, join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

type SuiteGroup =
  | 'minimal-kernel'
  | 'base-math'
  | 'problem-space'
  | 'associative-memory'
  | 'representation'
  | 'quasimetric-portfolio'
  | 'world-model-memory'
  | 'abstraction-recursion'
  | 'ecology'
  | 'agent-simulation'
  | 'multimodal-control'
  | 'graph-partial-order'
  | 'ranked-psr-atlas'
  | 'tropical-rrtn'
  | 'self-improvement'
  | 'reflective-vm'
  | 'science-skill-index'
  | 'discovery-speed'
  | 'signal-lifting'
  | 'discrete-jepa'
  | 'world-map-physics'
  | 'runtime'

interface SuiteSpec {
  readonly group: SuiteGroup
  readonly relPath: string
}

interface SuiteResult {
  readonly spec: SuiteSpec
  readonly passed: boolean
  readonly exitCode: number | null
  readonly wallMs: number
  readonly rssMb: number
  readonly output: string
}

export const SUITE_REGISTRY: readonly SuiteSpec[] = [
  { group: 'minimal-kernel', relPath: 'test/verify/discrete-minimal-kernel.ts' },
  { group: 'problem-space', relPath: 'test/verify/intelligence-foundation.ts' },
  { group: 'problem-space', relPath: 'test/verify/adaptive-intelligence.ts' },
  { group: 'problem-space', relPath: 'test/verify/autonomous-subgoal.ts' },
  { group: 'problem-space', relPath: 'test/verify/pure-observation-splitting.ts' },
  { group: 'problem-space', relPath: 'test/verify/parametric-concept-worlds.ts' },
  { group: 'problem-space', relPath: 'test/verify/noisy-sensor-recovery.ts' },
  { group: 'problem-space', relPath: 'test/verify/reset-free-homing.ts' },
  { group: 'problem-space', relPath: 'test/verify/raw-stream-discovery.ts' },
  { group: 'problem-space', relPath: 'test/verify/autonomous-isomorphism.ts' },
  { group: 'problem-space', relPath: 'test/verify/universal-solver.ts' },
  { group: 'problem-space', relPath: 'test/verify/recursive-self-specialization.ts' },
  { group: 'problem-space', relPath: 'test/verify/branching-parameterized-skills.ts' },
  { group: 'problem-space', relPath: 'test/verify/untrusted-proposer-firewall.ts' },
  { group: 'problem-space', relPath: 'test/verify/parametric-codec-synthesis.ts' },
  { group: 'problem-space', relPath: 'test/verify/approximate-morphism-transfer.ts' },
  { group: 'problem-space', relPath: 'test/verify/autonomous-skill-indexing.ts' },
  { group: 'problem-space', relPath: 'test/verify/exact-rational-stochastic.ts' },
  { group: 'problem-space', relPath: 'test/verify/unified-closed-loop.ts' },
  { group: 'problem-space', relPath: 'test/verify/operational-sufficiency.ts' },
  { group: 'problem-space', relPath: 'test/verify/higher-order-anti-unification.ts' },
  { group: 'problem-space', relPath: 'test/verify/directed-gromov-hausdorff.ts' },
  { group: 'problem-space', relPath: 'test/verify/curriculum-and-dynamic-paging.ts' },
  { group: 'problem-space', relPath: 'test/verify/noisy-joint-representation.ts' },
  { group: 'problem-space', relPath: 'test/verify/bounded-adversary-and-holdout.ts' },
  { group: 'base-math', relPath: 'test/verify/base-math-theorems.ts' },
  { group: 'problem-space', relPath: 'test/verify/problem-space-three-distances.ts' },
  { group: 'associative-memory', relPath: 'test/verify/reversible-ternary-associative.ts' },
  { group: 'representation', relPath: 'test/verify/cegar-autonomous-solver.ts' },
  { group: 'quasimetric-portfolio', relPath: 'test/verify/quasimetric-and-portfolio.ts' },
  { group: 'world-model-memory', relPath: 'test/verify/world-model-and-memory.ts' },
  { group: 'abstraction-recursion', relPath: 'test/verify/abstraction-and-recursion.ts' },
  { group: 'abstraction-recursion', relPath: 'test/verify/protected-kernel.ts' },
  { group: 'ecology', relPath: 'test/verify/capability-ecology.ts' },
  { group: 'agent-simulation', relPath: 'test/verify/link-agent-simulation.ts' },
  { group: 'multimodal-control', relPath: 'test/verify/multimodal-and-emotion.ts' },
  { group: 'graph-partial-order', relPath: 'test/verify/dpo-and-partial-order.ts' },
  { group: 'ranked-psr-atlas', relPath: 'test/verify/ranked-psr-and-atlas.ts' },
  { group: 'tropical-rrtn', relPath: 'test/verify/tropical-rrtn-and-repair.ts' },
  { group: 'self-improvement', relPath: 'test/verify/self-improving-engine.ts' },
  { group: 'reflective-vm', relPath: 'test/verify/self-hosting-vm.ts' },
  { group: 'science-skill-index', relPath: 'test/verify/ontology-and-skill-index.ts' },
  { group: 'discovery-speed', relPath: 'test/verify/multiscale-renormalization.ts' },
  { group: 'signal-lifting', relPath: 'test/verify/signal-and-lifting.ts' },
  { group: 'discrete-jepa', relPath: 'test/verify/discrete-tropical-jepa.ts' },
  { group: 'world-map-physics', relPath: 'test/verify/world-map-and-physics.ts' },
  { group: 'runtime', relPath: 'test/verify/self-improving-runtime.ts' },
  { group: 'runtime', relPath: 'test/verify/real-world-runtime-closure.ts' },
  { group: 'runtime', relPath: 'test/verify/self-improvement-benchmark.ts' },
]

function findTsxBinary(pkgRoot: string): string {
  const candidates = [
    join(pkgRoot, 'node_modules', '.bin', 'tsx'),
    join(pkgRoot, '..', '..', 'node_modules', '.bin', 'tsx'),
  ]
  for (const c of candidates) {
    if (existsSync(c)) {
      return c
    }
  }
  return 'tsx'
}

function main(): void {
  const pkgRoot = resolve(dirname(fileURLToPath(import.meta.url)), '..')
  const tsxBin = findTsxBinary(pkgRoot)
  const filterArg = process.argv.find(a => a.startsWith('--suite='))
  const suiteFilter = filterArg ? filterArg.slice('--suite='.length) : null
  const timeoutMs = 60_000

  // Fail-closed: verify 100% of test/verify/*.ts files on disk are registered
  const verifyDir = join(pkgRoot, 'test', 'verify')
  const diskSuites = readdirSync(verifyDir)
    .filter(f => f.endsWith('.ts'))
    .map(f => `test/verify/${f}`)
    .sort()
  const registeredSet = new Set(SUITE_REGISTRY.map(s => s.relPath))
  const unregistered = diskSuites.filter(p => !registeredSet.has(p))
  if (unregistered.length > 0) {
    console.error('FAIL check:verify — Unregistered verification suites found on disk:')
    for (const u of unregistered) {
      console.error(`  - ${u}`)
    }
    process.exit(1)
  }

  const selected = SUITE_REGISTRY.filter(s => (suiteFilter ? s.relPath.includes(suiteFilter) : true))
  if (selected.length === 0) {
    console.error(`No verification suites matched filter: ${suiteFilter ?? 'none'}`)
    process.exit(1)
  }

  const results: SuiteResult[] = []
  let peakRssMb = 0

  for (const spec of selected) {
    const absPath = join(pkgRoot, spec.relPath)
    if (!existsSync(absPath)) {
      console.error(`Missing verification suite: ${spec.relPath}`)
      process.exit(1)
    }

    const t0 = performance.now()
    const proc = spawnSync(tsxBin, ['--no-warnings=ExperimentalWarning', absPath], {
      cwd: pkgRoot,
      encoding: 'utf8',
      timeout: timeoutMs,
      maxBuffer: 4 * 1024 * 1024,
    })
    const wallMs = performance.now() - t0
    const rssMb = process.memoryUsage().rss / (1024 * 1024)
    if (rssMb > peakRssMb) {
      peakRssMb = rssMb
    }

    const combined = `${proc.stdout ?? ''}${proc.stderr ?? ''}`.trim()
    const passed = proc.status === 0 && proc.signal === null
    results.push({
      spec,
      passed,
      exitCode: proc.status,
      wallMs,
      rssMb,
      output: combined,
    })

    if (passed) {
      console.log(combined)
    } else {
      console.error(`FAIL ${spec.relPath} (exit=${proc.status}, signal=${proc.signal ?? 'none'})`)
      if (combined.length > 0) {
        console.error(combined)
      }
    }
  }

  const passedCount = results.filter(r => r.passed).length
  const totalWallMs = results.reduce((acc, r) => acc + r.wallMs, 0)

  console.log(
    `\nLink Verification Summary: ${passedCount}/${results.length} suites passed` +
      ` (registered=${SUITE_REGISTRY.length}/${diskSuites.length} on disk)` +
      ` | total=${totalWallMs.toFixed(1)}ms | runner_peak_rss=${peakRssMb.toFixed(1)}MB`,
  )

  if (passedCount !== results.length) {
    process.exit(1)
  }
}

main()
