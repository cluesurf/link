/**
 * Deterministic Fail-Closed Verification Gate for @cluesurf/link.
 *
 * Runs every registered verification suite sequentially in isolated child processes
 * with exact pass/fail verdicts, bounded timeout, and peak RSS telemetry.
 */

import { spawnSync } from 'node:child_process'
import { existsSync } from 'node:fs'
import { dirname, join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

type SuiteGroup = 'problem-space' | 'associative-memory' | 'representation'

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

const SUITE_REGISTRY: readonly SuiteSpec[] = [
  { group: 'problem-space', relPath: 'test/verify/problem-space-three-distances.ts' },
  { group: 'associative-memory', relPath: 'test/verify/reversible-ternary-associative.ts' },
  { group: 'representation', relPath: 'test/verify/cegar-autonomous-solver.ts' },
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
  const timeoutMs = 30_000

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
      ` | total=${totalWallMs.toFixed(1)}ms | runner_peak_rss=${peakRssMb.toFixed(1)}MB`,
  )

  if (passedCount !== results.length) {
    process.exit(1)
  }
}

main()
