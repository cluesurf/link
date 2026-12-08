/**
 * Static layer isolation, discrete purity, and suite-registration checker for @cluesurf/link (fail-closed).
 *
 * Enforces:
 * 1. Top-level non-hidden directories match the approved 4-letter vocabulary.
 * 2. code/base/ modules never import from test/, task/, agent/, ecology/, recurse/, or vibe.
 * 3. Zero Math.random calls and zero PRNG identifiers anywhere under code/, test/, task/, or code/rust/src/.
 * 4. Strict discrete purity across ALL code/**\/*.ts:
 *    ZERO Float32Array, Float64Array, Math.exp, Math.sin, Math.cos, Math.tanh, Math.log,
 *    Math.log2, Math.log1p, Math.sqrt, Math.pow, performance.now, or Date.now!
 * 5. Strict discrete purity across ALL code/rust/src/*.rs:
 *    ZERO f32, f64, rand::, thread_rng, SmallRng, StdRng, or PRNG identifiers outside comments/strings!
 * 6. Zero `.js` import extensions or `/index` import suffixes in TypeScript sources.
 * 7. 100% of test/verify/*.ts files on disk are registered in task/check-verify.ts.
 */

import { existsSync, readdirSync, readFileSync, statSync } from 'node:fs'
import { dirname, join, relative, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

const ALLOWED_TOP_DIRS = new Set([
  'code',
  'note',
  'task',
  'test',
  'text',
  'make',
  'view',
  'tmp',
  'host',
  'node_modules',
])

function collectFilesByExt(dir: string, ext: string, out: string[]): void {
  if (!existsSync(dir)) {
    return
  }
  for (const entry of readdirSync(dir)) {
    if (entry === 'node_modules' || entry === 'target' || entry === '.lake' || entry === 'host') {
      continue
    }
    const full = join(dir, entry)
    const st = statSync(full)
    if (st.isDirectory()) {
      collectFilesByExt(full, ext, out)
    } else if (entry.endsWith(ext)) {
      out.push(full)
    }
  }
}

/**
 * Strips single-line and block comments while preserving string literals (for TS import scanning).
 */
function stripComments(source: string): string {
  let out = ''
  let i = 0
  const n = source.length
  while (i < n) {
    const ch = source[i]
    const nxt = source[i + 1]

    if (ch === '/' && nxt === '/') {
      i += 2
      while (i < n && source[i] !== '\n') {
        i += 1
      }
      continue
    }
    if (ch === '/' && nxt === '*') {
      i += 2
      while (i < n && !(source[i] === '*' && source[i + 1] === '/')) {
        if (source[i] === '\n') {
          out += '\n'
        }
        i += 1
      }
      i += 2
      continue
    }
    if (ch === "'" || ch === '"' || ch === '`') {
      const quote = ch
      out += ch
      i += 1
      while (i < n) {
        const c = source[i]
        out += c ?? ''
        i += 1
        if (c === '\\' && i < n) {
          out += source[i] ?? ''
          i += 1
          continue
        }
        if (c === quote) {
          break
        }
      }
      continue
    }
    out += ch ?? ''
    i += 1
  }
  return out
}

/**
 * Strips comments AND string literals for scanning executable Rust identifiers without
 * false-positiving on validator allow/deny-list string tables (e.g. WGSL token checks).
 */
function stripRustCommentsAndStrings(source: string): string {
  let out = ''
  let i = 0
  const n = source.length
  while (i < n) {
    const ch = source[i]
    const nxt = source[i + 1]
    if (ch === '/' && nxt === '/') {
      i += 2
      while (i < n && source[i] !== '\n') {
        i += 1
      }
      continue
    }
    if (ch === '/' && nxt === '*') {
      i += 2
      while (i < n && !(source[i] === '*' && source[i + 1] === '/')) {
        if (source[i] === '\n') {
          out += '\n'
        }
        i += 1
      }
      i += 2
      continue
    }
    // Raw Rust strings r#"..."# or r"..."
    if (ch === 'r' && (nxt === '#' || nxt === '"')) {
      let hashes = 0
      let j = i + 1
      while (j < n && source[j] === '#') {
        hashes += 1
        j += 1
      }
      if (j < n && source[j] === '"') {
        j += 1
        const endSeq = '"' + '#'.repeat(hashes)
        const closeIdx = source.indexOf(endSeq, j)
        if (closeIdx !== -1) {
          i = closeIdx + endSeq.length
          out += ' '
          continue
        }
      }
    }
    if (ch === '"') {
      i += 1
      while (i < n) {
        const c = source[i]
        i += 1
        if (c === '\\' && i < n) {
          i += 1
          continue
        }
        if (c === '"') {
          break
        }
      }
      out += ' '
      continue
    }
    out += ch ?? ''
    i += 1
  }
  return out
}

interface ForbiddenRule {
  readonly label: string
  readonly pattern: RegExp
}

const FORBIDDEN_RANDOMNESS_RULES: readonly ForbiddenRule[] = [
  { label: 'Math.random', pattern: new RegExp(`\\bMath\\.${'random'}\\s*\\(`) },
  { label: 'SeededPrng', pattern: /\b(?:SeededPrng|DeterministicPrng|DeterministicRng|SeededStreamRng)\b/i },
  { label: 'xorshift', pattern: /\b[a-z0-9_]*xorshift[a-z0-9_]*\b/i },
  { label: 'mulberry32', pattern: /\b[a-z0-9_]*mulberry32[a-z0-9_]*\b/i },
  { label: 'splitmix', pattern: /\b[a-z0-9_]*splitmix[a-z0-9_]*\b/i },
  { label: 'prng', pattern: /\b[a-z0-9_]*prng[a-z0-9_]*\b/i },
  { label: 'lcg', pattern: /\b(?:lcg|LCG|[a-z0-9_]+Lcg|lcg[A-Z0-9_][a-z0-9_]*)\b/ },
  { label: 'crypto random', pattern: /\b(?:randomBytes|randomInt|randomUUID|getRandomValues)\s*\(/ },
]

const FORBIDDEN_TS_CORE_FLOAT_AND_CLOCK_RULES: readonly ForbiddenRule[] = [
  { label: 'Float32Array', pattern: /\bFloat32Array\b/ },
  { label: 'Float64Array', pattern: /\bFloat64Array\b/ },
  { label: 'Math.exp', pattern: /\bMath\.exp\s*\(/ },
  { label: 'Math.sin', pattern: /\bMath\.sin\s*\(/ },
  { label: 'Math.cos', pattern: /\bMath\.cos\s*\(/ },
  { label: 'Math.tanh', pattern: /\bMath\.tanh\s*\(/ },
  { label: 'Math.log', pattern: /\bMath\.log\s*\(/ },
  { label: 'Math.log2', pattern: /\bMath\.log2\s*\(/ },
  { label: 'Math.log1p', pattern: /\bMath\.log1p\s*\(/ },
  { label: 'Math.sqrt', pattern: /\bMath\.sqrt\s*\(/ },
  { label: 'Math.pow', pattern: /\bMath\.pow\s*\(/ },
  { label: 'performance.now', pattern: /\bperformance\.now\s*\(/ },
  { label: 'Date.now', pattern: /\bDate\.now\s*\(/ },
]

const FORBIDDEN_RUST_RULES: readonly ForbiddenRule[] = [
  { label: 'Rust f32', pattern: /\bf32\b/ },
  { label: 'Rust f64', pattern: /\bf64\b/ },
  { label: 'Rust rand crate', pattern: /\brand::/ },
  { label: 'Rust rng', pattern: /\b(?:thread_rng|SmallRng|StdRng)\b/ },
  { label: 'Rust prng', pattern: /\b[a-z0-9_]*(?:xorshift|mulberry32|splitmix|prng)[a-z0-9_]*\b/i },
]

function main(): void {
  const pkgRoot = resolve(dirname(fileURLToPath(import.meta.url)), '..')
  const violations: string[] = []

  // 1. Check top-level directories
  for (const entry of readdirSync(pkgRoot)) {
    if (entry.startsWith('.')) {
      continue
    }
    const full = join(pkgRoot, entry)
    if (statSync(full).isDirectory() && !ALLOWED_TOP_DIRS.has(entry)) {
      violations.push(`Disallowed top-level directory: ${entry}`)
    }
  }

  // 2. Scan TypeScript files under code/, test/, and task/
  const tsFiles: string[] = []
  collectFilesByExt(join(pkgRoot, 'code'), '.ts', tsFiles)
  collectFilesByExt(join(pkgRoot, 'test'), '.ts', tsFiles)
  collectFilesByExt(join(pkgRoot, 'task'), '.ts', tsFiles)

  if (tsFiles.length === 0) {
    violations.push('No TypeScript files found to check')
  }

  const importPattern = /(?:import|export)\s+(?:[^'"]*\s+from\s+)?['"]([^'"]+)['"]/g

  for (const file of tsFiles) {
    const rel = relative(pkgRoot, file)
    const content = readFileSync(file, 'utf8')
    const codeOnly = stripComments(content)

    if (rel !== 'task/check-layers.ts') {
      for (const rule of FORBIDDEN_RANDOMNESS_RULES) {
        const hit = rule.pattern.exec(codeOnly)
        if (hit !== null) {
          violations.push(`Forbidden randomness/PRNG identifier (${rule.label}: '${hit[0]}') found in ${rel}`)
        }
      }
    }

    // Strict discrete purity + zero wall-clock gating in ALL code/**/*.ts
    if (rel.startsWith('code/')) {
      for (const rule of FORBIDDEN_TS_CORE_FLOAT_AND_CLOCK_RULES) {
        const hit = rule.pattern.exec(codeOnly)
        if (hit !== null) {
          violations.push(`Discrete purity violation (${rule.label}: '${hit[0]}') found in ${rel}`)
        }
      }
    }

    let match: RegExpExecArray | null
    importPattern.lastIndex = 0
    while ((match = importPattern.exec(codeOnly)) !== null) {
      const spec = match[1] ?? ''
      if (spec.endsWith('.js') || spec.endsWith('/index')) {
        violations.push(`Forbidden import suffix in ${rel}: '${spec}'`)
      }
      if (rel.startsWith('code/base/')) {
        if (
          spec.includes('../test') ||
          spec.includes('../task') ||
          spec.includes('../agent') ||
          spec.includes('../ecology') ||
          spec.includes('../recurse') ||
          spec.includes('vibe')
        ) {
          violations.push(`Layer violation in ${rel}: '${spec}'`)
        }
      }
    }
  }

  // 3. Scan Rust source files under code/rust/src/
  const rsFiles: string[] = []
  collectFilesByExt(join(pkgRoot, 'code', 'rust', 'src'), '.rs', rsFiles)
  for (const file of rsFiles) {
    const rel = relative(pkgRoot, file)
    const cleanRust = stripRustCommentsAndStrings(readFileSync(file, 'utf8'))
    for (const rule of FORBIDDEN_RUST_RULES) {
      const hit = rule.pattern.exec(cleanRust)
      if (hit !== null) {
        violations.push(`Rust discrete purity violation (${rule.label}: '${hit[0]}') found in ${rel}`)
      }
    }
  }

  // 4. Fail-closed check: every test/verify/*.ts on disk MUST be registered in task/check-verify.ts
  const verifyDir = join(pkgRoot, 'test', 'verify')
  const checkVerifyText = readFileSync(join(pkgRoot, 'task', 'check-verify.ts'), 'utf8')
  const verifySuitesOnDisk = readdirSync(verifyDir)
    .filter(f => f.endsWith('.ts'))
    .sort()
  for (const suiteFile of verifySuitesOnDisk) {
    const relSuite = `test/verify/${suiteFile}`
    if (!checkVerifyText.includes(`'${relSuite}'`) && !checkVerifyText.includes(`"${relSuite}"`)) {
      violations.push(`Unregistered verification suite on disk (missing from task/check-verify.ts): ${relSuite}`)
    }
  }

  if (violations.length > 0) {
    console.error('FAIL check:layers')
    for (const v of violations) {
      console.error(`  - ${v}`)
    }
    process.exit(1)
  }

  console.log(
    `PASS check:layers | ts_files=${tsFiles.length} | rs_files=${rsFiles.length}` +
      ` | verify_suites=${verifySuitesOnDisk.length}/${verifySuitesOnDisk.length} registered` +
      ` | violations=0 | zero_random=true | zero_prng=true | zero_floats_in_code=true | zero_clock_in_code=true`,
  )
}

main()
