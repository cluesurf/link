/**
 * Static layer isolation, discrete purity, WGSL/HTML float audit, and suite-registration checker
 * for @cluesurf/link (fail-closed).
 *
 * Enforces:
 * 1. Top-level non-hidden directories match the approved 4-letter vocabulary.
 * 2. code/base/ modules never import from test/, task/, agent/, ecology/, recurse/, metric/,
 *    search/, abstract/, model/, memory/, or vibe.
 * 3. Zero Math.random calls and zero PRNG identifiers anywhere under code/, test/, task/, or code/rust/src/.
 * 4. Strict discrete purity across ALL code/**\/*.ts AND test/verify/*.ts:
 *    ZERO float literals (\d+\.\d+, scientific floats), ZERO Math.*, ZERO Float32Array/Float64Array,
 *    ZERO performance.now / Date.now / new Date / process.hrtime!
 * 5. Strict discrete purity across ALL code/rust/src/*.rs AND WGSL raw strings in code/rust/src/shaders.rs:
 *    ZERO f16/f32/f64/float literals and ZERO rand/PRNG identifiers!
 * 6. Strict discrete purity across <script> solver JS & WGSL in view/link-webgpu-sim.html
 *    and view/discovery-lab.html: ZERO Math.*, Float16/32/64Array, parseFloat, float literals,
 *    or wall-clock calls!
 * 7. Zero `.js` import extensions or `/index` import suffixes in TypeScript sources.
 * 8. 100% of test/verify/*.ts files on disk are registered in task/check-verify.ts.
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

const REGEX_PRECEDING_KEYWORDS = new Set<string>([
  'return',
  'case',
  'throw',
  'in',
  'instanceof',
  'typeof',
  'void',
  'delete',
  'of',
  'yield',
  'await',
  'else',
  'do',
  'new',
])

const REGEX_PRECEDING_CHARS = new Set<string>([
  '(',
  '[',
  '{',
  ',',
  ';',
  ':',
  '?',
  '=',
  '!',
  '&',
  '|',
  '^',
  '~',
  '+',
  '-',
  '*',
  '%',
  '<',
  '>',
])

function canStartRegexLiteral(outputSoFar: string): boolean {
  let j = outputSoFar.length - 1
  while (j >= 0 && /\s/.test(outputSoFar[j]!)) {
    j -= 1
  }
  if (j < 0) {
    return true
  }
  const ch = outputSoFar[j]!
  if (REGEX_PRECEDING_CHARS.has(ch)) {
    // Distinguish ++ / -- (postfix before division) from unary/binary + / -
    if ((ch === '+' || ch === '-') && j > 0 && outputSoFar[j - 1] === ch) {
      return false
    }
    return true
  }
  if (/[A-Za-z0-9_$]/.test(ch)) {
    let start = j
    while (start > 0 && /[A-Za-z0-9_$]/.test(outputSoFar[start - 1]!)) {
      start -= 1
    }
    const word = outputSoFar.slice(start, j + 1)
    return REGEX_PRECEDING_KEYWORDS.has(word)
  }
  return false
}

/**
 * Attempts to scan a JS regex literal starting at `startIdx` (`source[startIdx] === '/'`).
 * Returns the index immediately after the closing `/flags`, or `-1` if not a valid single-line regex.
 */
function tryScanRegexLiteral(source: string, startIdx: number): number {
  const n = source.length
  let j = startIdx + 1
  let inClass = false
  while (j < n) {
    const c = source[j]!
    if (c === '\n' || c === '\r') {
      return -1
    }
    if (c === '\\') {
      j += 2
      continue
    }
    if (c === '[' && !inClass) {
      inClass = true
      j += 1
      continue
    }
    if (c === ']' && inClass) {
      inClass = false
      j += 1
      continue
    }
    if (c === '/' && !inClass) {
      j += 1
      while (j < n && /[A-Za-z]/.test(source[j]!)) {
        j += 1
      }
      return j
    }
    j += 1
  }
  return -1
}

/**
 * Strips JS/TS comments, regex literal bodies, AND string literal bodies (including static
 * template text) while PRESERVING executable expressions inside `${ ... }` template interpolations
 * so float literals, `Math.*`, and clock calls inside code or `${...}` are caught without string
 * or regex quote-parity false positives.
 */
function stripJsCommentsAndStrings(source: string): string {
  let out = ''
  let i = 0
  const n = source.length

  const scanTemplate = (): void => {
    // Assumes opening backtick already consumed
    out += ' '
    while (i < n) {
      const c = source[i]
      if (c === '\\') {
        i += 2
        continue
      }
      if (c === '`') {
        i += 1
        out += ' '
        return
      }
      if (c === '$' && source[i + 1] === '{') {
        i += 2
        out += ' ( '
        let depth = 1
        while (i < n && depth > 0) {
          const ic = source[i]
          const inxt = source[i + 1]
          if (ic === '/' && inxt === '/') {
            i += 2
            while (i < n && source[i] !== '\n') {
              i += 1
            }
            continue
          }
          if (ic === '/' && inxt === '*') {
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
          if (ic === '/' && canStartRegexLiteral(out)) {
            const reEnd = tryScanRegexLiteral(source, i)
            if (reEnd !== -1) {
              i = reEnd
              out += ' _re_ '
              continue
            }
          }
          if (ic === "'" || ic === '"') {
            const q = ic
            i += 1
            while (i < n) {
              const sc = source[i]
              i += 1
              if (sc === '\\' && i < n) {
                i += 1
                continue
              }
              if (sc === q) {
                break
              }
            }
            out += ' _str_ '
            continue
          }
          if (ic === '`') {
            i += 1
            scanTemplate()
            continue
          }
          if (ic === '{') {
            depth += 1
            out += '{'
            i += 1
            continue
          }
          if (ic === '}') {
            depth -= 1
            if (depth === 0) {
              i += 1
              out += ' ) '
              break
            }
            out += '}'
            i += 1
            continue
          }
          out += ic ?? ''
          i += 1
        }
        continue
      }
      if (c === '\n') {
        out += '\n'
      }
      i += 1
    }
  }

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
    if (ch === '/' && canStartRegexLiteral(out)) {
      const reEnd = tryScanRegexLiteral(source, i)
      if (reEnd !== -1) {
        i = reEnd
        out += ' _re_ '
        continue
      }
    }
    if (ch === "'" || ch === '"') {
      const q = ch
      i += 1
      while (i < n) {
        const c = source[i]
        i += 1
        if (c === '\\' && i < n) {
          i += 1
          continue
        }
        if (c === q) {
          break
        }
      }
      out += ' _str_ '
      continue
    }
    if (ch === '`') {
      i += 1
      scanTemplate()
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

/**
 * Extracts raw Rust string literals containing WGSL shader modules from `shaders.rs`,
 * strips WGSL comments, and returns `{ name, body }` entries for float-purity scanning.
 */
function extractWgslRawStringsFromRust(source: string): { readonly label: string; readonly code: string }[] {
  const out: { readonly label: string; readonly code: string }[] = []
  const re = /pub\s+const\s+([A-Z0-9_]+)\s*:\s*&str\s*=\s*r(#+)"([\s\S]*?)"\2\s*;/g
  let m: RegExpExecArray | null
  while ((m = re.exec(source)) !== null) {
    const label = m[1] ?? 'WGSL'
    const rawBody = m[3] ?? ''
    const cleanWgsl = stripComments(rawBody)
    out.push({ label, code: cleanWgsl })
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

const FORBIDDEN_TS_DISCRETE_AND_CLOCK_RULES: readonly ForbiddenRule[] = [
  { label: 'Float16Array', pattern: /\bFloat16Array\b/ },
  { label: 'Float32Array', pattern: /\bFloat32Array\b/ },
  { label: 'Float64Array', pattern: /\bFloat64Array\b/ },
  { label: 'parseFloat', pattern: /\bparseFloat\b/ },
  { label: 'Math.*', pattern: /\bMath\.[A-Za-z_][A-Za-z0-9_]*/ },
  { label: 'decimal float literal', pattern: /(?<![A-Za-z0-9_.])\d+(?:_\d+)*\.\d+(?:_\d+)*\b/ },
  { label: 'leading-dot float literal', pattern: /(?<![A-Za-z0-9_.])\.\d+(?:_\d+)*(?:[eE][+-]?\d+(?:_\d+)*)?\b/ },
  { label: 'scientific float literal', pattern: /(?<![A-Za-z0-9_.])\d+(?:_\d+)*(?:\.(?:\d+(?:_\d+)*)?)?[eE][+-]?\d+(?:_\d+)*\b/ },
  { label: 'trailing-dot float literal', pattern: /(?<![A-Za-z0-9_.])\d+(?:_\d+)*\.(?![.\dA-Za-z_])/ },
  { label: 'NaN', pattern: /\bNaN\b/ },
  { label: 'Infinity', pattern: /\b(?:Infinity|POSITIVE_INFINITY|NEGATIVE_INFINITY)\b/ },
  { label: 'performance.now', pattern: /\bperformance\.now\s*\(/ },
  { label: 'Date.now', pattern: /\bDate\.now\s*\(/ },
  { label: 'new Date', pattern: /\bnew\s+Date\b/ },
  { label: 'process.hrtime', pattern: /\bprocess\.hrtime\b/ },
]

const FORBIDDEN_RUST_RULES: readonly ForbiddenRule[] = [
  { label: 'Rust f16', pattern: /\bf16\b/ },
  { label: 'Rust f32', pattern: /\bf32\b/ },
  { label: 'Rust f64', pattern: /\bf64\b/ },
  { label: 'Rust suffixed float literal', pattern: /(?<![A-Za-z0-9_.])\d[0-9_]*(?:\.\d[0-9_]*)?(?:[eE][+-]?_*\d[0-9_]*)?f(?:16|32|64)\b/ },
  { label: 'Rust decimal float literal', pattern: /(?<![A-Za-z0-9_.])\d[0-9_]*\.\d[0-9_]*(?:[eE][+-]?_*\d[0-9_]*)?\b/ },
  { label: 'Rust trailing-dot float literal', pattern: /(?<![A-Za-z0-9_.])\d[0-9_]*\.(?![.\dA-Za-z_])/ },
  { label: 'Rust scientific float literal', pattern: /(?<![A-Za-z0-9_.])\d[0-9_]*(?:\.(?:\d[0-9_]*)?)?[eE][+-]?_*\d[0-9_]*\b/ },
  { label: 'Rust rand crate', pattern: /\brand::/ },
  { label: 'Rust rng', pattern: /\b(?:thread_rng|SmallRng|StdRng)\b/ },
  { label: 'Rust prng', pattern: /\b[a-z0-9_]*(?:xorshift|mulberry32|splitmix|prng)[a-z0-9_]*\b/i },
]

const FORBIDDEN_WGSL_RULES: readonly ForbiddenRule[] = [
  { label: 'WGSL f16', pattern: /\bf16\b/ },
  { label: 'WGSL f32', pattern: /\bf32\b/ },
  { label: 'WGSL f64', pattern: /\bf64\b/ },
  { label: 'WGSL hex float literal', pattern: /\b0[xX](?:[0-9a-fA-F]+\.[0-9a-fA-F]*|\.[0-9a-fA-F]+|[0-9a-fA-F]+)[pP][+-]?\d+[fh]?\b/ },
  { label: 'WGSL decimal float literal', pattern: /(?<![A-Za-z0-9_.])\d+\.\d+(?:[eE][+-]?\d+)?[fh]?\b/ },
  { label: 'WGSL leading-dot float literal', pattern: /(?<![A-Za-z0-9_.])\.\d+(?:[eE][+-]?\d+)?[fh]?\b/ },
  { label: 'WGSL trailing-dot float literal', pattern: /(?<![A-Za-z0-9_.])\d+\.(?:[eE][+-]?\d+)?[fh]?(?![.\dA-Za-z_])/ },
  { label: 'WGSL scientific float literal', pattern: /(?<![A-Za-z0-9_.])\d+[eE][+-]?\d+[fh]?\b/ },
  { label: 'WGSL suffixed float literal', pattern: /(?<![A-Za-z0-9_.])\d+[fh]\b/ },
  { label: 'WGSL randomness', pattern: /\b(?:random|prng|rand)\b/i },
]

const FORBIDDEN_BASE_IMPORT_PREFIXES: readonly string[] = [
  '../test',
  '../task',
  '../agent',
  '../ecology',
  '../recurse',
  '../metric',
  '../search',
  '../abstract',
  '../model',
  '../memory',
  '../graph',
  '../guide',
  '../evolve',
  '../vm',
  '../science',
  '../discover',
  '../sense',
  '../runtime',
  'vibe',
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
    const codeNoStrings = stripJsCommentsAndStrings(content)

    if (rel !== 'task/check-layers.ts') {
      for (const rule of FORBIDDEN_RANDOMNESS_RULES) {
        const hit = rule.pattern.exec(codeNoStrings)
        if (hit !== null) {
          violations.push(`Forbidden randomness/PRNG identifier (${rule.label}: '${hit[0]}') found in ${rel}`)
        }
      }
    }

    // Strict discrete purity + zero Math.* + zero float literals + zero clock gating in ALL code/**/*.ts AND test/verify/*.ts
    if (rel.startsWith('code/') || rel.startsWith('test/verify/')) {
      for (const rule of FORBIDDEN_TS_DISCRETE_AND_CLOCK_RULES) {
        const hit = rule.pattern.exec(codeNoStrings)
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
        for (const forbidden of FORBIDDEN_BASE_IMPORT_PREFIXES) {
          if (spec.includes(forbidden)) {
            violations.push(`Layer violation in ${rel}: '${spec}' (base cannot depend on '${forbidden}')`)
          }
        }
      }
    }
  }

  // 3. Scan Rust source files under code/rust/src/ AND WGSL raw strings in shaders.rs
  const rsFiles: string[] = []
  collectFilesByExt(join(pkgRoot, 'code', 'rust', 'src'), '.rs', rsFiles)
  let wgslModulesScanned = 0
  for (const file of rsFiles) {
    const rel = relative(pkgRoot, file)
    const rawRust = readFileSync(file, 'utf8')
    const cleanRust = stripRustCommentsAndStrings(rawRust)
    for (const rule of FORBIDDEN_RUST_RULES) {
      const hit = rule.pattern.exec(cleanRust)
      if (hit !== null) {
        violations.push(`Rust discrete purity violation (${rule.label}: '${hit[0]}') found in ${rel}`)
      }
    }
    if (rel === 'code/rust/src/shaders.rs') {
      const wgslBlocks = extractWgslRawStringsFromRust(rawRust)
      wgslModulesScanned += wgslBlocks.length
      if (wgslBlocks.length === 0) {
        violations.push('No WGSL raw strings found in code/rust/src/shaders.rs')
      }
      for (const blk of wgslBlocks) {
        for (const rule of FORBIDDEN_WGSL_RULES) {
          const hit = rule.pattern.exec(blk.code)
          if (hit !== null) {
            violations.push(
              `WGSL discrete purity violation in ${rel} [${blk.label}] (${rule.label}: '${hit[0]}')`,
            )
          }
        }
      }
    }
  }

  // 4. Scan <script> JS in pure-discrete HTML views for Math.* / float literals / clock calls
  const pureHtmlViews: readonly string[] = [
    'view/link-webgpu-sim.html',
    'view/discovery-lab.html',
  ]
  let htmlScriptsScanned = 0
  for (const relView of pureHtmlViews) {
    const viewAbs = join(pkgRoot, relView)
    if (!existsSync(viewAbs)) {
      continue
    }
    const html = readFileSync(viewAbs, 'utf8')
    const scriptRe = /<script\b[^>]*>([\s\S]*?)<\/script>/gi
    let sm: RegExpExecArray | null
    while ((sm = scriptRe.exec(html)) !== null) {
      htmlScriptsScanned += 1
      const scriptBody = sm[1] ?? ''
      const cleanJs = stripJsCommentsAndStrings(scriptBody)
      for (const rule of FORBIDDEN_RANDOMNESS_RULES) {
        const hit = rule.pattern.exec(cleanJs)
        if (hit !== null) {
          violations.push(
            `View randomness/PRNG violation in ${relView} (${rule.label}: '${hit[0]}')`,
          )
        }
      }
      for (const rule of FORBIDDEN_TS_DISCRETE_AND_CLOCK_RULES) {
        const hit = rule.pattern.exec(cleanJs)
        if (hit !== null) {
          violations.push(
            `View discrete purity violation in ${relView} (${rule.label}: '${hit[0]}')`,
          )
        }
      }
      // Also audit embedded WGSL template strings inside HTML view scripts
      const wgslTmplRe = /`([\s\S]*?@compute[\s\S]*?)`/g
      let wm: RegExpExecArray | null
      while ((wm = wgslTmplRe.exec(scriptBody)) !== null) {
        const cleanWgsl = stripComments(wm[1] ?? '')
        for (const rule of FORBIDDEN_WGSL_RULES) {
          const hit = rule.pattern.exec(cleanWgsl)
          if (hit !== null) {
            violations.push(
              `View WGSL discrete purity violation in ${relView} (${rule.label}: '${hit[0]}')`,
            )
          }
        }
      }
    }
  }

  // 5. Fail-closed check: every test/verify/*.ts on disk MUST be registered in task/check-verify.ts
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
      ` | wgsl_modules=${wgslModulesScanned} | html_scripts=${htmlScriptsScanned}` +
      ` | verify_suites=${verifySuitesOnDisk.length}/${verifySuitesOnDisk.length} registered` +
      ` | violations=0 | zero_random=true | zero_prng=true | zero_floats=true | zero_math=true | zero_clock=true`,
  )
}

main()
