/**
 * Static layer isolation and hygiene checker for @cluesurf/link (fail-closed).
 *
 * Enforces:
 * 1. code/base/ modules never import from test/, task/, or external substrate paths.
 * 2. Zero Math.random calls and zero PRNG identifiers (SeededPrng, xorshift, mulberry32,
 *    splitmix, prng, lcg, crypto random APIs) anywhere under code/, test/, or task/.
 * 3. Zero `.js` import extensions or `/index` import suffixes in TypeScript sources.
 * 4. Every top-level non-hidden directory matches the approved 4-letter vocabulary.
 */

import { readdirSync, readFileSync, statSync } from 'node:fs'
import { dirname, join, relative, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

const ALLOWED_TOP_DIRS = new Set(['code', 'note', 'task', 'test', 'text', 'make', 'view', 'tmp', 'host', 'node_modules'])

function collectTsFiles(dir: string, out: string[]): void {
  for (const entry of readdirSync(dir)) {
    if (entry === 'node_modules' || entry === 'target' || entry === '.lake' || entry === 'host') {
      continue
    }
    const full = join(dir, entry)
    const st = statSync(full)
    if (st.isDirectory()) {
      collectTsFiles(full, out)
    } else if (entry.endsWith('.ts')) {
      out.push(full)
    }
  }
}

/**
 * Strips TypeScript single-line and block comments while preserving string and template
 * literals so documentation comments explaining zero-PRNG guarantees do not trigger
 * false positives while every executable identifier and call is strictly scanned.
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
    if (ch === '\'' || ch === '"' || ch === '`') {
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
  const files: string[] = []
  collectTsFiles(join(pkgRoot, 'code'), files)
  collectTsFiles(join(pkgRoot, 'test'), files)
  collectTsFiles(join(pkgRoot, 'task'), files)

  if (files.length === 0) {
    violations.push('No TypeScript files found to check')
  }

  const importPattern = /(?:import|export)\s+(?:[^'"]*\s+from\s+)?['"]([^'"]+)['"]/g

  for (const file of files) {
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

    let match: RegExpExecArray | null
    importPattern.lastIndex = 0
    while ((match = importPattern.exec(codeOnly)) !== null) {
      const spec = match[1] ?? ''
      if (spec.endsWith('.js') || spec.endsWith('/index')) {
        violations.push(`Forbidden import suffix in ${rel}: '${spec}'`)
      }
      if (rel.startsWith('code/base/')) {
        if (spec.includes('../test') || spec.includes('../task') || spec.includes('vibe')) {
          violations.push(`Layer violation in ${rel}: '${spec}'`)
        }
      }
    }
  }

  if (violations.length > 0) {
    console.error('FAIL check:layers')
    for (const v of violations) {
      console.error(`  - ${v}`)
    }
    process.exit(1)
  }

  console.log(`PASS check:layers | files=${files.length} | violations=0 | zero_random=true | zero_prng=true`)
}

main()
