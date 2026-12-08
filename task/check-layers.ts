/**
 * Static layer isolation and hygiene checker for @cluesurf/link (fail-closed).
 *
 * Enforces:
 * 1. code/base/ modules never import from test/, task/, or external substrate paths.
 * 2. Zero calls to non-deterministic PRNGs anywhere under code/ or test/.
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

  // 2. Scan TypeScript files under code/ and test/
  const files: string[] = []
  collectTsFiles(join(pkgRoot, 'code'), files)
  collectTsFiles(join(pkgRoot, 'test'), files)
  collectTsFiles(join(pkgRoot, 'task'), files)

  if (files.length === 0) {
    violations.push('No TypeScript files found to check')
  }

  const importPattern = /(?:import|export)\s+(?:[^'"]*\s+from\s+)?['"]([^'"]+)['"]/g
  const nonDeterministicPrng = new RegExp(`\\bMath\\.${'random'}\\s*\\(`)

  for (const file of files) {
    const rel = relative(pkgRoot, file)
    const content = readFileSync(file, 'utf8')

    if (nonDeterministicPrng.test(content)) {
      violations.push(`Non-deterministic PRNG call found in ${rel}`)
    }

    let match: RegExpExecArray | null
    importPattern.lastIndex = 0
    while ((match = importPattern.exec(content)) !== null) {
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

  console.log(`PASS check:layers | files=${files.length} | violations=0`)
}

main()
