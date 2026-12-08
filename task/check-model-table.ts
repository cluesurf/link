/**
 * Bidirectional fail-closed audit of task/model-table.json against:
 * 1. Every Lean file in code/proof/Link/*.lean (bidirectional registration + zero sorry/native_decide/axiom/unsafe/partial).
 * 2. code/proof/Statements.lean AND code/proof/Axioms.lean (zero duplicate theorems, 100% coverage).
 * 3. TypeScript production modules and registered verification suites (requiring real value imports, not `import type`-only).
 * 4. Rust modules in code/rust/src/.
 */

import { existsSync, readdirSync, readFileSync, statSync } from 'node:fs'
import { dirname, join, relative, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

interface ModelEntry {
  readonly id: string
  readonly name: string
  readonly group: string
  readonly verdict: 'proved' | 'demonstrated' | 'open'
  readonly lean_module: string
  readonly lean_theorems: readonly string[]
  readonly ts_module: string
  readonly verify_suite: string
  readonly rust_module: string
}

interface ModelTable {
  readonly schema_version: number
  readonly package_name: string
  readonly models: readonly ModelEntry[]
}

function stripTsExtension(relPath: string): string {
  return relPath.endsWith('.ts') ? relPath.slice(0, -3) : relPath
}

function stripTsComments(source: string): string {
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
      const q = ch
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
        if (c === q) {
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
 * Strips Lean 4 line comments (`-- ...`), arbitrarily nested block comments (`/- ... -/`),
 * and string literals (`"..."`) so keyword audits neither miss hidden code nor false-positive on docs/strings.
 */
function stripLeanCommentsAndStrings(source: string): string {
  let out = ''
  let i = 0
  const n = source.length
  let blockDepth = 0

  while (i < n) {
    const ch = source[i]
    const nxt = source[i + 1]

    if (blockDepth > 0) {
      if (ch === '/' && nxt === '-') {
        blockDepth += 1
        i += 2
        continue
      }
      if (ch === '-' && nxt === '/') {
        blockDepth -= 1
        i += 2
        out += ' '
        continue
      }
      if (ch === '\n') {
        out += '\n'
      }
      i += 1
      continue
    }

    if (ch === '/' && nxt === '-') {
      blockDepth = 1
      i += 2
      continue
    }
    if (ch === '-' && nxt === '-') {
      i += 2
      while (i < n && source[i] !== '\n') {
        i += 1
      }
      continue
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
      out += ' "" '
      continue
    }

    out += ch ?? ''
    i += 1
  }

  return out
}

function collectLeanFiles(dir: string, out: string[]): void {
  if (!existsSync(dir)) {
    return
  }
  for (const entry of readdirSync(dir)) {
    if (entry === '.lake' || entry === 'build') {
      continue
    }
    const full = join(dir, entry)
    const st = statSync(full)
    if (st.isDirectory()) {
      collectLeanFiles(full, out)
    } else if (entry.endsWith('.lean')) {
      out.push(full)
    }
  }
}

/**
 * Verifies the verification suite has a genuine runtime VALUE import of `tsModuleRel`
 * (rejecting `import type ...` and `{ type A, type B }`-only imports!).
 */
function suiteImportsModule(pkgRoot: string, suiteRel: string, tsModuleRel: string): boolean {
  const suiteAbs = join(pkgRoot, suiteRel)
  const moduleAbs = join(pkgRoot, tsModuleRel)
  const relImport = stripTsExtension(relative(dirname(suiteAbs), moduleAbs)).replace(/\\/g, '/')
  const normalizedRel = relImport.startsWith('.') ? relImport : `./${relImport}`
  const suiteText = stripTsComments(readFileSync(suiteAbs, 'utf8'))
  const moduleBaseName = stripTsExtension(tsModuleRel).split('/').pop() ?? ''

  const importStmtRegex = /\bimport\s+([\s\S]*?)\s+from\s+['"]([^'"]+)['"]/g
  let match: RegExpExecArray | null
  while ((match = importStmtRegex.exec(suiteText)) !== null) {
    const clause = (match[1] ?? '').trim()
    const spec = match[2] ?? ''
    if (spec !== normalizedRel && !spec.endsWith(`/${moduleBaseName}`)) {
      continue
    }
    // Reject `import type ... from '...'`
    if (/^type\b/.test(clause)) {
      continue
    }
    // If named import block `{ ... }` with no default/namespace binding, ensure at least one non-type binding
    if (clause.startsWith('{') && clause.endsWith('}')) {
      const inner = clause.slice(1, -1)
      const items = inner
        .split(',')
        .map(s => s.trim())
        .filter(s => s.length > 0)
      const hasRuntimeBinding = items.some(item => !/^type\s+/.test(item))
      if (!hasRuntimeBinding) {
        continue
      }
    }
    return true
  }
  return false
}

const FORBIDDEN_LEAN_KEYWORDS: readonly { readonly label: string; readonly pattern: RegExp }[] = [
  { label: 'sorry', pattern: /\bsorry\b/ },
  { label: 'admit', pattern: /\badmit\b/ },
  { label: 'native_decide', pattern: /\bnative_decide\b/ },
  { label: 'axiom', pattern: /\b(?:(?:private|local|scoped|protected)\s+)?axiom\b/ },
  { label: 'unsafe', pattern: /\bunsafe\b/ },
  { label: 'partial', pattern: /\bpartial\b/ },
  { label: 'implemented_by', pattern: /\bimplemented_by\b/ },
  { label: 'extern', pattern: /\bextern\b/ },
]

function main(): void {
  const pkgRoot = resolve(dirname(fileURLToPath(import.meta.url)), '..')
  const tablePath = join(pkgRoot, 'task', 'model-table.json')
  const table = JSON.parse(readFileSync(tablePath, 'utf8')) as ModelTable
  const statementsAbs = join(pkgRoot, 'code', 'proof', 'Statements.lean')
  const axiomsAbs = join(pkgRoot, 'code', 'proof', 'Axioms.lean')
  const checkVerifyText = readFileSync(join(pkgRoot, 'task', 'check-verify.ts'), 'utf8')

  const errors: string[] = []
  let theoremTotal = 0

  if (table.models.length === 0) {
    errors.push('model-table.json has 0 entries')
  }

  if (!existsSync(statementsAbs)) {
    errors.push('Missing code/proof/Statements.lean')
  }
  if (!existsSync(axiomsAbs)) {
    errors.push('Missing code/proof/Axioms.lean')
  }

  const statementsClean = existsSync(statementsAbs)
    ? stripLeanCommentsAndStrings(readFileSync(statementsAbs, 'utf8'))
    : ''
  const axiomsClean = existsSync(axiomsAbs)
    ? stripLeanCommentsAndStrings(readFileSync(axiomsAbs, 'utf8'))
    : ''

  // 1. Scan ALL Lean files under code/proof/ for forbidden keywords (with nested comment stripping)
  const allLeanFiles: string[] = []
  collectLeanFiles(join(pkgRoot, 'code', 'proof'), allLeanFiles)
  allLeanFiles.sort()
  for (const leanFile of allLeanFiles) {
    const leanRel = relative(pkgRoot, leanFile)
    const cleaned = stripLeanCommentsAndStrings(readFileSync(leanFile, 'utf8'))
    for (const rule of FORBIDDEN_LEAN_KEYWORDS) {
      const hit = rule.pattern.exec(cleaned)
      if (hit !== null) {
        errors.push(`Forbidden Lean keyword (${rule.label}: '${hit[0].trim()}') in ${leanRel}`)
      }
    }
  }

  // 2. Check for duplicate theorem names across Statements.lean and Axioms.lean
  const seenModelTheorems = new Set<string>()
  const registeredLeanModules = new Set<string>()

  for (const m of table.models) {
    registeredLeanModules.add(m.lean_module)
    const leanRel = join('code', 'proof', `${m.lean_module.replace(/\./g, '/')}.lean`)
    const leanAbs = join(pkgRoot, leanRel)
    if (!existsSync(leanAbs)) {
      errors.push(`Missing Lean module for ${m.id}: ${leanRel}`)
    } else {
      const leanClean = stripLeanCommentsAndStrings(readFileSync(leanAbs, 'utf8'))
      for (const thm of m.lean_theorems) {
        theoremTotal += 1
        if (seenModelTheorems.has(thm)) {
          errors.push(`Duplicate theorem name '${thm}' in task/model-table.json`)
        }
        seenModelTheorems.add(thm)

        const escapeRegex = (s: string): string => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')
        const shortName = thm.includes('.') ? (thm.split('.').pop() ?? thm) : thm
        const declRegex = new RegExp(`\\btheorem\\s+${escapeRegex(shortName)}(?![A-Za-z0-9_'])`)
        if (!declRegex.test(leanClean)) {
          errors.push(`Theorem ${thm} not declared in ${leanRel}`)
        }
        const escapedThm = escapeRegex(thm)
        const stmtToken = `@${thm}`
        const stmtRegex = new RegExp(`@${escapedThm}(?![A-Za-z0-9_'.])`, 'g')
        const stmtMatches = [...statementsClean.matchAll(stmtRegex)].length
        if (stmtMatches === 0) {
          errors.push(`Theorem ${stmtToken} missing from code/proof/Statements.lean`)
        } else if (stmtMatches > 1) {
          errors.push(`Duplicate theorem ${stmtToken} in code/proof/Statements.lean (${stmtMatches}x)`)
        }

        const axiomPrintRegex = new RegExp(`#print\\s+axioms\\s+${escapedThm}(?![A-Za-z0-9_'.])`, 'g')
        const axiomPrintCount = [...axiomsClean.matchAll(axiomPrintRegex)].length
        if (axiomPrintCount === 0) {
          errors.push(`Theorem ${thm} missing '#print axioms ${thm}' in code/proof/Axioms.lean`)
        } else if (axiomPrintCount > 1) {
          errors.push(`Duplicate '#print axioms ${thm}' in code/proof/Axioms.lean`)
        }
        const metaAuditRegex = new RegExp(`\`\`${escapedThm}(?![A-Za-z0-9_'.])`)
        if (!metaAuditRegex.test(axiomsClean)) {
          errors.push(`Theorem ${thm} missing from MetaM audit list in code/proof/Axioms.lean`)
        }
      }
    }

    if (!m.ts_module || !existsSync(join(pkgRoot, m.ts_module))) {
      errors.push(`Missing ts_module for ${m.id}: ${m.ts_module ?? 'undefined'}`)
    }

    if (!existsSync(join(pkgRoot, m.verify_suite))) {
      errors.push(`Missing verify suite for ${m.id}: ${m.verify_suite}`)
    } else {
      if (
        !checkVerifyText.includes(`'${m.verify_suite}'`) &&
        !checkVerifyText.includes(`"${m.verify_suite}"`)
      ) {
        errors.push(`Verify suite ${m.verify_suite} for ${m.id} is NOT registered in task/check-verify.ts`)
      }
      if (m.ts_module && existsSync(join(pkgRoot, m.ts_module))) {
        if (!suiteImportsModule(pkgRoot, m.verify_suite, m.ts_module)) {
          errors.push(
            `Verify suite ${m.verify_suite} for ${m.id} does NOT runtime-import its declared ts_module ${m.ts_module}`,
          )
        }
      }
    }

    if (!existsSync(join(pkgRoot, m.rust_module))) {
      errors.push(`Missing Rust module for ${m.id}: ${m.rust_module}`)
    }
  }

  // 3. Bidirectional check: EVERY .lean file in code/proof/Link/ MUST be registered in model-table.json
  const linkProofDir = join(pkgRoot, 'code', 'proof', 'Link')
  if (existsSync(linkProofDir)) {
    const linkFiles = readdirSync(linkProofDir)
      .filter(f => f.endsWith('.lean'))
      .sort()
    for (const file of linkFiles) {
      const modName = `Link.${file.slice(0, -5)}`
      if (!registeredLeanModules.has(modName)) {
        errors.push(`Unregistered Lean module on disk (missing from task/model-table.json): ${modName}`)
      }
    }
  }

  if (errors.length > 0) {
    console.error('FAIL check:model-table')
    for (const err of errors) {
      console.error(`  - ${err}`)
    }
    process.exit(1)
  }

  console.log(
    `PASS check:model-table | models=${table.models.length} | lean_files_scanned=${allLeanFiles.length}` +
      ` | theorems=${theoremTotal} | statements_and_axioms_synced=true | bidirectional_lean=true` +
      ` | all_suites_registered=true | runtime_imports_verified=true` +
      ` | sorry=0 | admit=0 | native_decide=0 | custom_axioms=0 | unsafe=0 | partial=0 | implemented_by=0 | extern=0`,
  )
}

main()
