/**
 * Audits task/model-table.json against Lean theorem declarations, Statements.lean manifest,
 * TypeScript production modules, registered TypeScript verification suites (verifying the suite
 * actually imports its ts_module), and Rust modules (fail-closed).
 */

import { existsSync, readFileSync } from 'node:fs'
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

function suiteImportsModule(pkgRoot: string, suiteRel: string, tsModuleRel: string): boolean {
  const suiteAbs = join(pkgRoot, suiteRel)
  const moduleAbs = join(pkgRoot, tsModuleRel)
  const relImport = stripTsExtension(relative(dirname(suiteAbs), moduleAbs)).replace(/\\/g, '/')
  const normalizedRel = relImport.startsWith('.') ? relImport : `./${relImport}`
  const suiteText = readFileSync(suiteAbs, 'utf8')
  const moduleBaseName = stripTsExtension(tsModuleRel).split('/').pop() ?? ''

  const importRegex = /from\s+['"]([^'"]+)['"]/g
  let match: RegExpExecArray | null
  while ((match = importRegex.exec(suiteText)) !== null) {
    const spec = match[1] ?? ''
    if (spec === normalizedRel || spec.endsWith(`/${moduleBaseName}`)) {
      return true
    }
  }
  return false
}

function main(): void {
  const pkgRoot = resolve(dirname(fileURLToPath(import.meta.url)), '..')
  const tablePath = join(pkgRoot, 'task', 'model-table.json')
  const table = JSON.parse(readFileSync(tablePath, 'utf8')) as ModelTable
  const statementsText = readFileSync(join(pkgRoot, 'code', 'proof', 'Statements.lean'), 'utf8')
  const checkVerifyText = readFileSync(join(pkgRoot, 'task', 'check-verify.ts'), 'utf8')

  const errors: string[] = []
  let theoremTotal = 0

  if (table.models.length === 0) {
    errors.push('model-table.json has 0 entries')
  }

  for (const m of table.models) {
    const leanRel = join('code', 'proof', `${m.lean_module.replace(/\./g, '/')}.lean`)
    const leanAbs = join(pkgRoot, leanRel)
    if (!existsSync(leanAbs)) {
      errors.push(`Missing Lean module for ${m.id}: ${leanRel}`)
    } else {
      const leanText = readFileSync(leanAbs, 'utf8')
      if (/\bsorry\b/.test(leanText)) {
        errors.push(`Forbidden sorry found in ${leanRel}`)
      }
      if (/\bnative_decide\b/.test(leanText)) {
        errors.push(`Forbidden native_decide found in ${leanRel}`)
      }
      if (/^\s*axiom\s+/m.test(leanText)) {
        errors.push(`Forbidden custom axiom found in ${leanRel}`)
      }
      for (const thm of m.lean_theorems) {
        theoremTotal += 1
        const shortName = thm.includes('.') ? (thm.split('.').pop() ?? thm) : thm
        const declRegex = new RegExp(`\\btheorem\\s+${shortName}\\b`)
        if (!declRegex.test(leanText)) {
          errors.push(`Theorem ${thm} not declared in ${leanRel}`)
        }
        if (!statementsText.includes(`@${thm}`)) {
          errors.push(`Theorem @${thm} missing from code/proof/Statements.lean`)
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
            `Verify suite ${m.verify_suite} for ${m.id} does NOT import its declared ts_module ${m.ts_module}`,
          )
        }
      }
    }

    if (!existsSync(join(pkgRoot, m.rust_module))) {
      errors.push(`Missing Rust module for ${m.id}: ${m.rust_module}`)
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
    `PASS check:model-table | models=${table.models.length} | theorems=${theoremTotal}` +
      ` | all_suites_registered=true | all_suites_import_ts_module=true` +
      ` | sorry=0 | native_decide=0 | custom_axioms=0`,
  )
}

main()
