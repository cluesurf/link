/**
 * Audits task/model-table.json against Lean theorem declarations, Statements.lean manifest,
 * TypeScript verification suites, and Rust modules (fail-closed).
 */

import { existsSync, readFileSync } from 'node:fs'
import { dirname, join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

interface ModelEntry {
  readonly id: string
  readonly name: string
  readonly group: string
  readonly verdict: 'proved' | 'demonstrated' | 'open'
  readonly lean_module: string
  readonly lean_theorems: readonly string[]
  readonly verify_suite: string
  readonly rust_module: string
}

interface ModelTable {
  readonly schema_version: number
  readonly package_name: string
  readonly models: readonly ModelEntry[]
}

function main(): void {
  const pkgRoot = resolve(dirname(fileURLToPath(import.meta.url)), '..')
  const tablePath = join(pkgRoot, 'task', 'model-table.json')
  const table = JSON.parse(readFileSync(tablePath, 'utf8')) as ModelTable
  const statementsText = readFileSync(join(pkgRoot, 'code', 'proof', 'Statements.lean'), 'utf8')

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

    if (!existsSync(join(pkgRoot, m.verify_suite))) {
      errors.push(`Missing verify suite for ${m.id}: ${m.verify_suite}`)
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
    `PASS check:model-table | models=${table.models.length} | theorems=${theoremTotal} | sorry=0 | native_decide=0 | custom_axioms=0`,
  )
}

main()
