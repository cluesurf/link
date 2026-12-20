/**
 * Permanent GitHub Markdown MathJax Hygiene Gate (`pnpm check:math`)
 *
 * Scans all tracked Markdown files (excluding build/cache/tmp directories) for
 * GitHub GFM + MathJax rendering hazards:
 *   1. Bare `*` inside `$...$` or `$$...$$` (GFM parses paired `*` as italics,
 *      corrupting expressions like `$p^*$` across a paragraph; use `\ast` instead).
 *   2. `\!` negative thin-space inside math (GitHub Markdown strips the backslash,
 *      rendering literal `!` in equations like `p+!+q`).
 *   3. Raw unescaped `|` inside `$...$` inside GFM pipe tables (breaks table columns;
 *      use `\lvert ... \rvert` or `\mid` instead).
 *   4. Unbalanced single `$` counts on non-display lines.
 *   5. Leading/trailing whitespace directly inside inline `$...$` delimiters.
 */

import { readdirSync, readFileSync, statSync } from 'node:fs'
import { join, relative } from 'node:path'

const ROOT = process.argv[2] ?? process.cwd()
const SKIP_DIRS = new Set(['node_modules', '.git', '.lake', 'tmp', 'dist', 'host', 'target'])

function collectMarkdownFiles(directory: string, out: string[] = []): string[] {
  const entries = readdirSync(directory).sort()
  for (let i = 0; i < entries.length; i += 1) {
    const name = entries[i]!
    if (SKIP_DIRS.has(name)) continue
    const fullPath = join(directory, name)
    const stats = statSync(fullPath)
    if (stats.isDirectory()) {
      collectMarkdownFiles(fullPath, out)
    } else if (name.endsWith('.md')) {
      out.push(fullPath)
    }
  }
  return out
}

const files = collectMarkdownFiles(ROOT)
const violations: string[] = []

for (let f = 0; f < files.length; f += 1) {
  const filePath = files[f]!
  const relPath = relative(ROOT, filePath)
  const lines = readFileSync(filePath, 'utf8').split('\n')
  let inCodeFence = false
  let inDisplayBlock = false

  for (let i = 0; i < lines.length; i += 1) {
    const line = lines[i]!
    const trimmed = line.trim()
    if (trimmed.startsWith('```')) {
      inCodeFence = !inCodeFence
      continue
    }
    if (inCodeFence) continue
    if (trimmed === '$$') {
      inDisplayBlock = !inDisplayBlock
      continue
    }
    if (inDisplayBlock) {
      if (line.includes('\\!')) {
        violations.push(`${relPath}:${i + 1} [backslash_bang_multiline_display] ${trimmed}`)
      }
      if (line.includes('*')) {
        violations.push(`${relPath}:${i + 1} [bare_asterisk_multiline_display] ${trimmed}`)
      }
      continue
    }

    const withoutCode = line.replace(/`[^`]*`/g, (match) => ' '.repeat(match.length))

    const inlineRegex = /(?<!\$)\$(?!\$)([^$\n]+?)(?<!\$)\$(?!\$)/g
    let match: RegExpExecArray | null
    while ((match = inlineRegex.exec(withoutCode)) !== null) {
      const expr = match[1]!
      const hazards: string[] = []
      if (expr.includes('*')) hazards.push('bare_asterisk_inline_math')
      if (expr.includes('\\!')) hazards.push('backslash_bang_inline_math')
      if (trimmed.startsWith('|') && /(?<!\\)\|/.test(expr)) hazards.push('raw_pipe_in_table_math')
      if (/^\s|\s$/.test(expr)) hazards.push('edge_space_in_inline_math')
      if (hazards.length > 0) {
        violations.push(`${relPath}:${i + 1} [${hazards.join(', ')}] $${expr}$`)
      }
    }

    const displayRegex = /\$\$([^$\n]+?)\$\$/g
    while ((match = displayRegex.exec(withoutCode)) !== null) {
      const expr = match[1]!
      const hazards: string[] = []
      if (expr.includes('\\!')) hazards.push('backslash_bang_display_math')
      if (expr.includes('*')) hazards.push('bare_asterisk_display_math')
      if (hazards.length > 0) {
        violations.push(`${relPath}:${i + 1} [${hazards.join(', ')}] $$${expr}$$`)
      }
    }

    const withoutDisplay = withoutCode.replace(/\$\$[^$\n]+?\$\$/g, '')
    const singleDollars = (withoutDisplay.match(/(?<!\\)\$/g) ?? []).length
    if (singleDollars % 2 !== 0) {
      violations.push(`${relPath}:${i + 1} [unbalanced_dollar_count=${singleDollars}] ${trimmed}`)
    }
  }
}

if (violations.length > 0) {
  for (let i = 0; i < violations.length; i += 1) {
    console.error(`FAIL check:math | ${violations[i]}`)
  }
  process.exit(1)
}

console.log(`PASS check:math | markdown_files=${files.length} | hazards=0`)
