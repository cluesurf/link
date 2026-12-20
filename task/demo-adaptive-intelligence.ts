/**
 * Programmatic Realized Adaptive Intelligence Demo (`pnpm demo:intelligence`)
 *
 * Runs `AdaptiveGeneralAgent` live inside the decoupled factored `ConceptUniverse`
 * ("Forge & Beacon") with zero physical coordinates, zero floats, zero PRNGs, and
 * zero pre-programmed transition tables — demonstrating:
 *   1. Cold-start safe exploration + trap avoidance + live `alias_split` on blurry concepts
 *   2. Multi-stage hierarchical subgoal planning (`has_steel` -> `bridge_repaired` -> `beacon_lit`)
 *   3. Distilled optimal skill promotion with consecutive dwell hysteresis
 *   4. Zero-exploration cached skill replay
 *   5. Live world-rule shift (`ignite_primary` -> `ignite_backup`), stale skill eviction,
 *      `shift_reset`, and autonomous recovery
 *   6. Multi-start bounded LRU skill eviction (`capacity = 2` across 3 distinct start states)
 */

import { AdaptiveGeneralAgent } from '../code/base/adaptive-intelligence'
import { type ConceptSlots, createCraftBeaconConceptUniverse } from '../code/base/concept-universe'

const universe = createCraftBeaconConceptUniverse()
const agent = new AdaptiveGeneralAgent<ConceptSlots, string, string>({
  maxSkillCapacity: 2n,
  skillDwellThreshold: 2n,
  maxPlanningExpansions: 128n,
  maxTransitionCacheEntries: 256n,
  subgoalPredicates: universe.subgoalPredicates,
})

console.log('=============================================================================================')
console.log('LINK THEORY: PROGRAMMATIC ADAPTIVE INTELLIGENCE IN A DECOUPLED DISCRETE CONCEPT UNIVERSE')
console.log('=============================================================================================')
console.log('World: Forge & Beacon (factored concept slots, zero physics/floats/PRNGs, maxSkillCapacity=2)')
console.log('---------------------------------------------------------------------------------------------')
console.log('Ep | Scenario                       | Solved | Steps | Exp | Plan | Split | Reset | Traps | Lib | Cached')
console.log('---------------------------------------------------------------------------------------------')

interface RunRow {
  readonly label: string
  readonly start: typeof universe.initialCampState
  readonly regime: 0 | 1
}

const schedule: readonly RunRow[] = [
  { label: 'Camp cold start (aliased mine)', start: universe.initialCampState, regime: 0 },
  { label: 'Camp learned optimal plan', start: universe.initialCampState, regime: 0 },
  { label: 'Camp cached skill replay', start: universe.initialCampState, regime: 0 },
  { label: 'Camp LIVE RULE SHIFT (R0->R1)', start: universe.initialCampState, regime: 1 },
  { label: 'Camp post-shift model refresh', start: universe.initialCampState, regime: 1 },
  { label: 'Camp optimal Regime 1 skill', start: universe.initialCampState, regime: 1 },
  { label: 'Quarry start (dwell 1)', start: universe.initialQuarryState, regime: 1 },
  { label: 'Quarry start (promote #2)', start: universe.initialQuarryState, regime: 1 },
  { label: 'Forge start (dwell 1)', start: universe.initialForgeState, regime: 1 },
  { label: 'Forge start (LRU evict cap=2)', start: universe.initialForgeState, regime: 1 },
]

for (let idx = 0; idx < schedule.length; idx += 1) {
  const row = schedule[idx]!
  universe.setBeaconRegime(row.regime)
  const summary = agent.solveEpisode(universe.environment, row.start, 80n)
  const ep = String(idx + 1).padStart(2, ' ')
  const label = row.label.padEnd(30, ' ')
  const solved = (summary.solved ? 'YES' : 'NO').padEnd(6, ' ')
  const steps = String(summary.actionsTaken.length).padStart(5, ' ')
  const exp = summary.explorationSteps.toString().padStart(3, ' ')
  const plan = summary.plannedSteps.toString().padStart(4, ' ')
  const splits = summary.aliasSplitsTriggered.toString().padStart(5, ' ')
  const resets = summary.shiftResetsTriggered.toString().padStart(5, ' ')
  const traps = summary.trapActionsBlocked.toString().padStart(5, ' ')
  const lib = summary.skillLibrarySize.toString().padStart(3, ' ')
  const cached = summary.usedCachedSkill ? 'YES' : 'no'
  console.log(`${ep} | ${label} | ${solved} | ${steps} | ${exp} | ${plan} | ${splits} | ${resets} | ${traps} | ${lib} | ${cached}`)
}

console.log('---------------------------------------------------------------------------------------------')
console.log(
  `Totals: learningSteps=${agent.totalLearningSteps} | planningExpansions=${agent.totalPlanningExpansions} | aliasSplits=${agent.totalAliasSplits} | shiftResets=${agent.totalShiftResets} | trapsBlocked=${agent.totalTrapActionsBlocked} | finalSkills=${agent.getSkillLibrary().length}/2`,
)
