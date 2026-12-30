import assert from 'node:assert/strict'
import {
  BASIS_SCALE,
  analyzeOrganizationalScaling,
  computeHerfindahlIndex,
  evaluateOrganizationOutput,
} from '../code/organization/scaling'

// 1. Mosaic Intelligence (diverse specialist ensemble) strictly dominates
// a monolithic uniform team of identical size and base competence.
const mosaicCase = analyzeOrganizationalScaling({
  agentCount: 6n,
  competenceBps: 14000n,
  coordinationGammaBps: 9200n,
  coordinationOverheadBps: 400n,
  specializationDiversityBps: 3500n,
  humanBaselineSkillBps: 10000n,
})
assert.equal(mosaicCase.mosaicDominates, true)
assert.ok(mosaicCase.mosaicOutputBps > mosaicCase.monolithicOutputBps)
assert.equal(mosaicCase.supercooperationRegime, false)

// 2. Phase transition across gamma = 1 (10000 bps): supercooperation (gamma > 1)
// produces markedly higher exact equilibrium HHI concentration than gamma < 1.
const superCoop = analyzeOrganizationalScaling({
  agentCount: 6n,
  competenceBps: 14000n,
  coordinationGammaBps: 12500n,
  coordinationOverheadBps: 400n,
  specializationDiversityBps: 3500n,
  humanBaselineSkillBps: 10000n,
})
assert.equal(superCoop.supercooperationRegime, true)
assert.ok(
  superCoop.equilibriumHerfindahlBps >
    mosaicCase.equilibriumHerfindahlBps + 3000n,
)

// 3. Reorganization wage reversal: rigid substitution lowers wages while
// reorganized complementary orchestration raises wages above baseline.
assert.equal(superCoop.wageReversalOccurred, true)
assert.ok(superCoop.reorganizationWageDeltaBps > 0n)

// 4. Exact rational HHI boundary identities: equal 4-firm = 1/4, monopoly = 1/1.
assert.deepEqual(computeHerfindahlIndex([1n, 1n, 1n, 1n]), {
  numerator: 1n,
  denominator: 4n,
})
assert.deepEqual(computeHerfindahlIndex([10n, 0n, 0n]), {
  numerator: 1n,
  denominator: 1n,
})

// 5. Strict determinism: repeated evaluation returns identical BigInt values.
const repeatA = evaluateOrganizationOutput(8n, 15000n, 11000n, 300n, 2500n)
const repeatB = evaluateOrganizationOutput(8n, 15000n, 11000n, 300n, 2500n)
assert.deepEqual(repeatA, repeatB)
assert.equal(BASIS_SCALE, 10000n)

console.log(
  'PASS organization-scaling: 5/5 exact discrete checks verified',
  JSON.stringify({
    sublinearHhiBps: mosaicCase.equilibriumHerfindahlBps.toString(),
    supercoopHhiBps: superCoop.equilibriumHerfindahlBps.toString(),
    mosaicGainBps: (
      mosaicCase.mosaicOutputBps - mosaicCase.monolithicOutputBps
    ).toString(),
    wageDeltaBps: superCoop.reorganizationWageDeltaBps.toString(),
  }),
)
