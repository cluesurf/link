/**
 * Action-Conditioned Latent World Model (V-JEPA 2 + LeJEPA anti-collapse),
 * Crutchfield Computational Mechanics Causal-State Reconstruction (CSSR),
 * and Exact Behavioral Bisimulation Quotient Reduction.
 *
 * Zero external dependencies. Strictly deterministic across every execution.
 */

export interface LatentWorldModelConfig {
  readonly obsDim: number
  readonly latentDim: number
  readonly actionCount: number
  readonly encoderHiddenDim?: number
  readonly predictorHiddenDim?: number
  readonly headHiddenDim?: number
  readonly seed?: number
  readonly enableAntiCollapse?: boolean
  readonly lambdaPred?: number
  readonly lambdaVar?: number
  readonly lambdaCov?: number
  readonly lambdaSigreg?: number
  readonly sigregSliceCount?: number
  readonly varianceTarget?: number
  readonly weightDecay?: number
  readonly learningRate?: number
}

export interface LatentTransition {
  readonly obs: readonly number[]
  readonly action: number
  readonly nextObs: readonly number[]
  readonly reachablePair?: {
    readonly targetObs: readonly number[]
    readonly reachable: boolean
    readonly distance?: number
  }
}

export interface ReachabilitySample {
  readonly fromObs: readonly number[]
  readonly toObs: readonly number[]
  readonly reachable: boolean
  readonly distance?: number
}

export interface WorldModelTrainingMetrics {
  readonly epochs: number
  readonly initialPredLoss: number
  readonly finalPredLoss: number
  readonly normalizedPredError: number
  readonly varianceLoss: number
  readonly covarianceLoss: number
  readonly sigregLoss: number
  readonly inverseAccuracy: number
  readonly reachabilityAccuracy: number
  readonly meanUncertaintyInDist: number
  readonly embeddingDiagnostics: EmbeddingDiagnostics
}

export interface EmbeddingDiagnostics {
  readonly sampleCount: number
  readonly latentDim: number
  readonly meanStd: number
  readonly minStd: number
  readonly maxStd: number
  readonly offDiagCovNorm: number
  readonly sigregDiscrepancy: number
  readonly eigenvalues: readonly number[]
  readonly effectiveRank: number
  readonly activeDimensions: number
  readonly isCollapsed: boolean
}

export interface InverseDynamicsPrediction {
  readonly predictedAction: number
  readonly probabilities: readonly number[]
  readonly confidence: number
}

export interface ReachabilityPrediction {
  readonly probability: number
  readonly reachable: boolean
  readonly estimatedDistance: number
}

export interface UncertaintyEstimate {
  readonly totalUncertainty: number
  readonly predictedResidual: number
  readonly epistemicDistance: number
}

export interface MpcPlanResult {
  readonly actions: readonly number[]
  readonly predictedLatents: readonly (readonly number[])[]
  readonly terminalDistance: number
  readonly meanReachability: number
  readonly totalUncertainty: number
  readonly horizonUsed: number
  readonly candidatesEvaluated: number
}

export interface MpcPlanOptions {
  readonly horizon: number
  readonly beamWidth?: number
  readonly goalTolerance?: number
  readonly uncertaintyWeight?: number
  readonly reachabilityWeight?: number
}

function buildDeterministicUnitSlices(dim: number, count: number): number[][] {
  const slices: number[][] = []
  const addNormalized = (raw: number[]): void => {
    let normSq = 0
    for (let j = 0; j < dim; j += 1) {
      const v = raw[j] ?? 0
      normSq += v * v
    }
    if (normSq <= 1e-12) {
      return
    }
    const inv = 1 / Math.sqrt(normSq)
    slices.push(raw.map(v => v * inv))
  }

  // 1. Canonical orthogonal coordinate basis e_0 .. e_{d-1}
  for (let j = 0; j < dim && slices.length < count; j += 1) {
    const v = new Array<number>(dim).fill(0)
    v[j] = 1
    addNormalized(v)
  }

  // 2. Exact Sylvester Walsh-Hadamard basis rows H[r, c] = (-1)^{popcount(r & c)}
  let pow2 = 1
  while (pow2 < dim) {
    pow2 <<= 1
  }
  for (let row = 0; row < pow2 && slices.length < count; row += 1) {
    const v = new Array<number>(dim)
    for (let col = 0; col < dim; col += 1) {
      let bits = row & col
      let parity = 0
      while (bits > 0) {
        parity ^= bits & 1
        bits >>>= 1
      }
      v[col] = parity === 0 ? 1 : -1
    }
    addNormalized(v)
  }

  // 3. Pairwise orthogonal diagonals (e_i + e_j)/sqrt(2) and (e_i - e_j)/sqrt(2)
  for (let i = 0; i < dim && slices.length < count; i += 1) {
    for (let j = i + 1; j < dim && slices.length < count; j += 1) {
      const vp = new Array<number>(dim).fill(0)
      vp[i] = 1
      vp[j] = 1
      addNormalized(vp)
      if (slices.length < count) {
        const vm = new Array<number>(dim).fill(0)
        vm[i] = 1
        vm[j] = -1
        addNormalized(vm)
      }
    }
  }

  // 4. Deterministic trigonometric spherical directions for any extra slices
  let idx = 1
  while (slices.length < count) {
    const v = new Array<number>(dim)
    for (let j = 0; j < dim; j += 1) {
      const ang = Math.PI * (idx * 0.618033988749895 * (j + 1) + (j + 0.5) / (dim + 1))
      v[j] = Math.cos(ang)
    }
    addNormalized(v)
    idx += 1
  }
  return slices
}

interface DenseLayer {
  readonly inDim: number
  readonly outDim: number
  readonly weights: Float64Array
  readonly bias: Float64Array
  readonly gradW: Float64Array
  readonly gradB: Float64Array
  readonly mW: Float64Array
  readonly vW: Float64Array
  readonly mB: Float64Array
  readonly vB: Float64Array
}

function createDenseLayer(
  inDim: number,
  outDim: number,
  layerOrdinal: number,
  phaseSeed: number,
  scale = 1,
): DenseLayer {
  const weights = new Float64Array(outDim * inDim)
  const bias = new Float64Array(outDim)
  const limit = scale * Math.sqrt(2 / (inDim + outDim))
  const phase = (Math.abs(phaseSeed) % 97) * 0.031 + layerOrdinal * 0.618033988749895
  const normDen = Math.max(inDim, outDim) + 1
  for (let r = 0; r < outDim; r += 1) {
    for (let c = 0; c < inDim; c += 1) {
      // Exact algebraic DCT-II + golden-angle orthogonal harmonic basis (zero PRNG)
      const k1 = ((r + 0.5) * (c + 0.5) * Math.PI) / normDen
      const k2 = ((r + 1) * 1.618033988749895 + (c + 1) * 1.324717957244746 + phase) * Math.PI
      const val = 0.7 * Math.cos(k1 + phase) + 0.5 * Math.sin(k2)
      weights[r * inDim + c] = val * limit
    }
  }
  return {
    inDim,
    outDim,
    weights,
    bias,
    gradW: new Float64Array(outDim * inDim),
    gradB: new Float64Array(outDim),
    mW: new Float64Array(outDim * inDim),
    vW: new Float64Array(outDim * inDim),
    mB: new Float64Array(outDim),
    vB: new Float64Array(outDim),
  }
}

function zeroGrads(layer: DenseLayer): void {
  layer.gradW.fill(0)
  layer.gradB.fill(0)
}

function forwardLinear(layer: DenseLayer, input: readonly number[]): number[] {
  const out = new Array<number>(layer.outDim)
  for (let r = 0; r < layer.outDim; r += 1) {
    let acc = layer.bias[r] ?? 0
    const rowOff = r * layer.inDim
    for (let c = 0; c < layer.inDim; c += 1) {
      acc += (layer.weights[rowOff + c] ?? 0) * (input[c] ?? 0)
    }
    out[r] = acc
  }
  return out
}

function backwardLinear(
  layer: DenseLayer,
  input: readonly number[],
  gradOut: readonly number[],
): number[] {
  const gradIn = new Array<number>(layer.inDim).fill(0)
  for (let r = 0; r < layer.outDim; r += 1) {
    const go = gradOut[r] ?? 0
    layer.gradB[r] = (layer.gradB[r] ?? 0) + go
    const rowOff = r * layer.inDim
    for (let c = 0; c < layer.inDim; c += 1) {
      const idx = rowOff + c
      layer.gradW[idx] = (layer.gradW[idx] ?? 0) + go * (input[c] ?? 0)
      gradIn[c] = (gradIn[c] ?? 0) + go * (layer.weights[idx] ?? 0)
    }
  }
  return gradIn
}

function adamStep(
  layer: DenseLayer,
  step: number,
  lr: number,
  weightDecay: number,
  eps = 1e-6,
): void {
  const beta1 = 0.9
  const beta2 = 0.999
  const corr1 = 1 - Math.pow(beta1, step)
  const corr2 = 1 - Math.pow(beta2, step)
  const maxGradNorm = 5

  for (let i = 0; i < layer.weights.length; i += 1) {
    let g = (layer.gradW[i] ?? 0) + weightDecay * (layer.weights[i] ?? 0)
    if (g > maxGradNorm) {
      g = maxGradNorm
    } else if (g < -maxGradNorm) {
      g = -maxGradNorm
    }
    const m = beta1 * (layer.mW[i] ?? 0) + (1 - beta1) * g
    const v = beta2 * (layer.vW[i] ?? 0) + (1 - beta2) * g * g
    layer.mW[i] = m
    layer.vW[i] = v
    const mHat = m / corr1
    const vHat = v / corr2
    layer.weights[i] = (layer.weights[i] ?? 0) - (lr * mHat) / (Math.sqrt(vHat) + eps)
  }

  for (let i = 0; i < layer.bias.length; i += 1) {
    let g = layer.gradB[i] ?? 0
    if (g > maxGradNorm) {
      g = maxGradNorm
    } else if (g < -maxGradNorm) {
      g = -maxGradNorm
    }
    const m = beta1 * (layer.mB[i] ?? 0) + (1 - beta1) * g
    const v = beta2 * (layer.vB[i] ?? 0) + (1 - beta2) * g * g
    layer.mB[i] = m
    layer.vB[i] = v
    const mHat = m / corr1
    const vHat = v / corr2
    layer.bias[i] = (layer.bias[i] ?? 0) - (lr * mHat) / (Math.sqrt(vHat) + eps)
  }
}

function applyTanh(v: readonly number[]): number[] {
  return v.map(x => Math.tanh(x))
}

function backwardTanh(postAct: readonly number[], gradOut: readonly number[]): number[] {
  return gradOut.map((g, i) => {
    const t = postAct[i] ?? 0
    return g * (1 - t * t)
  })
}

function sigmoid(x: number): number {
  if (x >= 0) {
    const e = Math.exp(-x)
    return 1 / (1 + e)
  }
  const e = Math.exp(x)
  return e / (1 + e)
}

function softplus(x: number): number {
  if (x > 25) {
    return x
  }
  if (x < -25) {
    return Math.exp(x)
  }
  return Math.log1p(Math.exp(x))
}

function softmax(logits: readonly number[]): number[] {
  let maxVal = Number.NEGATIVE_INFINITY
  for (const x of logits) {
    if (x > maxVal) {
      maxVal = x
    }
  }
  const exps = logits.map(x => Math.exp(x - maxVal))
  const sum = exps.reduce((a, b) => a + b, 0)
  return exps.map(e => e / (sum > 0 ? sum : 1))
}

function squaredL2(a: readonly number[], b: readonly number[]): number {
  let acc = 0
  for (let i = 0; i < a.length; i += 1) {
    const d = (a[i] ?? 0) - (b[i] ?? 0)
    acc += d * d
  }
  return acc
}

function l2Distance(a: readonly number[], b: readonly number[]): number {
  return Math.sqrt(squaredL2(a, b))
}

function concatAction(latent: readonly number[], action: number, actionCount: number): number[] {
  const out = new Array<number>(latent.length + actionCount).fill(0)
  for (let i = 0; i < latent.length; i += 1) {
    out[i] = latent[i] ?? 0
  }
  if (action >= 0 && action < actionCount) {
    out[latent.length + action] = 1
  }
  return out
}

function concatPairFeatures(zFrom: readonly number[], zTo: readonly number[]): number[] {
  const d = zFrom.length
  const out = new Array<number>(3 * d)
  for (let i = 0; i < d; i += 1) {
    const a = zFrom[i] ?? 0
    const b = zTo[i] ?? 0
    out[i] = a
    out[d + i] = b
    out[2 * d + i] = b - a
  }
  return out
}

/**
 * Exact Jacobi symmetric eigenvalue solver for small dense covariance matrices.
 * Returns eigenvalues sorted in descending order.
 */
export function symmetricEigenvalues(matrix: readonly (readonly number[])[]): number[] {
  const n = matrix.length
  if (n === 0) {
    return []
  }
  const a: number[][] = matrix.map(row => [...row])
  const maxSweeps = 64 * n * n

  for (let iter = 0; iter < maxSweeps; iter += 1) {
    let p = 0
    let q = 1
    let maxOff = 0
    for (let i = 0; i < n; i += 1) {
      const rowI = a[i]
      if (rowI === undefined) {
        continue
      }
      for (let j = i + 1; j < n; j += 1) {
        const val = Math.abs(rowI[j] ?? 0)
        if (val > maxOff) {
          maxOff = val
          p = i
          q = j
        }
      }
    }
    if (maxOff < 1e-12) {
      break
    }

    const rowP = a[p]
    const rowQ = a[q]
    if (rowP === undefined || rowQ === undefined) {
      break
    }
    const app = rowP[p] ?? 0
    const aqq = rowQ[q] ?? 0
    const apq = rowP[q] ?? 0

    const tau = (aqq - app) / (2 * apq)
    const t = tau >= 0 ? 1 / (tau + Math.sqrt(1 + tau * tau)) : -1 / (-tau + Math.sqrt(1 + tau * tau))
    const c = 1 / Math.sqrt(1 + t * t)
    const s = t * c

    for (let k = 0; k < n; k += 1) {
      if (k === p || k === q) {
        continue
      }
      const rowK = a[k]
      if (rowK === undefined) {
        continue
      }
      const akp = rowK[p] ?? 0
      const akq = rowK[q] ?? 0
      const newKp = c * akp - s * akq
      const newKq = s * akp + c * akq
      rowK[p] = newKp
      rowP[k] = newKp
      rowK[q] = newKq
      rowQ[k] = newKq
    }

    rowP[p] = app - t * apq
    rowQ[q] = aqq + t * apq
    rowP[q] = 0
    rowQ[p] = 0
  }

  const eigvals: number[] = []
  for (let i = 0; i < n; i += 1) {
    const val = a[i]?.[i] ?? 0
    eigvals.push(val > 0 ? val : 0)
  }
  eigvals.sort((x, y) => y - x)
  return eigvals
}

// Gauss-Hermite-like positive frequency grid for Epps-Pulley 1D characteristic-function SIGReg
const EPPS_PULLEY_FREQS: readonly { readonly t: number; readonly w: number }[] = [
  { t: 0.4, w: 0.35 },
  { t: 0.8, w: 0.30 },
  { t: 1.3, w: 0.20 },
  { t: 1.9, w: 0.10 },
  { t: 2.6, w: 0.05 },
]

interface AntiCollapseStats {
  readonly varLoss: number
  readonly covLoss: number
  readonly sigregLoss: number
  readonly gradZ: number[][]
}

function computeAntiCollapseLossAndGrads(
  latents: readonly (readonly number[])[],
  unitSlices: readonly (readonly number[])[],
  varianceTarget: number,
  lambdaVar: number,
  lambdaCov: number,
  lambdaSigreg: number,
): AntiCollapseStats {
  const n = latents.length
  const d = latents[0]?.length ?? 0
  const gradZ: number[][] = Array.from({ length: n }, () => new Array<number>(d).fill(0))
  if (n < 2 || d === 0) {
    return { varLoss: 0, covLoss: 0, sigregLoss: 0, gradZ }
  }

  // Mean and centered embeddings
  const mean = new Array<number>(d).fill(0)
  for (let i = 0; i < n; i += 1) {
    const zi = latents[i]
    if (zi === undefined) {
      continue
    }
    for (let j = 0; j < d; j += 1) {
      mean[j] = (mean[j] ?? 0) + (zi[j] ?? 0)
    }
  }
  for (let j = 0; j < d; j += 1) {
    mean[j] = (mean[j] ?? 0) / n
  }

  const centered: number[][] = Array.from({ length: n }, (_, i) => {
    const zi = latents[i]
    return Array.from({ length: d }, (__, j) => (zi?.[j] ?? 0) - (mean[j] ?? 0))
  })

  // 1. VICReg variance hinge: (1/d) sum_j max(0, gamma - std_j)^2
  const eps = 1e-6
  let varLoss = 0
  for (let j = 0; j < d; j += 1) {
    let varAcc = 0
    for (let i = 0; i < n; i += 1) {
      const c = centered[i]?.[j] ?? 0
      varAcc += c * c
    }
    const std = Math.sqrt(varAcc / n + eps)
    const gap = varianceTarget - std
    if (gap > 0) {
      varLoss += (gap * gap) / d
      const coeff = (-2 * lambdaVar * gap) / (d * n * std)
      for (let i = 0; i < n; i += 1) {
        const gRow = gradZ[i]
        const c = centered[i]?.[j] ?? 0
        if (gRow !== undefined) {
          gRow[j] = (gRow[j] ?? 0) + coeff * c
        }
      }
    }
  }

  // 2. VICReg off-diagonal covariance penalty: (1/d) sum_{j != k} C_{jk}^2
  const cov: number[][] = Array.from({ length: d }, () => new Array<number>(d).fill(0))
  for (let j = 0; j < d; j += 1) {
    for (let k = j; k < d; k += 1) {
      let acc = 0
      for (let i = 0; i < n; i += 1) {
        acc += (centered[i]?.[j] ?? 0) * (centered[i]?.[k] ?? 0)
      }
      const val = acc / n
      const rowJ = cov[j]
      const rowK = cov[k]
      if (rowJ !== undefined) {
        rowJ[k] = val
      }
      if (rowK !== undefined) {
        rowK[j] = val
      }
    }
  }

  let covLoss = 0
  for (let j = 0; j < d; j += 1) {
    for (let k = 0; k < d; k += 1) {
      if (j === k) {
        continue
      }
      const cjk = cov[j]?.[k] ?? 0
      covLoss += (cjk * cjk) / d
      const coeff = (4 * lambdaCov * cjk) / (d * n)
      for (let i = 0; i < n; i += 1) {
        const gRow = gradZ[i]
        const cik = centered[i]?.[k] ?? 0
        if (gRow !== undefined) {
          gRow[j] = (gRow[j] ?? 0) + coeff * cik
        }
      }
    }
  }

  // 3. LeJEPA SIGReg: 1D standard-normal N(0, 1) moment + Epps-Pulley CF matching along unit slices
  let sigregLoss = 0
  const mCount = unitSlices.length
  if (mCount > 0) {
    const sliceScale = 1 / mCount
    for (let m = 0; m < mCount; m += 1) {
      const u = unitSlices[m]
      if (u === undefined) {
        continue
      }
      const proj = new Array<number>(n)
      let m1 = 0
      let m2 = 0
      for (let i = 0; i < n; i += 1) {
        const zi = latents[i]
        let p = 0
        for (let j = 0; j < d; j += 1) {
          p += (u[j] ?? 0) * (zi?.[j] ?? 0)
        }
        proj[i] = p
        m1 += p
        m2 += p * p
      }
      m1 /= n
      m2 /= n

      const momentLoss = m1 * m1 + (m2 - 1) * (m2 - 1)
      let epLoss = 0
      const dProj = new Array<number>(n).fill(0)

      for (let i = 0; i < n; i += 1) {
        const p = proj[i] ?? 0
        dProj[i] = (2 / n) * m1 + (4 / n) * (m2 - 1) * p
      }

      for (const freq of EPPS_PULLEY_FREQS) {
        const target = Math.exp(-0.5 * freq.t * freq.t)
        let cosMean = 0
        let sinMean = 0
        for (let i = 0; i < n; i += 1) {
          const ang = freq.t * (proj[i] ?? 0)
          cosMean += Math.cos(ang)
          sinMean += Math.sin(ang)
        }
        cosMean /= n
        sinMean /= n
        const diffC = cosMean - target
        epLoss += freq.w * (diffC * diffC + sinMean * sinMean)
        const pre = (2 * freq.w * freq.t) / n
        for (let i = 0; i < n; i += 1) {
          const ang = freq.t * (proj[i] ?? 0)
          dProj[i] = (dProj[i] ?? 0) + pre * (-diffC * Math.sin(ang) + sinMean * Math.cos(ang))
        }
      }

      sigregLoss += sliceScale * (momentLoss + epLoss)
      if (lambdaSigreg > 0) {
        const totalCoeff = lambdaSigreg * sliceScale
        for (let i = 0; i < n; i += 1) {
          const dp = (dProj[i] ?? 0) * totalCoeff
          const gRow = gradZ[i]
          if (gRow !== undefined) {
            for (let j = 0; j < d; j += 1) {
              gRow[j] = (gRow[j] ?? 0) + dp * (u[j] ?? 0)
            }
          }
        }
      }
    }
  }

  return { varLoss, covLoss, sigregLoss, gradZ }
}

/**
 * Action-Conditioned Latent World Model inspired by V-JEPA 2 and LeJEPA:
 * - Nonlinear encoder z = E(x)
 * - Action-conditioned forward predictor z_hat_{t+1} = F(z_t, a_t)
 * - Inverse dynamics head a_hat = Inv(z_t, z_{t+1})
 * - Asymmetric reachability head R(z_from, z_to)
 * - Calibrated predictive + epistemic uncertainty head U(z_t, a_t)
 * - Deterministic LeJEPA SIGReg + VICReg anti-collapse regularization
 * - Latent-space Model-Predictive Control (planMpc)
 */
export class LatentWorldModel {
  readonly obsDim: number
  readonly latentDim: number
  readonly actionCount: number
  readonly enableAntiCollapse: boolean

  private readonly lambdaPred: number
  private readonly lambdaVar: number
  private readonly lambdaCov: number
  private readonly lambdaSigreg: number
  private readonly varianceTarget: number
  private readonly weightDecay: number
  private readonly learningRate: number

  private readonly enc1: DenseLayer
  private readonly enc2: DenseLayer
  private readonly fwd1: DenseLayer
  private readonly fwd2: DenseLayer
  private readonly inv1: DenseLayer
  private readonly inv2: DenseLayer
  private readonly reach1: DenseLayer
  private readonly reach2: DenseLayer
  private readonly unc1: DenseLayer
  private readonly unc2: DenseLayer

  private readonly sigregSlices: readonly (readonly number[])[]
  private latentAnchors: (readonly number[])[] = []
  private latentMean: number[]
  private latentInvVar: number[]
  private trainStep = 0

  constructor(config: LatentWorldModelConfig) {
    this.obsDim = config.obsDim
    this.latentDim = config.latentDim
    this.actionCount = config.actionCount
    this.enableAntiCollapse = config.enableAntiCollapse ?? true
    this.lambdaPred = config.lambdaPred ?? 1.0
    this.lambdaVar = this.enableAntiCollapse ? (config.lambdaVar ?? 2.0) : 0
    this.lambdaCov = this.enableAntiCollapse ? (config.lambdaCov ?? 1.0) : 0
    this.lambdaSigreg = this.enableAntiCollapse ? (config.lambdaSigreg ?? 1.5) : 0
    this.varianceTarget = config.varianceTarget ?? 1.0
    this.weightDecay = config.weightDecay ?? 1e-3
    this.learningRate = config.learningRate ?? 0.015

    const encHidden = config.encoderHiddenDim ?? Math.max(16, this.latentDim * 4)
    const predHidden = config.predictorHiddenDim ?? Math.max(24, this.latentDim * 6)
    const headHidden = config.headHiddenDim ?? Math.max(16, this.latentDim * 4)
    const phaseSeed = config.seed ?? 1337

    this.enc1 = createDenseLayer(this.obsDim, encHidden, 1, phaseSeed, 1.0)
    this.enc2 = createDenseLayer(encHidden, this.latentDim, 2, phaseSeed, 0.8)

    this.fwd1 = createDenseLayer(this.latentDim + this.actionCount, predHidden, 3, phaseSeed, 0.8)
    this.fwd2 = createDenseLayer(predHidden, this.latentDim, 4, phaseSeed, 0.5)

    this.inv1 = createDenseLayer(this.latentDim * 3, headHidden, 5, phaseSeed, 0.9)
    this.inv2 = createDenseLayer(headHidden, this.actionCount, 6, phaseSeed, 0.8)

    this.reach1 = createDenseLayer(this.latentDim * 3, headHidden, 7, phaseSeed, 0.9)
    this.reach2 = createDenseLayer(headHidden, 2, 8, phaseSeed, 0.8)

    this.unc1 = createDenseLayer(this.latentDim + this.actionCount, headHidden, 9, phaseSeed, 0.8)
    this.unc2 = createDenseLayer(headHidden, 1, 10, phaseSeed, 0.5)

    const sliceCount = config.sigregSliceCount ?? Math.max(16, this.latentDim * 4)
    this.sigregSlices = buildDeterministicUnitSlices(this.latentDim, sliceCount)
    this.latentMean = new Array<number>(this.latentDim).fill(0)
    this.latentInvVar = new Array<number>(this.latentDim).fill(1)
  }

  private encodeWithCache(obs: readonly number[]): { hidden: number[]; latent: number[] } {
    if (obs.length !== this.obsDim) {
      throw new Error(`Expected observation dimension ${this.obsDim}, received ${obs.length}`)
    }
    const hPre = forwardLinear(this.enc1, obs)
    const hidden = applyTanh(hPre)
    const latent = forwardLinear(this.enc2, hidden)
    return { hidden, latent }
  }

  encode(obs: readonly number[]): readonly number[] {
    return this.encodeWithCache(obs).latent
  }

  private forwardPredictWithCache(
    latent: readonly number[],
    action: number,
  ): { input: number[]; hidden: number[]; nextLatent: number[] } {
    const input = concatAction(latent, action, this.actionCount)
    const hPre = forwardLinear(this.fwd1, input)
    const hidden = applyTanh(hPre)
    const nextLatent = forwardLinear(this.fwd2, hidden)
    return { input, hidden, nextLatent }
  }

  predictNext(latent: readonly number[], action: number): readonly number[] {
    return this.forwardPredictWithCache(latent, action).nextLatent
  }

  predictInverse(zFrom: readonly number[], zTo: readonly number[]): InverseDynamicsPrediction {
    const feat = concatPairFeatures(zFrom, zTo)
    const h = applyTanh(forwardLinear(this.inv1, feat))
    const logits = forwardLinear(this.inv2, h)
    const probs = softmax(logits)
    let bestIdx = 0
    let bestProb = -1
    for (let a = 0; a < probs.length; a += 1) {
      const p = probs[a] ?? 0
      if (p > bestProb) {
        bestProb = p
        bestIdx = a
      }
    }
    return {
      predictedAction: bestIdx,
      probabilities: probs,
      confidence: bestProb,
    }
  }

  predictReachability(zFrom: readonly number[], zTo: readonly number[]): ReachabilityPrediction {
    const feat = concatPairFeatures(zFrom, zTo)
    const h = applyTanh(forwardLinear(this.reach1, feat))
    const out = forwardLinear(this.reach2, h)
    const probability = sigmoid(out[0] ?? 0)
    const estimatedDistance = softplus(out[1] ?? 0)
    return {
      probability,
      reachable: probability >= 0.5,
      estimatedDistance,
    }
  }

  predictUncertainty(latent: readonly number[], action: number): UncertaintyEstimate {
    const inp = concatAction(latent, action, this.actionCount)
    const h = applyTanh(forwardLinear(this.unc1, inp))
    const out = forwardLinear(this.unc2, h)
    const predictedResidual = softplus(out[0] ?? 0)

    // Epistemic novelty via nearest training anchor distance in latent space
    let epistemicDistance = 0
    if (this.latentAnchors.length > 0) {
      let minDistSq = Number.POSITIVE_INFINITY
      for (const anchor of this.latentAnchors) {
        const dSq = squaredL2(latent, anchor)
        if (dSq < minDistSq) {
          minDistSq = dSq
        }
      }
      epistemicDistance = Math.sqrt(minDistSq)
    } else {
      let maha = 0
      for (let j = 0; j < this.latentDim; j += 1) {
        const diff = (latent[j] ?? 0) - (this.latentMean[j] ?? 0)
        maha += diff * diff * (this.latentInvVar[j] ?? 1)
      }
      epistemicDistance = Math.sqrt(maha / Math.max(1, this.latentDim))
    }

    return {
      totalUncertainty: predictedResidual + epistemicDistance,
      predictedResidual,
      epistemicDistance,
    }
  }

  analyzeEmbeddings(observations: readonly (readonly number[])[]): EmbeddingDiagnostics {
    const latents = observations.map(o => this.encode(o))
    const n = latents.length
    const d = this.latentDim
    if (n < 2) {
      return {
        sampleCount: n,
        latentDim: d,
        meanStd: 0,
        minStd: 0,
        maxStd: 0,
        offDiagCovNorm: 0,
        sigregDiscrepancy: 0,
        eigenvalues: new Array<number>(d).fill(0),
        effectiveRank: 0,
        activeDimensions: 0,
        isCollapsed: true,
      }
    }

    const mean = new Array<number>(d).fill(0)
    for (const z of latents) {
      for (let j = 0; j < d; j += 1) {
        mean[j] = (mean[j] ?? 0) + (z[j] ?? 0)
      }
    }
    for (let j = 0; j < d; j += 1) {
      mean[j] = (mean[j] ?? 0) / n
    }

    const cov: number[][] = Array.from({ length: d }, () => new Array<number>(d).fill(0))
    for (let j = 0; j < d; j += 1) {
      for (let k = j; k < d; k += 1) {
        let acc = 0
        for (const z of latents) {
          acc += ((z[j] ?? 0) - (mean[j] ?? 0)) * ((z[k] ?? 0) - (mean[k] ?? 0))
        }
        const val = acc / n
        const rowJ = cov[j]
        const rowK = cov[k]
        if (rowJ !== undefined) {
          rowJ[k] = val
        }
        if (rowK !== undefined) {
          rowK[j] = val
        }
      }
    }

    let sumStd = 0
    let minStd = Number.POSITIVE_INFINITY
    let maxStd = 0
    let offDiagSq = 0
    for (let j = 0; j < d; j += 1) {
      const std = Math.sqrt(Math.max(0, cov[j]?.[j] ?? 0))
      sumStd += std
      if (std < minStd) {
        minStd = std
      }
      if (std > maxStd) {
        maxStd = std
      }
      for (let k = 0; k < d; k += 1) {
        if (j !== k) {
          const c = cov[j]?.[k] ?? 0
          offDiagSq += c * c
        }
      }
    }

    const eigenvalues = symmetricEigenvalues(cov)
    const trace = eigenvalues.reduce((a, b) => a + b, 0)
    let entropy = 0
    let activeDimensions = 0
    for (const ev of eigenvalues) {
      if (ev > 0.05) {
        activeDimensions += 1
      }
      if (trace > 1e-12 && ev > 1e-12) {
        const p = ev / trace
        entropy -= p * Math.log(p)
      }
    }
    const effectiveRank = trace > 1e-12 ? Math.exp(entropy) : 0
    const antiStats = computeAntiCollapseLossAndGrads(
      latents,
      this.sigregSlices,
      this.varianceTarget,
      0,
      0,
      0,
    )
    const meanStd = sumStd / d
    const isCollapsed = meanStd < 0.2 || activeDimensions < Math.ceil(d * 0.75) || effectiveRank < d * 0.6

    return {
      sampleCount: n,
      latentDim: d,
      meanStd,
      minStd,
      maxStd,
      offDiagCovNorm: Math.sqrt(offDiagSq),
      sigregDiscrepancy: antiStats.sigregLoss,
      eigenvalues,
      effectiveRank,
      activeDimensions,
      isCollapsed,
    }
  }

  train(
    transitions: readonly LatentTransition[],
    options: {
      readonly epochs?: number
      readonly headEpochs?: number
      readonly reachabilitySamples?: readonly ReachabilitySample[]
    } = {},
  ): WorldModelTrainingMetrics {
    if (transitions.length === 0) {
      throw new Error('Cannot train LatentWorldModel on an empty transition dataset')
    }
    const epochs = options.epochs ?? 240
    const headEpochs = options.headEpochs ?? 180
    const n = transitions.length

    // Collect deduplicated observations for distribution-level anti-collapse
    const uniqueObsMap = new Map<string, readonly number[]>()
    for (const tr of transitions) {
      const k1 = tr.obs.map(v => v.toFixed(6)).join(',')
      if (!uniqueObsMap.has(k1)) {
        uniqueObsMap.set(k1, tr.obs)
      }
      const k2 = tr.nextObs.map(v => v.toFixed(6)).join(',')
      if (!uniqueObsMap.has(k2)) {
        uniqueObsMap.set(k2, tr.nextObs)
      }
    }
    const uniqueObs = [...uniqueObsMap.values()]

    let initialPredLoss = 0
    let finalPredLoss = 0
    let lastVarLoss = 0
    let lastCovLoss = 0
    let lastSigregLoss = 0

    // Stage 1: Joint JEPA encoder + action-conditioned forward predictor with LeJEPA/VICReg anti-collapse
    for (let ep = 0; ep < epochs; ep += 1) {
      this.trainStep += 1
      zeroGrads(this.enc1)
      zeroGrads(this.enc2)
      zeroGrads(this.fwd1)
      zeroGrads(this.fwd2)

      let predLoss = 0
      const invN = 1 / n
      const invDim = 1 / this.latentDim

      for (let i = 0; i < n; i += 1) {
        const tr = transitions[i]
        if (tr === undefined) {
          continue
        }
        const cCur = this.encodeWithCache(tr.obs)
        const cNext = this.encodeWithCache(tr.nextObs)
        const fCache = this.forwardPredictWithCache(cCur.latent, tr.action)

        const gradPredOut = new Array<number>(this.latentDim)
        const gradNextLatent = new Array<number>(this.latentDim)
        for (let j = 0; j < this.latentDim; j += 1) {
          const diff = (fCache.nextLatent[j] ?? 0) - (cNext.latent[j] ?? 0)
          predLoss += diff * diff * invN * invDim
          const g = (2 * this.lambdaPred * invN * invDim) * diff
          gradPredOut[j] = g
          gradNextLatent[j] = -g
        }

        const gFwdH = backwardLinear(this.fwd2, fCache.hidden, gradPredOut)
        const gFwdPre = backwardTanh(fCache.hidden, gFwdH)
        const gFwdIn = backwardLinear(this.fwd1, fCache.input, gFwdPre)
        const gradCurLatent = gFwdIn.slice(0, this.latentDim)

        const gEncCurH = backwardLinear(this.enc2, cCur.hidden, gradCurLatent)
        backwardLinear(this.enc1, tr.obs, backwardTanh(cCur.hidden, gEncCurH))

        const gEncNextH = backwardLinear(this.enc2, cNext.hidden, gradNextLatent)
        backwardLinear(this.enc1, tr.nextObs, backwardTanh(cNext.hidden, gEncNextH))
      }

      // Distribution-level anti-collapse on unique observations
      const encCaches = uniqueObs.map(o => this.encodeWithCache(o))
      const latentsBatch = encCaches.map(c => c.latent)
      const anti = computeAntiCollapseLossAndGrads(
        latentsBatch,
        this.sigregSlices,
        this.varianceTarget,
        this.lambdaVar,
        this.lambdaCov,
        this.lambdaSigreg,
      )

      if (this.enableAntiCollapse) {
        for (let i = 0; i < uniqueObs.length; i += 1) {
          const obs = uniqueObs[i]
          const cache = encCaches[i]
          const gLat = anti.gradZ[i]
          if (obs === undefined || cache === undefined || gLat === undefined) {
            continue
          }
          const gH = backwardLinear(this.enc2, cache.hidden, gLat)
          backwardLinear(this.enc1, obs, backwardTanh(cache.hidden, gH))
        }
      }

      // Slightly higher decay when anti-collapse is disabled is NOT needed; same decay for fair control
      const wd = this.weightDecay
      adamStep(this.enc1, this.trainStep, this.learningRate, wd)
      adamStep(this.enc2, this.trainStep, this.learningRate, wd)
      adamStep(this.fwd1, this.trainStep, this.learningRate, wd)
      adamStep(this.fwd2, this.trainStep, this.learningRate, wd)

      if (ep === 0) {
        initialPredLoss = predLoss
      }
      finalPredLoss = predLoss
      lastVarLoss = anti.varLoss
      lastCovLoss = anti.covLoss
      lastSigregLoss = anti.sigregLoss
    }

    // Cache training latent distribution and anchors for epistemic uncertainty
    const finalUniqueLatents = uniqueObs.map(o => this.encode(o))
    this.latentAnchors = finalUniqueLatents
    const mean = new Array<number>(this.latentDim).fill(0)
    for (const z of finalUniqueLatents) {
      for (let j = 0; j < this.latentDim; j += 1) {
        mean[j] = (mean[j] ?? 0) + (z[j] ?? 0)
      }
    }
    for (let j = 0; j < this.latentDim; j += 1) {
      mean[j] = (mean[j] ?? 0) / Math.max(1, finalUniqueLatents.length)
    }
    const invVar = new Array<number>(this.latentDim).fill(1)
    for (let j = 0; j < this.latentDim; j += 1) {
      let v = 0
      for (const z of finalUniqueLatents) {
        const d = (z[j] ?? 0) - (mean[j] ?? 0)
        v += d * d
      }
      invVar[j] = 1 / Math.max(0.05, v / Math.max(1, finalUniqueLatents.length))
    }
    this.latentMean = mean
    this.latentInvVar = invVar

    // Precompute frozen latent transitions for readout heads (inverse, reachability, uncertainty)
    const encodedTransitions = transitions.map(tr => {
      const zCur = this.encode(tr.obs)
      const zNext = this.encode(tr.nextObs)
      const zPred = this.predictNext(zCur, tr.action)
      const residual = Math.sqrt(squaredL2(zPred, zNext) / this.latentDim)
      return {
        zCur,
        action: tr.action,
        zNext,
        residual,
      }
    })

    // Build reachability training samples (explicit + positive observed 1-step transitions)
    const reachData: { zFrom: readonly number[]; zTo: readonly number[]; reachable: boolean; distance: number }[] = []
    if (options.reachabilitySamples !== undefined && options.reachabilitySamples.length > 0) {
      for (const s of options.reachabilitySamples) {
        reachData.push({
          zFrom: this.encode(s.fromObs),
          zTo: this.encode(s.toObs),
          reachable: s.reachable,
          distance: s.distance ?? (s.reachable ? 1 : 10),
        })
      }
    } else {
      for (const et of encodedTransitions) {
        reachData.push({ zFrom: et.zCur, zTo: et.zNext, reachable: true, distance: 1 })
      }
    }

    // Stage 2: Train readout heads on detached latent representations
    const headWd = 1e-2
    const headLr = 0.02
    for (let ep = 1; ep <= headEpochs; ep += 1) {
      zeroGrads(this.inv1)
      zeroGrads(this.inv2)
      zeroGrads(this.unc1)
      zeroGrads(this.unc2)
      zeroGrads(this.reach1)
      zeroGrads(this.reach2)

      // Inverse dynamics (cross-entropy) and uncertainty (residual regression)
      const invN = 1 / encodedTransitions.length
      for (const et of encodedTransitions) {
        const invFeat = concatPairFeatures(et.zCur, et.zNext)
        const invH = applyTanh(forwardLinear(this.inv1, invFeat))
        const invLogits = forwardLinear(this.inv2, invH)
        const probs = softmax(invLogits)
        const gradLogits = probs.map((p, a) => (p - (a === et.action ? 1 : 0)) * invN)
        const gInvH = backwardLinear(this.inv2, invH, gradLogits)
        backwardLinear(this.inv1, invFeat, backwardTanh(invH, gInvH))

        const uncIn = concatAction(et.zCur, et.action, this.actionCount)
        const uncH = applyTanh(forwardLinear(this.unc1, uncIn))
        const uncRaw = forwardLinear(this.unc2, uncH)[0] ?? 0
        const uncPred = softplus(uncRaw)
        const dUnc = 2 * (uncPred - et.residual) * sigmoid(uncRaw) * invN
        const gUncH = backwardLinear(this.unc2, uncH, [dUnc])
        backwardLinear(this.unc1, uncIn, backwardTanh(uncH, gUncH))
      }

      // Reachability (binary cross-entropy + softplus distance MSE for reachable pairs)
      const invR = 1 / Math.max(1, reachData.length)
      for (const rs of reachData) {
        const rFeat = concatPairFeatures(rs.zFrom, rs.zTo)
        const rH = applyTanh(forwardLinear(this.reach1, rFeat))
        const rOut = forwardLinear(this.reach2, rH)
        const logit = rOut[0] ?? 0
        const distRaw = rOut[1] ?? 0
        const prob = sigmoid(logit)
        const target = rs.reachable ? 1 : 0
        const gLogit = (prob - target) * invR
        const distPred = softplus(distRaw)
        const gDist = rs.reachable ? 0.25 * 2 * (distPred - rs.distance) * sigmoid(distRaw) * invR : 0
        const gRH = backwardLinear(this.reach2, rH, [gLogit, gDist])
        backwardLinear(this.reach1, rFeat, backwardTanh(rH, gRH))
      }

      adamStep(this.inv1, ep, headLr, headWd, 1e-4)
      adamStep(this.inv2, ep, headLr, headWd, 1e-4)
      adamStep(this.unc1, ep, headLr, headWd, 1e-4)
      adamStep(this.unc2, ep, headLr, headWd, 1e-4)
      adamStep(this.reach1, ep, headLr, headWd, 1e-4)
      adamStep(this.reach2, ep, headLr, headWd, 1e-4)
    }

    // Evaluate final head metrics
    let invCorrect = 0
    let uncSum = 0
    let finalPredSqSum = 0
    for (const et of encodedTransitions) {
      const predInv = this.predictInverse(et.zCur, et.zNext)
      if (predInv.predictedAction === et.action) {
        invCorrect += 1
      }
      uncSum += this.predictUncertainty(et.zCur, et.action).totalUncertainty
      const zPred = this.predictNext(et.zCur, et.action)
      finalPredSqSum += squaredL2(zPred, et.zNext) / this.latentDim
    }
    const finalPredMse = finalPredSqSum / encodedTransitions.length

    let reachCorrect = 0
    for (const rs of reachData) {
      const pr = this.predictReachability(rs.zFrom, rs.zTo)
      if (pr.reachable === rs.reachable) {
        reachCorrect += 1
      }
    }

    const diagnostics = this.analyzeEmbeddings(uniqueObs)
    const meanVar = Math.max(1e-9, diagnostics.meanStd * diagnostics.meanStd)

    return {
      epochs,
      initialPredLoss,
      finalPredLoss: finalPredMse,
      normalizedPredError: finalPredMse / meanVar,
      varianceLoss: lastVarLoss,
      covarianceLoss: lastCovLoss,
      sigregLoss: lastSigregLoss,
      inverseAccuracy: invCorrect / encodedTransitions.length,
      reachabilityAccuracy: reachData.length > 0 ? reachCorrect / reachData.length : 1,
      meanUncertaintyInDist: uncSum / encodedTransitions.length,
      embeddingDiagnostics: diagnostics,
    }
  }

  /**
   * Deterministic latent-space Model-Predictive Control (beam rollout planner).
   * Evaluates candidate action sequences purely through the learned world model F(z, a).
   */
  planMpc(
    startObs: readonly number[],
    goalObs: readonly number[],
    options: MpcPlanOptions,
  ): MpcPlanResult {
    const startZ = this.encode(startObs)
    const goalZ = this.encode(goalObs)
    const horizon = Math.max(1, options.horizon)
    const beamWidth = Math.max(1, options.beamWidth ?? 48)
    const goalTolerance = options.goalTolerance ?? 0.25
    const uncWeight = options.uncertaintyWeight ?? 0.05
    const reachWeight = options.reachabilityWeight ?? 0.1

    interface Candidate {
      readonly actions: readonly number[]
      readonly latents: readonly (readonly number[])[]
      readonly terminalDistance: number
      readonly reachProb: number
      readonly totalUncertainty: number
      readonly score: number
    }

    const initialDist = l2Distance(startZ, goalZ)
    const initialReach = this.predictReachability(startZ, goalZ).probability
    let bestOverall: Candidate = {
      actions: [],
      latents: [startZ],
      terminalDistance: initialDist,
      reachProb: initialReach,
      totalUncertainty: 0,
      score: initialDist + reachWeight * (1 - initialReach),
    }

    let beam: Candidate[] = [bestOverall]
    let candidatesEvaluated = 0

    for (let step = 1; step <= horizon; step += 1) {
      const nextBeam: Candidate[] = []
      for (const cand of beam) {
        const curZ = cand.latents[cand.latents.length - 1]
        if (curZ === undefined) {
          continue
        }
        for (let a = 0; a < this.actionCount; a += 1) {
          candidatesEvaluated += 1
          const nextZ = this.predictNext(curZ, a)
          const dist = l2Distance(nextZ, goalZ)
          const unc = this.predictUncertainty(curZ, a).totalUncertainty
          const reach = this.predictReachability(nextZ, goalZ).probability
          const totalUnc = cand.totalUncertainty + unc
          const score = dist + uncWeight * totalUnc + reachWeight * (1 - reach) + 0.01 * step

          const nextCand: Candidate = {
            actions: [...cand.actions, a],
            latents: [...cand.latents, nextZ],
            terminalDistance: dist,
            reachProb: reach,
            totalUncertainty: totalUnc,
            score,
          }
          nextBeam.push(nextCand)

          if (
            nextCand.terminalDistance < bestOverall.terminalDistance - 1e-6 ||
            (Math.abs(nextCand.terminalDistance - bestOverall.terminalDistance) <= 1e-6 &&
              nextCand.score < bestOverall.score)
          ) {
            bestOverall = nextCand
          }
        }
      }

      nextBeam.sort((x, y) => {
        if (Math.abs(x.score - y.score) > 1e-12) {
          return x.score - y.score
        }
        return x.actions.join(',').localeCompare(y.actions.join(','))
      })
      beam = nextBeam.slice(0, beamWidth)

      if (bestOverall.terminalDistance <= goalTolerance && bestOverall.actions.length > 0) {
        break
      }
    }

    return {
      actions: bestOverall.actions,
      predictedLatents: bestOverall.latents,
      terminalDistance: bestOverall.terminalDistance,
      meanReachability: bestOverall.reachProb,
      totalUncertainty: bestOverall.totalUncertainty,
      horizonUsed: bestOverall.actions.length,
      candidatesEvaluated,
    }
  }
}

// ============================================================================
// Crutchfield Computational Mechanics: Causal-State Splitting Reconstruction
// ============================================================================

export interface StreamEvent {
  readonly action?: string
  readonly observation: string
}

export interface CssrOptions {
  readonly maxHistoryLength: number
  readonly l1Threshold?: number
  readonly chiSquaredAlpha?: number
  readonly minHistoryCount?: number
  readonly defaultAction?: string
}

export interface ReconstructedCausalState {
  readonly id: string
  readonly histories: readonly string[]
  readonly actionMorphs: Readonly<Record<string, Readonly<Record<string, number>>>>
  readonly transitions: Readonly<Record<string, string>>
  readonly isRecurrent: boolean
  readonly empiricalWeight: number
}

export interface CausalStateMachine {
  readonly states: readonly ReconstructedCausalState[]
  readonly recurrentStateCount: number
  readonly totalStateCount: number
  readonly actionAlphabet: readonly string[]
  readonly observationAlphabet: readonly string[]
  readonly isDeterministic: boolean
  readonly statisticalComplexityBits: number
  readonly entropyRateBits: number
  readonly maxHistoryLength: number
  classifyHistory(events: readonly StreamEvent[]): string | null
  predictDistribution(stateId: string, action?: string): Readonly<Record<string, number>>
}

const HISTORY_TOKEN_SEP = '\u001f'
const ACTION_OBS_SEP = '\u001e'

function formatEventToken(action: string, observation: string): string {
  return `${action}${ACTION_OBS_SEP}${observation}`
}

function historyKey(tokens: readonly string[]): string {
  return tokens.join(HISTORY_TOKEN_SEP)
}

function splitHistoryKey(key: string): string[] {
  return key.length === 0 ? [] : key.split(HISTORY_TOKEN_SEP)
}

/**
 * Lanczos approximation to ln(Gamma(z)) for z > 0.
 */
function logGamma(z: number): number {
  const coeffs = [
    0.99999999999980993,
    676.5203681218851,
    -1259.1392167224028,
    771.32342877765313,
    -176.61502916214059,
    12.507343278686905,
    -0.13857109526572012,
    9.9843695780195716e-6,
    1.5056327351493116e-7,
  ]
  if (z < 0.5) {
    return Math.log(Math.PI / Math.sin(Math.PI * z)) - logGamma(1 - z)
  }
  const zm1 = z - 1
  let x = coeffs[0] ?? 1
  for (let i = 1; i < coeffs.length; i += 1) {
    x += (coeffs[i] ?? 0) / (zm1 + i)
  }
  const t = zm1 + 7.5
  return 0.5 * Math.log(2 * Math.PI) + (zm1 + 0.5) * Math.log(t) - t + Math.log(x)
}

/**
 * Upper regularized incomplete gamma function Q(a, x) = 1 - P(a, x) for exact chi-squared p-values.
 */
function regularizedGammaQ(a: number, x: number): number {
  if (x <= 0) {
    return 1
  }
  if (a <= 0) {
    return 0
  }
  const gln = logGamma(a)
  if (x < a + 1) {
    // Series expansion for P(a, x)
    let ap = a
    let sum = 1 / a
    let del = sum
    for (let n = 1; n <= 200; n += 1) {
      ap += 1
      del *= x / ap
      sum += del
      if (Math.abs(del) < Math.abs(sum) * 1e-12) {
        break
      }
    }
    const p = sum * Math.exp(-x + a * Math.log(x) - gln)
    return Math.max(0, Math.min(1, 1 - p))
  }
  // Lentz continued fraction for Q(a, x)
  let b = x + 1 - a
  let c = 1 / 1e-30
  let d = 1 / b
  let h = d
  for (let i = 1; i <= 200; i += 1) {
    const an = -i * (i - a)
    b += 2
    d = an * d + b
    if (Math.abs(d) < 1e-30) {
      d = 1e-30
    }
    c = b + an / c
    if (Math.abs(c) < 1e-30) {
      c = 1e-30
    }
    d = 1 / d
    const del = d * c
    h *= del
    if (Math.abs(del - 1) < 1e-12) {
      break
    }
  }
  const q = Math.exp(-x + a * Math.log(x) - gln) * h
  return Math.max(0, Math.min(1, q))
}

function chiSquaredPValue(stat: number, df: number): number {
  if (df <= 0 || stat <= 0) {
    return 1
  }
  return regularizedGammaQ(df / 2, stat / 2)
}

interface ActionCounts {
  readonly byAction: Map<string, Map<string, number>>
  total: number
}

function createEmptyActionCounts(): ActionCounts {
  return { byAction: new Map<string, Map<string, number>>(), total: 0 }
}

function addObservationCount(target: ActionCounts, action: string, obs: string, count = 1): void {
  let row = target.byAction.get(action)
  if (row === undefined) {
    row = new Map<string, number>()
    target.byAction.set(action, row)
  }
  row.set(obs, (row.get(obs) ?? 0) + count)
  target.total += count
}

function mergeActionCounts(list: readonly ActionCounts[]): ActionCounts {
  const merged = createEmptyActionCounts()
  for (const item of list) {
    for (const [act, obsMap] of item.byAction.entries()) {
      for (const [obs, cnt] of obsMap.entries()) {
        addObservationCount(merged, act, obs, cnt)
      }
    }
  }
  return merged
}

function actionCountTotal(counts: ActionCounts, action: string): number {
  const row = counts.byAction.get(action)
  if (row === undefined) {
    return 0
  }
  let sum = 0
  for (const c of row.values()) {
    sum += c
  }
  return sum
}

function compareMorphs(
  a: ActionCounts,
  b: ActionCounts,
  actions: readonly string[],
  observations: readonly string[],
): { maxL1: number; minPValue: number; comparedActions: number } {
  let maxL1 = 0
  let minPValue = 1
  let comparedActions = 0

  for (const act of actions) {
    const nA = actionCountTotal(a, act)
    const nB = actionCountTotal(b, act)
    if (nA === 0 || nB === 0) {
      continue
    }
    comparedActions += 1
    const rowA = a.byAction.get(act)
    const rowB = b.byAction.get(act)
    let l1 = 0
    let chi2 = 0
    let activeObs = 0
    const nTot = nA + nB

    for (const obs of observations) {
      const cA = rowA?.get(obs) ?? 0
      const cB = rowB?.get(obs) ?? 0
      const pA = cA / nA
      const pB = cB / nB
      l1 += Math.abs(pA - pB)
      const colSum = cA + cB
      if (colSum > 0) {
        activeObs += 1
        const expA = (nA * colSum) / nTot
        const expB = (nB * colSum) / nTot
        chi2 += ((cA - expA) * (cA - expA)) / expA + ((cB - expB) * (cB - expB)) / expB
      }
    }

    if (l1 > maxL1) {
      maxL1 = l1
    }
    const df = Math.max(1, activeObs - 1)
    const pVal = activeObs <= 1 ? 1 : chiSquaredPValue(chi2, df)
    if (pVal < minPValue) {
      minPValue = pVal
    }
  }

  return { maxL1, minPValue, comparedActions }
}

function countsToMorphRecord(
  counts: ActionCounts,
  actions: readonly string[],
  observations: readonly string[],
): Record<string, Record<string, number>> {
  const out: Record<string, Record<string, number>> = {}
  for (const act of actions) {
    const total = actionCountTotal(counts, act)
    if (total === 0) {
      continue
    }
    const row = counts.byAction.get(act)
    const dist: Record<string, number> = {}
    for (const obs of observations) {
      const c = row?.get(obs) ?? 0
      if (c > 0) {
        dist[obs] = c / total
      }
    }
    out[act] = dist
  }
  return out
}

/**
 * Genuine finite-horizon Causal State Splitting Reconstruction (CSSR)
 * for both autonomous discrete observation streams (epsilon-machines) and
 * action-conditioned observation streams (epsilon-transducers).
 */
export function reconstructCausalStates(
  stream: readonly StreamEvent[] | readonly (readonly StreamEvent[])[],
  options: CssrOptions,
): CausalStateMachine {
  const maxL = Math.max(1, options.maxHistoryLength)
  const l1Threshold = options.l1Threshold ?? 0.08
  const alpha = options.chiSquaredAlpha ?? 0.001
  const minCount = options.minHistoryCount ?? 8
  const defaultAction = options.defaultAction ?? '*'

  // Normalize single stream vs list of episodes
  const episodes: readonly (readonly StreamEvent[])[] =
    stream.length > 0 && Array.isArray(stream[0])
      ? (stream as readonly (readonly StreamEvent[])[])
      : [stream as readonly StreamEvent[]]

  const actionSet = new Set<string>()
  const obsSet = new Set<string>()
  const suffixCounts = new Map<string, ActionCounts>()
  const historyTokensMap = new Map<string, readonly string[]>()
  const lengthBuckets: Set<string>[] = Array.from({ length: maxL + 1 }, () => new Set<string>())

  const ensureSuffix = (tokens: readonly string[]): ActionCounts => {
    const key = historyKey(tokens)
    let entry = suffixCounts.get(key)
    if (entry === undefined) {
      entry = createEmptyActionCounts()
      suffixCounts.set(key, entry)
      historyTokensMap.set(key, [...tokens])
      lengthBuckets[tokens.length]?.add(key)
    }
    return entry
  }

  // Phase 0: Build exact history suffix tree up to maxHistoryLength
  for (const ep of episodes) {
    const tokenStream: string[] = []
    for (let t = 0; t < ep.length; t += 1) {
      const ev = ep[t]
      if (ev === undefined) {
        continue
      }
      const act = ev.action ?? defaultAction
      const obs = ev.observation
      actionSet.add(act)
      obsSet.add(obs)

      const maxAvail = Math.min(maxL, tokenStream.length)
      for (let len = 0; len <= maxAvail; len += 1) {
        const suffix = len === 0 ? [] : tokenStream.slice(tokenStream.length - len)
        const counts = ensureSuffix(suffix)
        addObservationCount(counts, act, obs, 1)
      }

      tokenStream.push(formatEventToken(act, obs))
    }
  }

  const actions = [...actionSet].sort()
  const observations = [...obsSet].sort()

  // Phase 1 & 2: Homogenization / CSSR splitting by increasing history length l = 0..maxL
  let stateHistories: string[][] = [['']]
  const historyToState = new Map<string, number>([['', 0]])

  const pooledCountsForState = (histories: readonly string[], preferredLength?: number): ActionCounts => {
    const filtered =
      preferredLength !== undefined
        ? histories.filter(h => splitHistoryKey(h).length === preferredLength)
        : histories
    const useList = filtered.length > 0 ? filtered : histories
    const items: ActionCounts[] = []
    for (const h of useList) {
      const c = suffixCounts.get(h)
      if (c !== undefined) {
        items.push(c)
      }
    }
    return mergeActionCounts(items)
  }

  const areEquivalent = (c1: ActionCounts, c2: ActionCounts): boolean => {
    const cmp = compareMorphs(c1, c2, actions, observations)
    if (cmp.comparedActions === 0) {
      return true
    }
    return cmp.maxL1 <= l1Threshold || (cmp.minPValue >= alpha && cmp.maxL1 <= l1Threshold * 2.5)
  }

  for (let len = 1; len <= maxL; len += 1) {
    const keysAtLen = [...(lengthBuckets[len] ?? new Set<string>())].sort()
    const snapshotPooled = stateHistories.map(hs => pooledCountsForState(hs))

    for (const key of keysAtLen) {
      const counts = suffixCounts.get(key)
      if (counts === undefined || counts.total < minCount) {
        continue
      }
      const tokens = historyTokensMap.get(key) ?? splitHistoryKey(key)
      const parentKey = historyKey(tokens.slice(1))
      const parentIdx = historyToState.get(parentKey)

      let assignedIdx: number | null = null

      if (parentIdx !== undefined) {
        const parentPooled = snapshotPooled[parentIdx]
        if (parentPooled !== undefined && areEquivalent(counts, parentPooled)) {
          assignedIdx = parentIdx
        }
      }

      if (assignedIdx === null) {
        // Test existing states for closest statistically equivalent morph
        let bestIdx = -1
        let bestL1 = Number.POSITIVE_INFINITY
        for (let sIdx = 0; sIdx < stateHistories.length; sIdx += 1) {
          const sCounts = pooledCountsForState(stateHistories[sIdx] ?? [])
          const cmp = compareMorphs(counts, sCounts, actions, observations)
          if (
            cmp.comparedActions > 0 &&
            (cmp.maxL1 <= l1Threshold || (cmp.minPValue >= alpha && cmp.maxL1 <= l1Threshold * 2.5)) &&
            cmp.maxL1 < bestL1
          ) {
            bestL1 = cmp.maxL1
            bestIdx = sIdx
          }
        }
        if (bestIdx >= 0) {
          assignedIdx = bestIdx
        } else {
          assignedIdx = stateHistories.length
          stateHistories.push([])
        }
      }

      stateHistories[assignedIdx]?.push(key)
      historyToState.set(key, assignedIdx)
    }
  }

  // Phase 3a: Retain states populated at the maximal observed reliable history length (drops transient start states)
  let maxPopulatedLen = 0
  for (const hs of stateHistories) {
    for (const h of hs) {
      const l = splitHistoryKey(h).length
      if (l > maxPopulatedLen) {
        maxPopulatedLen = l
      }
    }
  }

  const activeGroups: string[][] = []
  for (const hs of stateHistories) {
    const maxLenMembers = hs.filter(h => splitHistoryKey(h).length === maxPopulatedLen)
    if (maxLenMembers.length > 0) {
      activeGroups.push(maxLenMembers.sort())
    }
  }

  // Map every active maximal-length history to its group index
  const activeHistoryToGroup = new Map<string, number>()
  const rebuildActiveMap = (groups: readonly (readonly string[])[]): void => {
    activeHistoryToGroup.clear()
    for (let g = 0; g < groups.length; g += 1) {
      const members = groups[g]
      if (members === undefined) {
        continue
      }
      for (const h of members) {
        activeHistoryToGroup.set(h, g)
      }
    }
  }
  rebuildActiveMap(activeGroups)

  // Helper: find next group for history h when extended on the right by an ACTUALLY OBSERVED event token tok
  const nextGroupFor = (hKey: string, tok: string): number | null => {
    const sepIdx = tok.indexOf(ACTION_OBS_SEP)
    const tokAct = sepIdx >= 0 ? tok.slice(0, sepIdx) : defaultAction
    const tokObs = sepIdx >= 0 ? tok.slice(sepIdx + ACTION_OBS_SEP.length) : tok
    const hCounts = suffixCounts.get(hKey)
    if ((hCounts?.byAction.get(tokAct)?.get(tokObs) ?? 0) === 0) {
      return null
    }
    const baseTokens = splitHistoryKey(hKey)
    const extended = [...baseTokens, tok]
    const trimmed = extended.slice(Math.max(0, extended.length - maxPopulatedLen))
    const direct = activeHistoryToGroup.get(historyKey(trimmed))
    if (direct !== undefined) {
      return direct
    }
    return null
  }

  // Collect observed transition tokens out of active histories
  const observedEventTokens = new Set<string>()
  for (const ep of episodes) {
    for (const ev of ep) {
      observedEventTokens.add(formatEventToken(ev.action ?? defaultAction, ev.observation))
    }
  }
  const sortedEventTokens = [...observedEventTokens].sort()

  // Phase 3b: Determinization (unifilarity splitting)
  let groups: string[][] = activeGroups
  for (let iter = 0; iter <= 32; iter += 1) {
    rebuildActiveMap(groups)
    const nextGroups: string[][] = []
    let didSplit = false

    for (const members of groups) {
      const byTransitionSig = new Map<string, string[]>()
      for (const h of members) {
        const sigParts: string[] = []
        for (const tok of sortedEventTokens) {
          const nxt = nextGroupFor(h, tok)
          if (nxt !== null) {
            sigParts.push(`${tok}->${nxt}`)
          }
        }
        const sig = sigParts.join('|')
        let bucket = byTransitionSig.get(sig)
        if (bucket === undefined) {
          bucket = []
          byTransitionSig.set(sig, bucket)
        }
        bucket.push(h)
      }
      if (byTransitionSig.size > 1) {
        didSplit = true
      }
      const sortedBuckets = [...byTransitionSig.values()].map(b => b.sort())
      sortedBuckets.sort((a, b) => (a[0] ?? '').localeCompare(b[0] ?? ''))
      nextGroups.push(...sortedBuckets)
    }

    groups = nextGroups
    if (!didSplit) {
      break
    }
  }

  // Phase 3c: Minimize equivalent states (merge states with equivalent morphs and identical transitions)
  for (let iter = 0; iter <= groups.length; iter += 1) {
    rebuildActiveMap(groups)
    const groupCounts = groups.map(g => pooledCountsForState(g))
    const groupTrans = groups.map(g => {
      const m = new Map<string, number>()
      for (const h of g) {
        for (const tok of sortedEventTokens) {
          const nxt = nextGroupFor(h, tok)
          if (nxt !== null && !m.has(tok)) {
            m.set(tok, nxt)
          }
        }
      }
      return m
    })

    let mergedPair: readonly [number, number] | null = null
    outer: for (let i = 0; i < groups.length; i += 1) {
      for (let j = i + 1; j < groups.length; j += 1) {
        const cI = groupCounts[i]
        const cJ = groupCounts[j]
        const tI = groupTrans[i]
        const tJ = groupTrans[j]
        if (cI === undefined || cJ === undefined || tI === undefined || tJ === undefined) {
          continue
        }
        if (!areEquivalent(cI, cJ)) {
          continue
        }
        // Check transition agreement on all shared observed tokens
        let transAgree = true
        for (const tok of sortedEventTokens) {
          const dI = tI.get(tok)
          const dJ = tJ.get(tok)
          if (dI !== undefined && dJ !== undefined && dI !== dJ) {
            // Allow self-reference equivalence (i <-> j)
            const normI = dI === j ? i : dI
            const normJ = dJ === j ? i : dJ
            if (normI !== normJ) {
              transAgree = false
              break
            }
          } else if ((dI === undefined) !== (dJ === undefined)) {
            transAgree = false
            break
          }
        }
        if (transAgree) {
          mergedPair = [i, j]
          break outer
        }
      }
    }

    if (mergedPair === null) {
      break
    }
    const [keep, drop] = mergedPair
    const keepGroup = groups[keep]
    const dropGroup = groups[drop]
    if (keepGroup !== undefined && dropGroup !== undefined) {
      groups[keep] = [...keepGroup, ...dropGroup].sort()
      groups.splice(drop, 1)
    }
  }

  // Deterministic canonical ordering of final states
  groups.sort((a, b) => (a[0] ?? '').localeCompare(b[0] ?? ''))
  rebuildActiveMap(groups)

  // Compute transitions, determinism check, recurrent SCCs, and Crutchfield information metrics
  let isDeterministic = true
  const totalWeight = groups.reduce((acc, g) => acc + pooledCountsForState(g).total, 0)
  const rawTrans: Map<string, number>[] = []

  for (let sIdx = 0; sIdx < groups.length; sIdx += 1) {
    const members = groups[sIdx] ?? []
    const tMap = new Map<string, number>()
    for (const h of members) {
      for (const tok of sortedEventTokens) {
        const nxt = nextGroupFor(h, tok)
        if (nxt === null) {
          continue
        }
        const prev = tMap.get(tok)
        if (prev === undefined) {
          tMap.set(tok, nxt)
        } else if (prev !== nxt) {
          isDeterministic = false
        }
      }
    }
    rawTrans.push(tMap)
  }

  // Detect recurrent states (states that lie on a directed cycle / belong to a closed SCC)
  const nStates = groups.length
  const reachable = (src: number): Set<number> => {
    const vis = new Set<number>()
    const q: number[] = [src]
    while (q.length > 0) {
      const cur = q.shift()
      if (cur === undefined) {
        break
      }
      const tMap = rawTrans[cur]
      if (tMap === undefined) {
        continue
      }
      for (const nxt of tMap.values()) {
        if (!vis.has(nxt)) {
          vis.add(nxt)
          q.push(nxt)
        }
      }
    }
    return vis
  }
  const reachSets = Array.from({ length: nStates }, (_, i) => reachable(i))
  const isRecurrentFlags = Array.from({ length: nStates }, (_, i) => {
    const rI = reachSets[i]
    if (rI === undefined || !rI.has(i)) {
      return false
    }
    // Closed SCC: every reachable node can also reach back to i
    for (const j of rI) {
      if (!reachSets[j]?.has(i)) {
        return false
      }
    }
    return true
  })

  const finalStates: ReconstructedCausalState[] = []
  let statisticalComplexityBits = 0
  let entropyRateBits = 0

  for (let i = 0; i < nStates; i += 1) {
    const members = groups[i] ?? []
    const counts = pooledCountsForState(members)
    const morphs = countsToMorphRecord(counts, actions, observations)
    const weight = totalWeight > 0 ? counts.total / totalWeight : 0
    if (weight > 0) {
      statisticalComplexityBits -= weight * Math.log2(weight)
    }

    // Conditional entropy H(O_{t+1} | S_t = i, A_t)
    let stateEntropy = 0
    let actionMassTotal = 0
    for (const act of actions) {
      const nAct = actionCountTotal(counts, act)
      if (nAct === 0) {
        continue
      }
      actionMassTotal += nAct
      const dist = morphs[act]
      if (dist === undefined) {
        continue
      }
      let hAct = 0
      for (const p of Object.values(dist)) {
        if (p > 0) {
          hAct -= p * Math.log2(p)
        }
      }
      stateEntropy += nAct * hAct
    }
    if (actionMassTotal > 0) {
      entropyRateBits += weight * (stateEntropy / actionMassTotal)
    }

    const transitions: Record<string, string> = {}
    const tMap = rawTrans[i]
    if (tMap !== undefined) {
      for (const [tok, dstIdx] of tMap.entries()) {
        const prettyKey = tok.startsWith(`${defaultAction}${ACTION_OBS_SEP}`)
          ? tok.slice(defaultAction.length + ACTION_OBS_SEP.length)
          : tok.replace(ACTION_OBS_SEP, ':')
        transitions[prettyKey] = `S${dstIdx}`
      }
    }

    const readableHistories = members.map(h =>
      splitHistoryKey(h)
        .map(tok =>
          tok.startsWith(`${defaultAction}${ACTION_OBS_SEP}`)
            ? tok.slice(defaultAction.length + ACTION_OBS_SEP.length)
            : tok.replace(ACTION_OBS_SEP, ':'),
        )
        .join(' '),
    )

    finalStates.push({
      id: `S${i}`,
      histories: readableHistories,
      actionMorphs: morphs,
      transitions,
      isRecurrent: isRecurrentFlags[i] ?? false,
      empiricalWeight: weight,
    })
  }

  const stateById = new Map<string, ReconstructedCausalState>()
  for (const s of finalStates) {
    stateById.set(s.id, s)
  }

  const classifyHistory = (events: readonly StreamEvent[]): string | null => {
    const toks = events.map(e => formatEventToken(e.action ?? defaultAction, e.observation))
    const trimmed = toks.slice(Math.max(0, toks.length - maxPopulatedLen))
    const direct = activeHistoryToGroup.get(historyKey(trimmed))
    if (direct !== undefined) {
      return `S${direct}`
    }
    // Fallback to matching any shorter suffix present in initial map -> find closest state
    for (let len = trimmed.length - 1; len >= 1; len -= 1) {
      const sub = historyKey(trimmed.slice(trimmed.length - len))
      const counts = suffixCounts.get(sub)
      if (counts === undefined) {
        continue
      }
      let bestIdx = -1
      let bestL1 = Number.POSITIVE_INFINITY
      for (let i = 0; i < groups.length; i += 1) {
        const cmp = compareMorphs(counts, pooledCountsForState(groups[i] ?? []), actions, observations)
        if (cmp.comparedActions > 0 && cmp.maxL1 < bestL1) {
          bestL1 = cmp.maxL1
          bestIdx = i
        }
      }
      if (bestIdx >= 0) {
        return `S${bestIdx}`
      }
    }
    return null
  }

  const predictDistribution = (stateId: string, action = defaultAction): Readonly<Record<string, number>> => {
    const st = stateById.get(stateId)
    if (st === undefined) {
      return {}
    }
    return st.actionMorphs[action] ?? {}
  }

  const recurrentStateCount = finalStates.filter(s => s.isRecurrent).length

  return {
    states: finalStates,
    recurrentStateCount,
    totalStateCount: finalStates.length,
    actionAlphabet: actions,
    observationAlphabet: observations,
    isDeterministic,
    statisticalComplexityBits,
    entropyRateBits,
    maxHistoryLength: maxPopulatedLen,
    classifyHistory,
    predictDistribution,
  }
}

// ============================================================================
// Exact Behavioral Bisimulation Quotient Reduction
// ============================================================================

export interface LtsTransition {
  readonly from: string
  readonly action: string
  readonly to: string
  readonly probability?: number
  readonly cost?: number
}

export interface LabeledTransitionSystem {
  readonly states: readonly string[]
  readonly actions: readonly string[]
  readonly observationOf: ReadonlyMap<string, string>
  readonly goalStates: ReadonlySet<string>
  readonly transitions: readonly LtsTransition[]
}

export interface BisimulationBlock {
  readonly id: string
  readonly members: readonly string[]
  readonly observation: string
  readonly isGoal: boolean
}

export interface BisimulationHomomorphismCheck {
  readonly commutingDiagramValid: boolean
  readonly goalPreservationValid: boolean
  readonly violations: readonly string[]
}

export interface GoalReachabilityCheck {
  readonly allPreserved: boolean
  readonly checkedStartStates: number
  readonly mismatches: readonly string[]
}

export interface BisimulationQuotient {
  readonly blocks: readonly BisimulationBlock[]
  readonly stateToBlock: ReadonlyMap<string, string>
  readonly quotientTransitions: readonly LtsTransition[]
  readonly originalStateCount: number
  readonly quotientStateCount: number
  readonly compressionRatio: number
  readonly refinementIterations: number
  verifyQuotientHomomorphism(lts: LabeledTransitionSystem): BisimulationHomomorphismCheck
  verifyGoalReachabilityPreservation(
    lts: LabeledTransitionSystem,
    startStates?: readonly string[],
  ): GoalReachabilityCheck
}

/**
 * Exact partition-refinement behavioral bisimulation over deterministic,
 * nondeterministic, or probabilistic labeled transition systems.
 * Merges observationally and transitionally equivalent states while strictly
 * preserving every goal-reachability and transition-mass distinction.
 */
export function computeBisimulationQuotient(lts: LabeledTransitionSystem): BisimulationQuotient {
  const sortedStates = [...new Set(lts.states)].sort()
  const sortedActions = [...new Set(lts.actions)].sort()

  const outgoingByState = new Map<string, Map<string, LtsTransition[]>>()
  let hasProbabilities = false
  for (const s of sortedStates) {
    outgoingByState.set(s, new Map<string, LtsTransition[]>())
  }
  for (const tr of lts.transitions) {
    if (tr.probability !== undefined) {
      hasProbabilities = true
    }
    let actMap = outgoingByState.get(tr.from)
    if (actMap === undefined) {
      actMap = new Map<string, LtsTransition[]>()
      outgoingByState.set(tr.from, actMap)
    }
    let list = actMap.get(tr.action)
    if (list === undefined) {
      list = []
      actMap.set(tr.action, list)
    }
    list.push(tr)
  }

  // Initial partition by (goalFlag, observation)
  let partition = new Map<string, string>()
  const initSigToBlock = new Map<string, string>()
  let initCounter = 0
  for (const s of sortedStates) {
    const obs = lts.observationOf.get(s) ?? ''
    const isGoal = lts.goalStates.has(s)
    const sig = `${isGoal ? 'G1' : 'G0'}|${obs}`
    let blockId = initSigToBlock.get(sig)
    if (blockId === undefined) {
      blockId = `B${initCounter}`
      initCounter += 1
      initSigToBlock.set(sig, blockId)
    }
    partition.set(s, blockId)
  }

  const signatureOf = (s: string, curPartition: ReadonlyMap<string, string>): string => {
    const obs = lts.observationOf.get(s) ?? ''
    const isGoal = lts.goalStates.has(s)
    const parts: string[] = [isGoal ? 'G1' : 'G0', obs]
    const actMap = outgoingByState.get(s)

    for (const act of sortedActions) {
      const trs = actMap?.get(act)
      if (trs === undefined || trs.length === 0) {
        parts.push(`${act}:NONE`)
        continue
      }
      if (hasProbabilities) {
        const massByBlock = new Map<string, number>()
        for (const tr of trs) {
          const blk = curPartition.get(tr.to) ?? 'UNKNOWN'
          const prob = tr.probability ?? 1
          massByBlock.set(blk, (massByBlock.get(blk) ?? 0) + prob)
        }
        const entries = [...massByBlock.entries()]
          .sort((a, b) => a[0].localeCompare(b[0]))
          .map(([blk, mass]) => `${blk}=${Math.round(mass * 1e9)}`)
        parts.push(`${act}:${entries.join(',')}`)
      } else {
        const blockCost = new Map<string, number>()
        for (const tr of trs) {
          const blk = curPartition.get(tr.to) ?? 'UNKNOWN'
          const cost = tr.cost ?? 1
          const prev = blockCost.get(blk)
          if (prev === undefined || cost < prev) {
            blockCost.set(blk, cost)
          }
        }
        const entries = [...blockCost.entries()]
          .sort((a, b) => a[0].localeCompare(b[0]))
          .map(([blk, cost]) => `${blk}@${Math.round(cost * 1e6)}`)
        parts.push(`${act}:${entries.join(',')}`)
      }
    }
    return parts.join('|')
  }

  // Iterative partition refinement until exact fixed point
  let refinementIterations = 0
  for (let iter = 0; iter <= sortedStates.length; iter += 1) {
    refinementIterations = iter + 1
    const sigToBlock = new Map<string, string>()
    const nextPartition = new Map<string, string>()
    let blockCounter = 0

    for (const s of sortedStates) {
      const sig = signatureOf(s, partition)
      let blk = sigToBlock.get(sig)
      if (blk === undefined) {
        blk = `B${blockCounter}`
        blockCounter += 1
        sigToBlock.set(sig, blk)
      }
      nextPartition.set(s, blk)
    }

    let changed = false
    for (const s of sortedStates) {
      if (nextPartition.get(s) !== partition.get(s)) {
        changed = true
        break
      }
    }
    partition = nextPartition
    if (!changed) {
      break
    }
  }

  // Assemble quotient blocks
  const blockMembers = new Map<string, string[]>()
  for (const s of sortedStates) {
    const blk = partition.get(s) ?? 'B0'
    let list = blockMembers.get(blk)
    if (list === undefined) {
      list = []
      blockMembers.set(blk, list)
    }
    list.push(s)
  }

  const sortedBlockIds = [...blockMembers.keys()].sort((a, b) => {
    const fa = blockMembers.get(a)?.[0] ?? a
    const fb = blockMembers.get(b)?.[0] ?? b
    return fa.localeCompare(fb)
  })

  // Relabel canonically B0..B_{k-1}
  const canonicalRename = new Map<string, string>()
  for (let i = 0; i < sortedBlockIds.length; i += 1) {
    const oldId = sortedBlockIds[i]
    if (oldId !== undefined) {
      canonicalRename.set(oldId, `B${i}`)
    }
  }

  const finalStateToBlock = new Map<string, string>()
  for (const [s, oldBlk] of partition.entries()) {
    finalStateToBlock.set(s, canonicalRename.get(oldBlk) ?? oldBlk)
  }

  const blocks: BisimulationBlock[] = []
  for (let i = 0; i < sortedBlockIds.length; i += 1) {
    const oldId = sortedBlockIds[i]
    if (oldId === undefined) {
      continue
    }
    const members = (blockMembers.get(oldId) ?? []).sort()
    const rep = members[0] ?? ''
    blocks.push({
      id: `B${i}`,
      members,
      observation: lts.observationOf.get(rep) ?? '',
      isGoal: lts.goalStates.has(rep),
    })
  }

  // Build reduced quotient transitions from each block's canonical representative
  const quotientTransitions: LtsTransition[] = []
  for (const blk of blocks) {
    const rep = blk.members[0]
    if (rep === undefined) {
      continue
    }
    const actMap = outgoingByState.get(rep)
    for (const act of sortedActions) {
      const trs = actMap?.get(act)
      if (trs === undefined || trs.length === 0) {
        continue
      }
      if (hasProbabilities) {
        const massByDst = new Map<string, number>()
        const costByDst = new Map<string, number>()
        for (const tr of trs) {
          const dstBlk = finalStateToBlock.get(tr.to) ?? 'B0'
          massByDst.set(dstBlk, (massByDst.get(dstBlk) ?? 0) + (tr.probability ?? 1))
          if (tr.cost !== undefined) {
            costByDst.set(dstBlk, tr.cost)
          }
        }
        for (const [dstBlk, mass] of [...massByDst.entries()].sort((a, b) => a[0].localeCompare(b[0]))) {
          quotientTransitions.push({
            from: blk.id,
            action: act,
            to: dstBlk,
            probability: mass,
            cost: costByDst.get(dstBlk),
          })
        }
      } else {
        const dstCosts = new Map<string, number>()
        for (const tr of trs) {
          const dstBlk = finalStateToBlock.get(tr.to) ?? 'B0'
          const c = tr.cost ?? 1
          const prev = dstCosts.get(dstBlk)
          if (prev === undefined || c < prev) {
            dstCosts.set(dstBlk, c)
          }
        }
        for (const [dstBlk, cost] of [...dstCosts.entries()].sort((a, b) => a[0].localeCompare(b[0]))) {
          quotientTransitions.push({
            from: blk.id,
            action: act,
            to: dstBlk,
            cost,
          })
        }
      }
    }
  }

  const blockGoalSet = new Set<string>(blocks.filter(b => b.isGoal).map(b => b.id))

  const verifyQuotientHomomorphism = (targetLts: LabeledTransitionSystem): BisimulationHomomorphismCheck => {
    const violations: string[] = []
    let goalOk = true
    let commuteOk = true

    for (const s of targetLts.states) {
      const blkId = finalStateToBlock.get(s)
      if (blkId === undefined) {
        violations.push(`Missing quotient block for state ${s}`)
        commuteOk = false
        continue
      }
      if (targetLts.goalStates.has(s) !== blockGoalSet.has(blkId)) {
        violations.push(`Goal mismatch between concrete state ${s} and block ${blkId}`)
        goalOk = false
      }
    }

    // Build quotient transition lookup
    const qMap = new Map<string, Map<string, number>>()
    for (const qt of quotientTransitions) {
      const k = `${qt.from}|${qt.action}`
      let dsts = qMap.get(k)
      if (dsts === undefined) {
        dsts = new Map<string, number>()
        qMap.set(k, dsts)
      }
      dsts.set(qt.to, (dsts.get(qt.to) ?? 0) + (qt.probability ?? 1))
    }

    // Build targetLts outgoing lookup directly from targetLts so mutant LTS inputs are faithfully audited
    const targetOutgoing = new Map<string, Map<string, LtsTransition[]>>()
    for (const tr of targetLts.transitions) {
      let aMap = targetOutgoing.get(tr.from)
      if (aMap === undefined) {
        aMap = new Map<string, LtsTransition[]>()
        targetOutgoing.set(tr.from, aMap)
      }
      let list = aMap.get(tr.action)
      if (list === undefined) {
        list = []
        aMap.set(tr.action, list)
      }
      list.push(tr)
    }

    for (const s of targetLts.states) {
      const srcBlk = finalStateToBlock.get(s)
      if (srcBlk === undefined) {
        continue
      }
      const actMap = targetOutgoing.get(s)
      for (const act of sortedActions) {
        const trs = actMap?.get(act) ?? []
        const concreteProjected = new Map<string, number>()
        for (const tr of trs) {
          const dstBlk = finalStateToBlock.get(tr.to) ?? 'UNKNOWN'
          concreteProjected.set(dstBlk, (concreteProjected.get(dstBlk) ?? 0) + (tr.probability ?? 1))
        }
        const qDsts = qMap.get(`${srcBlk}|${act}`) ?? new Map<string, number>()
        if (concreteProjected.size !== qDsts.size) {
          violations.push(`Transition target mismatch at state ${s} (${srcBlk}) on action ${act}`)
          commuteOk = false
          continue
        }
        for (const [dstBlk, val] of concreteProjected.entries()) {
          const qVal = qDsts.get(dstBlk)
          if (qVal === undefined || (hasProbabilities && Math.abs(qVal - val) > 1e-7)) {
            violations.push(`Probability/target mismatch at state ${s} on action ${act} -> ${dstBlk}`)
            commuteOk = false
          }
        }
      }
    }

    return {
      commutingDiagramValid: commuteOk,
      goalPreservationValid: goalOk,
      violations,
    }
  }

  const shortestGoalDistance = (
    adj: ReadonlyMap<string, readonly string[]>,
    start: string,
    goals: ReadonlySet<string>,
  ): number => {
    if (goals.has(start)) {
      return 0
    }
    const visited = new Set<string>([start])
    const queue: { state: string; dist: number }[] = [{ state: start, dist: 0 }]
    let head = 0
    while (head < queue.length) {
      const cur = queue[head]
      head += 1
      if (cur === undefined) {
        break
      }
      const nexts = adj.get(cur.state) ?? []
      for (const nxt of nexts) {
        if (visited.has(nxt)) {
          continue
        }
        if (goals.has(nxt)) {
          return cur.dist + 1
        }
        visited.add(nxt)
        queue.push({ state: nxt, dist: cur.dist + 1 })
      }
    }
    return -1
  }

  const verifyGoalReachabilityPreservation = (
    targetLts: LabeledTransitionSystem,
    startStates?: readonly string[],
  ): GoalReachabilityCheck => {
    const concreteAdj = new Map<string, string[]>()
    for (const tr of targetLts.transitions) {
      let list = concreteAdj.get(tr.from)
      if (list === undefined) {
        list = []
        concreteAdj.set(tr.from, list)
      }
      list.push(tr.to)
    }

    const quotientAdj = new Map<string, string[]>()
    for (const tr of quotientTransitions) {
      let list = quotientAdj.get(tr.from)
      if (list === undefined) {
        list = []
        quotientAdj.set(tr.from, list)
      }
      list.push(tr.to)
    }

    const starts = startStates ?? targetLts.states
    const mismatches: string[] = []
    for (const s of starts) {
      const blk = finalStateToBlock.get(s)
      if (blk === undefined) {
        mismatches.push(`Start state ${s} has no quotient block`)
        continue
      }
      const dConcrete = shortestGoalDistance(concreteAdj, s, targetLts.goalStates)
      const dQuotient = shortestGoalDistance(quotientAdj, blk, blockGoalSet)
      if (dConcrete !== dQuotient) {
        mismatches.push(`Goal distance mismatch from ${s} (${blk}): concrete=${dConcrete}, quotient=${dQuotient}`)
      }
    }

    return {
      allPreserved: mismatches.length === 0,
      checkedStartStates: starts.length,
      mismatches,
    }
  }

  const originalStateCount = sortedStates.length
  const quotientStateCount = blocks.length

  return {
    blocks,
    stateToBlock: finalStateToBlock,
    quotientTransitions,
    originalStateCount,
    quotientStateCount,
    compressionRatio: quotientStateCount > 0 ? originalStateCount / quotientStateCount : 1,
    refinementIterations,
    verifyQuotientHomomorphism,
    verifyGoalReachabilityPreservation,
  }
}
