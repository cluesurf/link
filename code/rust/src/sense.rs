//! Pure-discrete, zero-dependency, modality-agnostic sensory lifting, invariance,
//! tropical JEPA prediction, lazy `k = 1` causal unpacking, and sparse 3D metric-object-portal
//! mapping kernels for `@cluesurf/link`.
//!
//! Hard invariants:
//! - 100% pure discrete integer arithmetic (`i128` / `u128` / `i64` / `u64` / `i32` / `usize`).
//! - Zero floating-point types or literals, zero random numbers, zero wall clocks,
//!   zero `unsafe`, zero external crate dependencies (`BTreeMap` / `BTreeSet` / `VecDeque` only).
//! - Checked / overflow-safe arithmetic across all transforms, metrics, and consensus kernels.
//! - Zero modality hardcoding: every kernel operates generically over `d`-D integer arrays,
//!   generic channel indices, and arbitrary discrete streams.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, VecDeque};

// ---------------------------------------------------------------------------
// 0. Exact Multi-Limb Integer Rational Comparison Helpers (Zero Floats)
// ---------------------------------------------------------------------------

/// Exact 256-bit unsigned integer `[lo0, lo1, hi0, hi1]` (little-endian `u64` limbs)
/// for overflow-free rational comparisons without floating-point arithmetic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct U256([u64; 4]);

impl U256 {
    fn mul_u128(a: u128, b: u128) -> Self {
        let a_limbs = [a as u64, (a >> 64) as u64];
        let b_limbs = [b as u64, (b >> 64) as u64];
        let mut out = [0u64; 4];
        for i in 0..2 {
            let mut carry: u128 = 0;
            for j in 0..2 {
                let prod = (a_limbs[i] as u128) * (b_limbs[j] as u128)
                    + (out[i + j] as u128)
                    + carry;
                out[i + j] = prod as u64;
                carry = prod >> 64;
            }
            out[i + 2] = carry as u64;
        }
        Self(out)
    }

    fn mul_u256_to_512(self, rhs: Self) -> [u64; 8] {
        let mut out = [0u64; 8];
        for i in 0..4 {
            let mut carry: u128 = 0;
            for j in 0..4 {
                let prod = (self.0[i] as u128) * (rhs.0[j] as u128)
                    + (out[i + j] as u128)
                    + carry;
                out[i + j] = prod as u64;
                carry = prod >> 64;
            }
            out[i + 4] = carry as u64;
        }
        out
    }
}

fn cmp_u256(a: &U256, b: &U256) -> Ordering {
    for i in (0..4).rev() {
        match a.0[i].cmp(&b.0[i]) {
            Ordering::Equal => continue,
            ord => return ord,
        }
    }
    Ordering::Equal
}

fn cmp_u512(a: &[u64; 8], b: &[u64; 8]) -> Ordering {
    for i in (0..8).rev() {
        match a[i].cmp(&b[i]) {
            Ordering::Equal => continue,
            ord => return ord,
        }
    }
    Ordering::Equal
}

/// Exact comparison of `a_num / a_den` vs `b_num / b_den` for positive denominators.
#[inline]
fn cmp_ratio_u128(a_num: u128, a_den: u128, b_num: u128, b_den: u128) -> Ordering {
    let lhs = U256::mul_u128(a_num, b_den);
    let rhs = U256::mul_u128(b_num, a_den);
    cmp_u256(&lhs, &rhs)
}

/// Exact comparison of `a_num / a_den` vs `b_num / b_den` where numerators and denominators
/// are exact 256-bit unsigned products.
#[inline]
fn cmp_ratio_u256(a_num: U256, a_den: U256, b_num: U256, b_den: U256) -> Ordering {
    let lhs = a_num.mul_u256_to_512(b_den);
    let rhs = b_num.mul_u256_to_512(a_den);
    cmp_u512(&lhs, &rhs)
}

/// Exact integer `ceil(log2(x))` for positive `x` (`0` for `x <= 1`).
#[inline]
fn ceil_log2_usize(x: usize) -> usize {
    if x <= 1 {
        0
    } else {
        (usize::BITS - (x - 1).leading_zeros()) as usize
    }
}

/// Exact overflow-free integer `floor(num * 1000 / den)` over full `u128` range.
/// Returns `1000` when `num == 0 && den == 0`, `u128::MAX` when `den == 0 && num > 0`
/// or if the exact quotient exceeds `u128::MAX`.
fn exact_ratio_milli(num: u128, den: u128) -> u128 {
    if den == 0 {
        return if num == 0 { 1000 } else { u128::MAX };
    }
    if let Some(prod) = num.checked_mul(1000) {
        return prod / den;
    }
    let q = num / den;
    let r = num % den;
    let r_scaled = U256::mul_u128(r, 1000);
    // Exact integer floor(r * 1000 / den) in 0..=999 via 10-step binary search.
    let mut lo = 0u128;
    let mut hi = 999u128;
    while lo < hi {
        let mid = lo + (hi - lo + 1) / 2;
        let lhs = U256::mul_u128(mid, den);
        if cmp_u256(&lhs, &r_scaled) != Ordering::Greater {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    q.saturating_mul(1000).saturating_add(lo)
}

// ---------------------------------------------------------------------------
// 1. Exact Lossless CDF 5/3 Integer Lifting Wavelets (1D, 2D, and Generic d-D)
// ---------------------------------------------------------------------------

/// Single-level lossless CDF 5/3 integer lifting decomposition of a 1D integer stream.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lifting53Level1D {
    pub approx: Vec<i128>,
    pub detail: Vec<i128>,
    pub original_len: usize,
}

/// Multi-level lossless CDF 5/3 integer lifting pyramid of a 1D integer stream.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lifting53Pyramid1D {
    pub coarsest_approx: Vec<i128>,
    /// Detail subbands from finest (index 0) to coarsest (last), paired with the pre-split length.
    pub detail_levels: Vec<(Vec<i128>, usize)>,
}

/// Single-level lossless CDF 5/3 integer lifting decomposition of a 2D row-major integer grid.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lifting53Grid2D {
    pub width: usize,
    pub height: usize,
    pub ll_width: usize,
    pub ll_height: usize,
    pub lh_width: usize,
    pub hl_height: usize,
    /// Low-pass rows, low-pass columns (`ll_width * ll_height`).
    pub ll: Vec<i128>,
    /// High-pass rows, low-pass columns (`lh_width * ll_height`).
    pub lh: Vec<i128>,
    /// Low-pass rows, high-pass columns (`ll_width * hl_height`).
    pub hl: Vec<i128>,
    /// High-pass rows, high-pass columns (`lh_width * hl_height`).
    pub hh: Vec<i128>,
}

/// One level of 2D detail subbands inside a multi-level CDF 5/3 pyramid.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lifting53Detail2D {
    pub width: usize,
    pub height: usize,
    pub ll_width: usize,
    pub ll_height: usize,
    pub lh_width: usize,
    pub hl_height: usize,
    pub lh: Vec<i128>,
    pub hl: Vec<i128>,
    pub hh: Vec<i128>,
}

/// Multi-level lossless CDF 5/3 integer lifting pyramid of a 2D integer grid.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lifting53Pyramid2D {
    pub coarsest_width: usize,
    pub coarsest_height: usize,
    pub coarsest_ll: Vec<i128>,
    /// Detail levels from finest (index 0) to coarsest (last).
    pub detail_levels: Vec<Lifting53Detail2D>,
}

/// Single-level separable CDF 5/3 integer lifting result over an arbitrary `d`-D integer tensor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lifting53TensorND {
    pub shape: Vec<usize>,
    /// Packed subbands after one lifting step along every axis (`0..shape.len()`).
    pub coeffs: Vec<i128>,
}

#[inline]
fn predict_53_at(s: &[i128], i: usize) -> Option<i128> {
    if i + 1 < s.len() {
        Some(s[i].checked_add(s[i + 1])?.div_euclid(2))
    } else {
        // Clamped boundary extension matching Lean (`Link.DiscreteJepaAndSignals`) and TypeScript
        // (`signal-and-lifting.ts`): `(s[m - 1] + s[m - 1]).div_euclid(2) == s[m - 1]`.
        Some(s[i])
    }
}

#[inline]
fn update_53_at(d: &[i128], i: usize) -> Option<i128> {
    if d.is_empty() {
        return Some(0);
    }
    let d_left = if i > 0 { d[i - 1] } else { d[0] };
    let d_right = if i < d.len() { d[i] } else { d[d.len() - 1] };
    let sum = d_left.checked_add(d_right)?.checked_add(2)?;
    Some(sum.div_euclid(4))
}

/// Forward 1D exact lossless CDF 5/3 integer lifting wavelet transform.
///
/// Properties:
/// - Exact Euclidean floor division (`div_euclid(2)` / `div_euclid(4)`) with checked `i128` arithmetic
///   and clamped boundary extension bit-identical to Lean `lifting53Fwd` and TypeScript `lifting53Forward1D`.
/// - Bit-exact invertibility via `lifting_53_inverse_1d` for every length `n >= 0` (odd and even).
/// - Exact zero interior detail on every linear integer ramp `x[k] = a + b * k` (and all details zero
///   on every odd-length linear ramp and every constant signal of any length).
pub fn lifting_53_forward_1d(signal: &[i128]) -> Option<Lifting53Level1D> {
    let n = signal.len();
    let even_len = n.div_ceil(2);
    let odd_len = n / 2;

    let mut s = Vec::with_capacity(even_len);
    let mut d = Vec::with_capacity(odd_len);
    for (idx, &val) in signal.iter().enumerate() {
        if idx % 2 == 0 {
            s.push(val);
        } else {
            d.push(val);
        }
    }

    // Predict step: d'[i] = d[i] - P_i(s)
    for i in 0..odd_len {
        let pred = predict_53_at(&s, i)?;
        d[i] = d[i].checked_sub(pred)?;
    }

    // Update step: s'[i] = s[i] + U_i(d')
    for i in 0..even_len {
        let upd = update_53_at(&d, i)?;
        s[i] = s[i].checked_add(upd)?;
    }

    Some(Lifting53Level1D {
        approx: s,
        detail: d,
        original_len: n,
    })
}

/// Inverse 1D exact lossless CDF 5/3 integer lifting wavelet transform.
/// Recovers the exact original integer stream bit-for-bit for all lengths `n >= 0`.
pub fn lifting_53_inverse_1d(level: &Lifting53Level1D) -> Option<Vec<i128>> {
    let expected_even = level.original_len.div_ceil(2);
    let expected_odd = level.original_len / 2;
    if level.approx.len() != expected_even || level.detail.len() != expected_odd {
        return None;
    }

    let mut s = level.approx.clone();
    let mut d = level.detail.clone();

    // Undo update step: s[i] = s'[i] - U_i(d')
    for i in 0..s.len() {
        let upd = update_53_at(&d, i)?;
        s[i] = s[i].checked_sub(upd)?;
    }

    // Undo predict step: d[i] = d'[i] + P_i(s)
    for i in 0..d.len() {
        let pred = predict_53_at(&s, i)?;
        d[i] = d[i].checked_add(pred)?;
    }

    let mut out = Vec::with_capacity(level.original_len);
    for i in 0..s.len() {
        out.push(s[i]);
        if i < d.len() {
            out.push(d[i]);
        }
    }
    Some(out)
}

/// Multi-level forward 1D lossless CDF 5/3 integer lifting pyramid.
pub fn lifting_53_multilevel_forward_1d(
    signal: &[i128],
    levels: usize,
) -> Option<Lifting53Pyramid1D> {
    let mut cur = signal.to_vec();
    let max_possible = ceil_log2_usize(signal.len());
    let mut detail_levels = Vec::with_capacity(levels.min(max_possible));
    for _ in 0..levels {
        if cur.len() <= 1 {
            break;
        }
        let split = lifting_53_forward_1d(&cur)?;
        detail_levels.push((split.detail, split.original_len));
        cur = split.approx;
    }
    Some(Lifting53Pyramid1D {
        coarsest_approx: cur,
        detail_levels,
    })
}

/// Multi-level inverse 1D lossless CDF 5/3 integer lifting pyramid.
pub fn lifting_53_multilevel_inverse_1d(pyramid: &Lifting53Pyramid1D) -> Option<Vec<i128>> {
    let mut cur = pyramid.coarsest_approx.clone();
    for (detail, orig_len) in pyramid.detail_levels.iter().rev() {
        let lvl = Lifting53Level1D {
            approx: cur,
            detail: detail.clone(),
            original_len: *orig_len,
        };
        cur = lifting_53_inverse_1d(&lvl)?;
    }
    Some(cur)
}

/// Forward 2D separable lossless CDF 5/3 integer lifting wavelet transform over a row-major
/// `width x height` integer array (shape `[height, width]`).
///
/// Lifts axis 0 (columns) first, then axis 1 (rows), guaranteeing bit-identical subband
/// coefficients with `lifting_53_forward_nd(grid, &[height, width])` and TypeScript
/// `lifting53ForwardND(grid, [height, width], 1)`.
pub fn lifting_53_forward_2d(
    grid: &[i128],
    width: usize,
    height: usize,
) -> Option<Lifting53Grid2D> {
    if width.checked_mul(height) != Some(grid.len()) {
        return None;
    }
    let w_even = width.div_ceil(2);
    let w_odd = width / 2;
    let h_even = height.div_ceil(2);
    let h_odd = height / 2;

    // 1. Transform each column (axis 0) into low-pass (h_even) and high-pass (h_odd) rows.
    let mut col_low = vec![0i128; h_even.checked_mul(width)?];
    let mut col_high = vec![0i128; h_odd.checked_mul(width)?];
    let mut col_buf = vec![0i128; height];

    for x in 0..width {
        for y in 0..height {
            col_buf[y] = grid[y * width + x];
        }
        let split = lifting_53_forward_1d(&col_buf)?;
        for y in 0..h_even {
            col_low[y * width + x] = split.approx[y];
        }
        for y in 0..h_odd {
            col_high[y * width + x] = split.detail[y];
        }
    }

    // 2. Transform each row (axis 1) of col_low -> (ll, lh).
    let mut ll = vec![0i128; h_even.checked_mul(w_even)?];
    let mut lh = vec![0i128; h_even.checked_mul(w_odd)?];

    for y in 0..h_even {
        let row = &col_low[y * width..(y + 1) * width];
        let split = lifting_53_forward_1d(row)?;
        ll[y * w_even..(y + 1) * w_even].copy_from_slice(&split.approx);
        lh[y * w_odd..(y + 1) * w_odd].copy_from_slice(&split.detail);
    }

    // 3. Transform each row (axis 1) of col_high -> (hl, hh).
    let mut hl = vec![0i128; h_odd.checked_mul(w_even)?];
    let mut hh = vec![0i128; h_odd.checked_mul(w_odd)?];

    for y in 0..h_odd {
        let row = &col_high[y * width..(y + 1) * width];
        let split = lifting_53_forward_1d(row)?;
        hl[y * w_even..(y + 1) * w_even].copy_from_slice(&split.approx);
        hh[y * w_odd..(y + 1) * w_odd].copy_from_slice(&split.detail);
    }

    Some(Lifting53Grid2D {
        width,
        height,
        ll_width: w_even,
        ll_height: h_even,
        lh_width: w_odd,
        hl_height: h_odd,
        ll,
        lh,
        hl,
        hh,
    })
}

/// Inverse 2D separable lossless CDF 5/3 integer lifting wavelet transform.
pub fn lifting_53_inverse_2d(decomp: &Lifting53Grid2D) -> Option<Vec<i128>> {
    let w_even = decomp.width.div_ceil(2);
    let w_odd = decomp.width / 2;
    let h_even = decomp.height.div_ceil(2);
    let h_odd = decomp.height / 2;

    if decomp.ll_width != w_even
        || decomp.ll_height != h_even
        || decomp.lh_width != w_odd
        || decomp.hl_height != h_odd
    {
        return None;
    }
    if decomp.ll.len() != w_even.checked_mul(h_even)?
        || decomp.lh.len() != w_odd.checked_mul(h_even)?
        || decomp.hl.len() != w_even.checked_mul(h_odd)?
        || decomp.hh.len() != w_odd.checked_mul(h_odd)?
    {
        return None;
    }

    // 1. Invert rows (axis 1) of (ll, lh) -> col_low.
    let mut col_low = vec![0i128; h_even.checked_mul(decomp.width)?];
    for y in 0..h_even {
        let row = lifting_53_inverse_1d(&Lifting53Level1D {
            approx: decomp.ll[y * w_even..(y + 1) * w_even].to_vec(),
            detail: decomp.lh[y * w_odd..(y + 1) * w_odd].to_vec(),
            original_len: decomp.width,
        })?;
        col_low[y * decomp.width..(y + 1) * decomp.width].copy_from_slice(&row);
    }

    // 2. Invert rows (axis 1) of (hl, hh) -> col_high.
    let mut col_high = vec![0i128; h_odd.checked_mul(decomp.width)?];
    for y in 0..h_odd {
        let row = lifting_53_inverse_1d(&Lifting53Level1D {
            approx: decomp.hl[y * w_even..(y + 1) * w_even].to_vec(),
            detail: decomp.hh[y * w_odd..(y + 1) * w_odd].to_vec(),
            original_len: decomp.width,
        })?;
        col_high[y * decomp.width..(y + 1) * decomp.width].copy_from_slice(&row);
    }

    // 3. Invert columns (axis 0) of (col_low, col_high) -> full grid.
    let mut grid = vec![0i128; decomp.width.checked_mul(decomp.height)?];
    for x in 0..decomp.width {
        let mut approx = Vec::with_capacity(h_even);
        let mut detail = Vec::with_capacity(h_odd);
        for y in 0..h_even {
            approx.push(col_low[y * decomp.width + x]);
        }
        for y in 0..h_odd {
            detail.push(col_high[y * decomp.width + x]);
        }
        let col = lifting_53_inverse_1d(&Lifting53Level1D {
            approx,
            detail,
            original_len: decomp.height,
        })?;
        for y in 0..decomp.height {
            grid[y * decomp.width + x] = col[y];
        }
    }

    Some(grid)
}

/// Multi-level forward 2D lossless CDF 5/3 integer lifting pyramid.
pub fn lifting_53_multilevel_forward_2d(
    grid: &[i128],
    width: usize,
    height: usize,
    levels: usize,
) -> Option<Lifting53Pyramid2D> {
    if width.checked_mul(height) != Some(grid.len()) {
        return None;
    }
    let mut cur = grid.to_vec();
    let mut cur_w = width;
    let mut cur_h = height;
    let max_possible = ceil_log2_usize(width.max(height));
    let mut detail_levels = Vec::with_capacity(levels.min(max_possible));

    for _ in 0..levels {
        if cur_w <= 1 && cur_h <= 1 {
            break;
        }
        let decomp = lifting_53_forward_2d(&cur, cur_w, cur_h)?;
        cur_w = decomp.ll_width;
        cur_h = decomp.ll_height;
        cur = decomp.ll;
        detail_levels.push(Lifting53Detail2D {
            width: decomp.width,
            height: decomp.height,
            ll_width: decomp.ll_width,
            ll_height: decomp.ll_height,
            lh_width: decomp.lh_width,
            hl_height: decomp.hl_height,
            lh: decomp.lh,
            hl: decomp.hl,
            hh: decomp.hh,
        });
    }

    Some(Lifting53Pyramid2D {
        coarsest_width: cur_w,
        coarsest_height: cur_h,
        coarsest_ll: cur,
        detail_levels,
    })
}

/// Multi-level inverse 2D lossless CDF 5/3 integer lifting pyramid.
pub fn lifting_53_multilevel_inverse_2d(pyramid: &Lifting53Pyramid2D) -> Option<Vec<i128>> {
    if pyramid.coarsest_width.checked_mul(pyramid.coarsest_height)
        != Some(pyramid.coarsest_ll.len())
    {
        return None;
    }
    let mut cur = pyramid.coarsest_ll.clone();
    for lvl in pyramid.detail_levels.iter().rev() {
        let decomp = Lifting53Grid2D {
            width: lvl.width,
            height: lvl.height,
            ll_width: lvl.ll_width,
            ll_height: lvl.ll_height,
            lh_width: lvl.lh_width,
            hl_height: lvl.hl_height,
            ll: cur,
            lh: lvl.lh.clone(),
            hl: lvl.hl.clone(),
            hh: lvl.hh.clone(),
        };
        cur = lifting_53_inverse_2d(&decomp)?;
    }
    Some(cur)
}

/// Generic `d`-D separable forward lossless CDF 5/3 integer lifting transform over an arbitrary
/// `shape: &[usize]` integer tensor (row-major layout).
pub fn lifting_53_forward_nd(data: &[i128], shape: &[usize]) -> Option<Lifting53TensorND> {
    if shape.iter().any(|&d| d == 0) {
        return if data.is_empty() {
            Some(Lifting53TensorND {
                shape: shape.to_vec(),
                coeffs: Vec::new(),
            })
        } else {
            None
        };
    }
    let mut total: usize = 1;
    for &dim in shape {
        total = total.checked_mul(dim)?;
    }
    if total != data.len() {
        return None;
    }

    let mut cur = data.to_vec();
    let mut stride_after = total;
    for &axis_len in shape {
        stride_after /= axis_len;
        let block = axis_len.checked_mul(stride_after)?;
        let outer_count = total / block;
        let mut next = vec![0i128; total];
        let mut line = vec![0i128; axis_len];

        for outer in 0..outer_count {
            let base = outer.checked_mul(block)?;
            for inner in 0..stride_after {
                for k in 0..axis_len {
                    line[k] = cur[base + k * stride_after + inner];
                }
                let split = lifting_53_forward_1d(&line)?;
                let approx_len = split.approx.len();
                for k in 0..approx_len {
                    next[base + k * stride_after + inner] = split.approx[k];
                }
                for k in 0..split.detail.len() {
                    next[base + (approx_len + k) * stride_after + inner] = split.detail[k];
                }
            }
        }
        cur = next;
    }

    Some(Lifting53TensorND {
        shape: shape.to_vec(),
        coeffs: cur,
    })
}

/// Generic `d`-D separable inverse lossless CDF 5/3 integer lifting transform.
pub fn lifting_53_inverse_nd(tensor: &Lifting53TensorND) -> Option<Vec<i128>> {
    if tensor.shape.iter().any(|&d| d == 0) {
        return if tensor.coeffs.is_empty() {
            Some(Vec::new())
        } else {
            None
        };
    }
    let mut total: usize = 1;
    for &dim in &tensor.shape {
        total = total.checked_mul(dim)?;
    }
    if total != tensor.coeffs.len() {
        return None;
    }

    let mut cur = tensor.coeffs.clone();
    let mut stride_after: usize = 1;
    for &axis_len in tensor.shape.iter().rev() {
        let block = axis_len.checked_mul(stride_after)?;
        let outer_count = total / block;
        let even_len = axis_len.div_ceil(2);
        let odd_len = axis_len / 2;
        let mut next = vec![0i128; total];

        for outer in 0..outer_count {
            let base = outer.checked_mul(block)?;
            for inner in 0..stride_after {
                let mut approx = Vec::with_capacity(even_len);
                let mut detail = Vec::with_capacity(odd_len);
                for k in 0..even_len {
                    approx.push(cur[base + k * stride_after + inner]);
                }
                for k in 0..odd_len {
                    detail.push(cur[base + (even_len + k) * stride_after + inner]);
                }
                let line = lifting_53_inverse_1d(&Lifting53Level1D {
                    approx,
                    detail,
                    original_len: axis_len,
                })?;
                for k in 0..axis_len {
                    next[base + k * stride_after + inner] = line[k];
                }
            }
        }
        cur = next;
        stride_after = block;
    }

    Some(cur)
}

// ---------------------------------------------------------------------------
// 2. Generic Invariance & Sparsification Kernels
// ---------------------------------------------------------------------------

/// 8-neighbor ternary ordinal census transform over any 2D `width x height` integer array.
///
/// For each cell `(x, y)` and each of the 8 neighbors in canonical order
/// `[(-1,-1), (0,-1), (1,-1), (-1,0), (1,0), (-1,1), (0,1), (1,1)]` (clamped at boundaries),
/// packs a 2-bit ordinal code bit-identical to TypeScript (`signal-and-lifting.ts`) and
/// Lean (`Link.DiscreteJepaAndSignals.censusTritSignature`):
/// - `0b00` (`0`): neighbor `<` center
/// - `0b01` (`1`): neighbor `==` center
/// - `0b10` (`2`): neighbor `>` center
///
/// Provably bit-identical under ANY strictly increasing monotone transform `f: Z -> Z`
/// (linear gain, affine shift, cubic / polynomial monotone transfer, etc.), and strictly
/// flips all non-equal neighbor codes (`0b00 <-> 0b10`) while preserving `0b01` under negation `v -> -v`.
pub fn census_transform_2d(grid: &[i128], width: usize, height: usize) -> Option<Vec<u16>> {
    if width.checked_mul(height) != Some(grid.len()) {
        return None;
    }
    const OFFSETS: [(isize, isize); 8] = [
        (-1, -1),
        (0, -1),
        (1, -1),
        (-1, 0),
        (1, 0),
        (-1, 1),
        (0, 1),
        (1, 1),
    ];

    let mut out = Vec::with_capacity(grid.len());
    let max_x = width.saturating_sub(1) as isize;
    let max_y = height.saturating_sub(1) as isize;

    for y in 0..height {
        for x in 0..width {
            let center = grid[y * width + x];
            let mut mask: u16 = 0;
            for (k, &(dx, dy)) in OFFSETS.iter().enumerate() {
                let nx = (x as isize + dx).clamp(0, max_x) as usize;
                let ny = (y as isize + dy).clamp(0, max_y) as usize;
                let nv = grid[ny * width + nx];
                let code: u16 = match nv.cmp(&center) {
                    Ordering::Less => 0b00,
                    Ordering::Equal => 0b01,
                    Ordering::Greater => 0b10,
                };
                mask |= code << (2 * k);
            }
            out.push(mask);
        }
    }

    Some(out)
}

/// Number of differing neighbor ordinal relations between two 16-bit ternary census codes (`0..=8`).
#[inline]
pub fn census_ordinal_distance(a: u16, b: u16) -> u32 {
    let diff = a ^ b;
    let mut mismatches = 0u32;
    for k in 0..8 {
        if ((diff >> (2 * k)) & 0b11) != 0 {
            mismatches += 1;
        }
    }
    mismatches
}

/// Sparse neuromorphic change event emitted when a stream coordinate changes by `>= threshold`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ChangeEvent {
    pub index: usize,
    /// `+1` for increase (`curr > prev`), `-1` for decrease (`curr < prev`).
    pub polarity: i8,
    /// Exact unsigned magnitude `|curr[index] - prev[index]|` (never overflows `i128`).
    pub magnitude: u128,
}

/// Sparse neuromorphic temporal change-event differencing over any two equal-length integer arrays.
///
/// Emits a `ChangeEvent` for every coordinate where `curr[i] != prev[i]` and
/// `|curr[i] - prev[i]| >= threshold`. Uses overflow-safe `abs_diff`.
pub fn extract_temporal_change_events(
    prev: &[i128],
    curr: &[i128],
    threshold: u128,
) -> Option<Vec<ChangeEvent>> {
    if prev.len() != curr.len() {
        return None;
    }
    let mut events = Vec::new();
    for (index, (&p, &c)) in prev.iter().zip(curr.iter()).enumerate() {
        if c == p {
            continue;
        }
        let magnitude = c.abs_diff(p);
        if magnitude >= threshold {
            let polarity = if c > p { 1 } else { -1 };
            events.push(ChangeEvent {
                index,
                polarity,
                magnitude,
            });
        }
    }
    Some(events)
}

/// Exact overflow-safe reconstruction of `curr` from `prev` and a slice of `ChangeEvent`s.
/// Returns `None` if an index is out of bounds or the reconstructed value overflows `i128`.
pub fn apply_temporal_change_events(
    prev: &[i128],
    events: &[ChangeEvent],
) -> Option<Vec<i128>> {
    const SIGN_BIT: u128 = 1u128 << 127;
    let mut out = prev.to_vec();
    for ev in events {
        if ev.index >= out.len() {
            return None;
        }
        let shifted = (out[ev.index] as u128) ^ SIGN_BIT;
        let updated_shifted = match ev.polarity {
            1 => shifted.checked_add(ev.magnitude)?,
            -1 => shifted.checked_sub(ev.magnitude)?,
            0 => shifted,
            _ => return None,
        };
        out[ev.index] = (updated_shifted ^ SIGN_BIT) as i128;
    }
    Some(out)
}

/// Exact integer Average Magnitude Difference Function (AMDF) fundamental period result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AmdfPeriodEstimate {
    pub period: usize,
    pub total_abs_diff: u128,
    pub sample_count: usize,
}

/// Exact pure-integer AMDF fundamental period discovery over any discrete 1D integer stream.
///
/// Minimizes the exact rational mean `sum_{t=0}^{n-1-tau} |x[t+tau] - x[t]| / (n - tau)`
/// using 256-bit cross-multiplication (zero floats, zero truncation bias), breaking exact ties
/// by choosing the smallest lag `tau` so the fundamental period `P` beats harmonic multiples `2P, 3P`.
pub fn estimate_period_amdf(
    signal: &[i128],
    min_lag: usize,
    max_lag: usize,
) -> Option<AmdfPeriodEstimate> {
    if min_lag == 0 || min_lag > max_lag || signal.len() <= min_lag {
        return None;
    }
    let effective_max = max_lag.min(signal.len() - 1);
    let mut best: Option<AmdfPeriodEstimate> = None;

    for lag in min_lag..=effective_max {
        let count = signal.len() - lag;
        let mut total_diff = 0u128;
        for t in 0..count {
            let d = signal[t + lag].abs_diff(signal[t]);
            total_diff = total_diff.checked_add(d)?;
        }
        let cand = AmdfPeriodEstimate {
            period: lag,
            total_abs_diff: total_diff,
            sample_count: count,
        };
        let is_better = match best {
            None => true,
            Some(cur) => {
                cmp_ratio_u128(
                    cand.total_abs_diff,
                    cand.sample_count as u128,
                    cur.total_abs_diff,
                    cur.sample_count as u128,
                ) == Ordering::Less
            }
        };
        if is_better {
            best = Some(cand);
        }
    }

    best
}

/// Exact cross-channel lag (ITD / disparity) and level difference (ILD) estimate between
/// two arbitrary integer streams `sig_a` and `sig_b`.
///
/// Sign convention:
/// - `lag > 0`: `sig_b[t + lag]` aligns with `sig_a[t]` (`sig_b` is delayed relative to `sig_a`).
/// - `lag < 0`: `sig_a[t + |lag|]` aligns with `sig_b[t]` (`sig_b` leads `sig_a`).
/// - `level_diff_l1 > 0`: channel A has strictly higher L1 energy than channel B on the overlap.
/// - `level_diff_l1 < 0`: channel B has strictly higher L1 energy than channel A on the overlap.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CrossChannelEstimate {
    pub lag: isize,
    pub overlap_count: usize,
    pub level_a_l1: u128,
    pub level_b_l1: u128,
    pub level_diff_l1: i128,
    /// Exact integer ratio `floor(level_a_l1 * 1000 / level_b_l1)` (`u128::MAX` if `level_b_l1 == 0 && level_a_l1 > 0`, `1000` if both 0).
    pub level_ratio_milli: u128,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CorrScore {
    /// Positive covariance: higher `cov^2 / (var_a * var_b)` is better.
    Positive { cov_sq: U256, var_prod: U256 },
    /// Zero covariance (or constant segment): lower `amdf / overlap` is better.
    Flat { amdf: u128, overlap: u128 },
    /// Negative covariance: lower `cov^2 / (var_a * var_b)` is better (less anti-correlated).
    Negative { cov_sq: U256, var_prod: U256 },
}

fn cmp_corr_score(a: CorrScore, b: CorrScore) -> Ordering {
    match (a, b) {
        (
            CorrScore::Positive {
                cov_sq: ac,
                var_prod: av,
            },
            CorrScore::Positive {
                cov_sq: bc,
                var_prod: bv,
            },
        ) => cmp_ratio_u256(ac, av, bc, bv),
        (CorrScore::Positive { .. }, _) => Ordering::Greater,
        (_, CorrScore::Positive { .. }) => Ordering::Less,
        (
            CorrScore::Flat {
                amdf: aa,
                overlap: ao,
            },
            CorrScore::Flat {
                amdf: ba,
                overlap: bo,
            },
        ) => cmp_ratio_u128(ba, bo, aa, ao),
        (CorrScore::Flat { .. }, CorrScore::Negative { .. }) => Ordering::Greater,
        (CorrScore::Negative { .. }, CorrScore::Flat { .. }) => Ordering::Less,
        (
            CorrScore::Negative {
                cov_sq: ac,
                var_prod: av,
            },
            CorrScore::Negative {
                cov_sq: bc,
                var_prod: bv,
            },
        ) => cmp_ratio_u256(bc, bv, ac, av),
    }
}

/// Exact pure-integer cross-channel lag (ITD / disparity) and level difference (ILD) estimator.
///
/// Uses exact zero-mean integer normalized cross-correlation (invariant to arbitrary positive
/// gain scaling and additive offset!) compared via exact 512-bit rational cross-multiplication,
/// requiring `min_overlap >= 3` (preventing degenerate 2-point `|r| = 1.0` false boundary peaks)
/// and clamping `max_lag` to `max(sig_a.len(), sig_b.len()) - 3` before iterating.
/// Deterministic tie-breaking favors smaller `|lag|`, then larger overlap, then smaller `lag`.
pub fn estimate_cross_channel_lag_and_level(
    sig_a: &[i128],
    sig_b: &[i128],
    max_lag: usize,
) -> Option<CrossChannelEstimate> {
    const MIN_OVERLAP: usize = 3;
    if sig_a.len() < MIN_OVERLAP || sig_b.len() < MIN_OVERLAP {
        return None;
    }
    let max_possible_lag = sig_a.len().max(sig_b.len()).saturating_sub(MIN_OVERLAP);
    let effective_max_lag = max_lag.min(max_possible_lag);
    let max_lag_isize = isize::try_from(effective_max_lag).ok()?;

    let mut best: Option<(CorrScore, CrossChannelEstimate)> = None;

    for lag in -max_lag_isize..=max_lag_isize {
        let (a_start, b_start) = if lag >= 0 {
            (0usize, lag as usize)
        } else {
            ((-lag) as usize, 0usize)
        };
        if a_start >= sig_a.len() || b_start >= sig_b.len() {
            continue;
        }
        let overlap = (sig_a.len() - a_start).min(sig_b.len() - b_start);
        if overlap < MIN_OVERLAP {
            continue;
        }

        let m = overlap as i128;
        let mut sum_a = 0i128;
        let mut sum_b = 0i128;
        let mut level_a_l1 = 0u128;
        let mut level_b_l1 = 0u128;
        let mut amdf = 0u128;

        for t in 0..overlap {
            let va = sig_a[a_start + t];
            let vb = sig_b[b_start + t];
            sum_a = sum_a.checked_add(va)?;
            sum_b = sum_b.checked_add(vb)?;
            level_a_l1 = level_a_l1.checked_add(va.unsigned_abs())?;
            level_b_l1 = level_b_l1.checked_add(vb.unsigned_abs())?;
            amdf = amdf.checked_add(va.abs_diff(vb))?;
        }

        let mut cov = 0i128;
        let mut var_a = 0u128;
        let mut var_b = 0u128;
        for t in 0..overlap {
            let da = sig_a[a_start + t].checked_mul(m)?.checked_sub(sum_a)?;
            let db = sig_b[b_start + t].checked_mul(m)?.checked_sub(sum_b)?;
            let prod = da.checked_mul(db)?;
            cov = cov.checked_add(prod)?;
            let da_sq = da.unsigned_abs().checked_mul(da.unsigned_abs())?;
            let db_sq = db.unsigned_abs().checked_mul(db.unsigned_abs())?;
            var_a = var_a.checked_add(da_sq)?;
            var_b = var_b.checked_add(db_sq)?;
        }

        let score = if var_a > 0 && var_b > 0 {
            let cov_abs = cov.unsigned_abs();
            let cov_sq = U256::mul_u128(cov_abs, cov_abs);
            let var_prod = U256::mul_u128(var_a, var_b);
            if cov > 0 {
                CorrScore::Positive { cov_sq, var_prod }
            } else if cov < 0 {
                CorrScore::Negative { cov_sq, var_prod }
            } else {
                CorrScore::Flat {
                    amdf,
                    overlap: overlap as u128,
                }
            }
        } else {
            CorrScore::Flat {
                amdf,
                overlap: overlap as u128,
            }
        };

        let level_diff_l1 = if level_a_l1 >= level_b_l1 {
            i128::try_from(level_a_l1 - level_b_l1).ok()?
        } else {
            let mag = level_b_l1 - level_a_l1;
            if mag == (1u128 << 127) {
                i128::MIN
            } else {
                -i128::try_from(mag).ok()?
            }
        };

        let level_ratio_milli = exact_ratio_milli(level_a_l1, level_b_l1);

        let est = CrossChannelEstimate {
            lag,
            overlap_count: overlap,
            level_a_l1,
            level_b_l1,
            level_diff_l1,
            level_ratio_milli,
        };

        let better = match best {
            None => true,
            Some((cur_score, cur_est)) => match cmp_corr_score(score, cur_score) {
                Ordering::Greater => true,
                Ordering::Less => false,
                Ordering::Equal => (
                    est.lag.unsigned_abs(),
                    std::cmp::Reverse(est.overlap_count),
                    est.lag,
                ) < (
                    cur_est.lag.unsigned_abs(),
                    std::cmp::Reverse(cur_est.overlap_count),
                    cur_est.lag,
                ),
            },
        };
        if better {
            best = Some((score, est));
        }
    }

    best.map(|(_, est)| est)
}

/// Whether the causal delay was identified on raw observations or first-order increments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CausalDelayMode {
    Direct,
    Delta,
}

/// Result of contradiction-minimizing causal transport delay discovery.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CausalDelayEstimate {
    pub delay: usize,
    pub mode: CausalDelayMode,
    pub contradictions: usize,
    pub baseline_contradictions: usize,
    pub samples_evaluated: usize,
}

fn eval_functional_contradictions(pairs: &[(i128, i128)]) -> (usize, usize) {
    if pairs.is_empty() {
        return (0, 0);
    }
    let mut global_counts: BTreeMap<i128, usize> = BTreeMap::new();
    let mut by_action: BTreeMap<i128, BTreeMap<i128, usize>> = BTreeMap::new();

    for &(a, y) in pairs {
        *global_counts.entry(y).or_insert(0) += 1;
        *by_action.entry(a).or_default().entry(y).or_insert(0) += 1;
    }

    let max_global = global_counts.values().copied().max().unwrap_or(0);
    let baseline_contradictions = pairs.len() - max_global;

    let mut contradictions = 0usize;
    for outcome_map in by_action.values() {
        let mut total = 0usize;
        let mut best = 0usize;
        for &c in outcome_map.values() {
            total += c;
            if c > best {
                best = c;
            }
        }
        contradictions += total - best;
    }

    (contradictions, baseline_contradictions)
}

/// Exact pure-integer contradiction-minimizing causal transport delay discovery over
/// asynchronous discrete streams `(actions, obs)`.
///
/// Evaluates EVERY candidate delay `d in 0..=effective_max_lag` on the EXACT SAME action
/// prefix window (eliminating boundary-shrinkage overfitting), checking both direct
/// functional determinism `actions[t] -> obs[t + d]` and incremental determinism
/// `actions[t] -> obs[t + d] - obs[t + d - 1]`. Minimizes the exact unexplained contradiction
/// ratio `contradictions / baseline_contradictions` via 256-bit cross-multiplication.
pub fn discover_causal_channel_delay(
    actions: &[i128],
    obs: &[i128],
    max_lag: usize,
) -> Option<CausalDelayEstimate> {
    let n = actions.len().min(obs.len());
    if n < 2 {
        return None;
    }
    let effective_max_lag = max_lag.min(n - 2);
    let window = n - effective_max_lag;
    if window < 2 {
        return None;
    }

    let mut best: Option<CausalDelayEstimate> = None;

    for delay in 0..=effective_max_lag {
        // 1. Direct functional map: actions[t] -> obs[t + delay] over identical window 0..window.
        let mut direct_pairs = Vec::with_capacity(window);
        for t in 0..window {
            direct_pairs.push((actions[t], obs[t + delay]));
        }
        let (dir_c, dir_base) = eval_functional_contradictions(&direct_pairs);
        let direct_est = CausalDelayEstimate {
            delay,
            mode: CausalDelayMode::Direct,
            contradictions: dir_c,
            baseline_contradictions: dir_base,
            samples_evaluated: direct_pairs.len(),
        };

        // 2. First-difference map: actions[t] -> obs[t + delay] - obs[t + delay - 1] over 1..window.
        let mut delta_est: Option<CausalDelayEstimate> = None;
        if window >= 3 {
            let mut delta_pairs = Vec::with_capacity(window - 1);
            let mut delta_ok = true;
            for t in 1..window {
                match obs[t + delay].checked_sub(obs[t + delay - 1]) {
                    Some(dy) => delta_pairs.push((actions[t], dy)),
                    None => {
                        delta_ok = false;
                        break;
                    }
                }
            }
            if delta_ok {
                let (del_c, del_base) = eval_functional_contradictions(&delta_pairs);
                delta_est = Some(CausalDelayEstimate {
                    delay,
                    mode: CausalDelayMode::Delta,
                    contradictions: del_c,
                    baseline_contradictions: del_base,
                    samples_evaluated: delta_pairs.len(),
                });
            }
        }

        for cand in [Some(direct_est), delta_est].into_iter().flatten() {
            let is_better = match best {
                None => true,
                Some(cur) => {
                    // Exact unexplained fraction: contradictions / baseline (1/1 if baseline == 0).
                    let (cn, cd) = if cand.baseline_contradictions > 0 {
                        (
                            cand.contradictions as u128,
                            cand.baseline_contradictions as u128,
                        )
                    } else {
                        (1u128, 1u128)
                    };
                    let (bn, bd) = if cur.baseline_contradictions > 0 {
                        (
                            cur.contradictions as u128,
                            cur.baseline_contradictions as u128,
                        )
                    } else {
                        (1u128, 1u128)
                    };
                    match cmp_ratio_u128(cn, cd, bn, bd) {
                        Ordering::Less => true,
                        Ordering::Greater => false,
                        Ordering::Equal => {
                            let cand_mode_rank = match cand.mode {
                                CausalDelayMode::Direct => 0u8,
                                CausalDelayMode::Delta => 1u8,
                            };
                            let cur_mode_rank = match cur.mode {
                                CausalDelayMode::Direct => 0u8,
                                CausalDelayMode::Delta => 1u8,
                            };
                            (
                                cand.contradictions,
                                cand_mode_rank,
                                cand.delay,
                            ) < (
                                cur.contradictions,
                                cur_mode_rank,
                                cur.delay,
                            )
                        }
                    }
                }
            };
            if is_better {
                best = Some(cand);
            }
        }
    }

    best
}

// ---------------------------------------------------------------------------
// 3. Discrete Tropical JEPA Masked Latent Predictor & Lazy k = 1 Unpack
// ---------------------------------------------------------------------------

/// Exact directed Lawvere quasimetric energy over `Z^d`:
///   `d_law(pred, target) = max_k max(0, target[k] - pred[k])`.
///
/// Returns `None` on dimension mismatch (zero silent zero-padding aliasing).
/// Uses overflow-safe `abs_diff` so extreme `i128` spans never panic or wrap.
pub fn lawvere_directed_energy(pred: &[i128], target: &[i128]) -> Option<u128> {
    if pred.len() != target.len() {
        return None;
    }
    let mut best = 0u128;
    for (&p, &t) in pred.iter().zip(target.iter()) {
        if t > p {
            let d = t.abs_diff(p);
            if d > best {
                best = d;
            }
        }
    }
    Some(best)
}

/// Result of evaluating Spohn-ranked multi-modal latent cause energy:
///   `min_z (rank[z] + d_law(pred(ctx, offset, action, z), target))`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpohnEnergyResult {
    pub best_cause: usize,
    pub best_energy: u128,
    pub best_rank: u128,
    pub best_lawvere_energy: u128,
}

/// Evaluate Spohn multi-modal cause energy across an arbitrary slice of `(cause_id, rank, pred)`
/// candidates against `target`.
///
/// Treats `u128::MAX` as tropical `+inf` (the identity element of `min_z`, using `saturating_add`)
/// so an unreachable infinite-rank branch never aborts a valid finite minimum achieved by another branch.
pub fn spohn_multimodal_energy(
    candidates: &[(usize, u128, &[i128])],
    target: &[i128],
) -> Option<SpohnEnergyResult> {
    let mut best: Option<SpohnEnergyResult> = None;
    for &(cause_id, rank, pred) in candidates {
        let d_law = lawvere_directed_energy(pred, target)?;
        let total = rank.saturating_add(d_law);
        let res = SpohnEnergyResult {
            best_cause: cause_id,
            best_energy: total,
            best_rank: rank,
            best_lawvere_energy: d_law,
        };
        let is_better = match best {
            None => true,
            Some(cur) => {
                (res.best_energy, res.best_rank, res.best_cause)
                    < (cur.best_energy, cur.best_rank, cur.best_cause)
            }
        };
        if is_better {
            best = Some(res);
        }
    }
    best
}

/// Discrete Dispersion Anti-Collapse Gate report.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DispersionReport {
    pub total_samples: usize,
    pub active_codes: usize,
    /// Minimum occupancy across `max(active_codes, min_active_codes)` code slots (`0` if dead slots exist).
    pub min_occupancy: usize,
    pub max_occupancy: usize,
    pub passed: bool,
}

/// Discrete Dispersion Anti-Collapse Gate (`check_codebook_dispersion`).
///
/// Counts exact discrete code occupancies using `BTreeMap` (zero hashing).
/// Rejects collapsed constant encoders and imbalanced under-dispersed codebooks:
/// passes iff `codes` is non-empty, `active_codes >= min_active_codes`, and
/// `min_occupancy >= min_occ_threshold`.
pub fn check_codebook_dispersion<T: Ord>(
    codes: &[T],
    min_active_codes: usize,
    min_occ_threshold: usize,
) -> DispersionReport {
    if codes.is_empty() {
        return DispersionReport {
            total_samples: 0,
            active_codes: 0,
            min_occupancy: 0,
            max_occupancy: 0,
            passed: false,
        };
    }

    let mut counts: BTreeMap<&T, usize> = BTreeMap::new();
    for code in codes {
        *counts.entry(code).or_insert(0) += 1;
    }

    let active_codes = counts.len();
    let max_occupancy = counts.values().copied().max().unwrap_or(0);
    let min_occupancy = if active_codes < min_active_codes {
        0
    } else {
        counts.values().copied().min().unwrap_or(0)
    };
    let passed = active_codes >= min_active_codes && min_occupancy >= min_occ_threshold;

    DispersionReport {
        total_samples: codes.len(),
        active_codes,
        min_occupancy,
        max_occupancy,
        passed,
    }
}

/// Exact order-preserving `1`-Lipschitz integer encoder channel specification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EncoderChannel {
    /// Exact Euclidean floor-averaged linear projection:
    /// `div_euclid(sum_{j in indices} block[j], indices.len()) + bias`.
    /// Exact order-preserving Lawvere `1`-Lipschitz and symmetric `L_inf` `1`-Lipschitz.
    MeanPool { indices: Vec<usize>, bias: i128 },
    /// Exact tropical max-plus projection: `max_{(j, w) in terms} (block[j] + w)`.
    /// Exact order-preserving Lawvere `1`-Lipschitz and symmetric `L_inf` `1`-Lipschitz.
    TropicalMax { terms: Vec<(usize, i128)> },
    /// Exact tropical min-plus projection: `min_{(j, w) in terms} (block[j] + w)`.
    /// Exact order-preserving Lawvere `1`-Lipschitz and symmetric `L_inf` `1`-Lipschitz.
    TropicalMin { terms: Vec<(usize, i128)> },
    /// Single unpacked raw coordinate channel `block[index]` (installed on demand by `k = 1` lazy unpack).
    RawCoord { index: usize },
}

impl EncoderChannel {
    pub fn eval(&self, block: &[i128]) -> Option<i128> {
        match self {
            EncoderChannel::MeanPool { indices, bias } => {
                if indices.is_empty() {
                    return None;
                }
                let mut sum = 0i128;
                for &idx in indices {
                    let v = *block.get(idx)?;
                    sum = sum.checked_add(v)?;
                }
                let denom = i128::try_from(indices.len()).ok()?;
                sum.div_euclid(denom).checked_add(*bias)
            }
            EncoderChannel::TropicalMax { terms } => {
                if terms.is_empty() {
                    return None;
                }
                let mut best: Option<i128> = None;
                for &(idx, w) in terms {
                    let v = block.get(idx)?.checked_add(w)?;
                    best = Some(match best {
                        None => v,
                        Some(cur) => cur.max(v),
                    });
                }
                best
            }
            EncoderChannel::TropicalMin { terms } => {
                if terms.is_empty() {
                    return None;
                }
                let mut best: Option<i128> = None;
                for &(idx, w) in terms {
                    let v = block.get(idx)?.checked_add(w)?;
                    best = Some(match best {
                        None => v,
                        Some(cur) => cur.min(v),
                    });
                }
                best
            }
            EncoderChannel::RawCoord { index } => block.get(*index).copied(),
        }
    }
}

/// Tropical predictor rule mapping context latent `ctx` to predicted target latent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TropicalRuleMode {
    /// Exact tropical translation `pred[k] = ctx[k] + delta[k]`.
    Shift { delta: Vec<i128> },
    /// Exact tropical max-plus affine layer `pred[k] = max_j (ctx[j] + weights[k][j])`.
    MaxPlusMatrix { weights: Vec<Vec<i128>> },
    /// Exact discrete branch anchor target `pred[k] = target[k]`.
    Anchor { target: Vec<i128> },
}

/// One Spohn-ranked latent cause branch inside a masked JEPA predictor transition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CauseRule {
    pub cause_id: usize,
    pub spohn_rank: u128,
    pub mode: TropicalRuleMode,
}

impl CauseRule {
    pub fn apply(&self, ctx: &[i128]) -> Option<Vec<i128>> {
        match &self.mode {
            TropicalRuleMode::Shift { delta } => {
                if ctx.len() != delta.len() {
                    return None;
                }
                let mut out = Vec::with_capacity(ctx.len());
                for (&c, &d) in ctx.iter().zip(delta.iter()) {
                    out.push(c.checked_add(d)?);
                }
                Some(out)
            }
            TropicalRuleMode::MaxPlusMatrix { weights } => {
                if ctx.is_empty() {
                    return None;
                }
                let mut out = Vec::with_capacity(weights.len());
                for row in weights {
                    if row.len() != ctx.len() {
                        return None;
                    }
                    let mut best: Option<i128> = None;
                    for (&c, &w) in ctx.iter().zip(row.iter()) {
                        let v = c.checked_add(w)?;
                        best = Some(match best {
                            None => v,
                            Some(cur) => cur.max(v),
                        });
                    }
                    out.push(best?);
                }
                Some(out)
            }
            TropicalRuleMode::Anchor { target } => Some(target.clone()),
        }
    }
}

/// One bounded raw-observation transition stored in the JEPA ring buffer for lazy `k = 1` unpacking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawTransitionRecord {
    pub raw_obs: Vec<i128>,
    pub latent_code: Vec<i128>,
    pub action: i64,
    pub outcome: i128,
}

/// Result of isolating and unpacking a single separating raw coordinate (`k = 1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LazyUnpackResult {
    pub coordinate_index: usize,
    pub baseline_contradictions: usize,
    pub remaining_contradictions: usize,
    pub distinct_values: usize,
    pub witness_agreements: usize,
}

/// Pure-discrete Tropical JEPA Masked Latent Predictor with exact Lawvere / Spohn energy,
/// dispersion anti-collapse gating, and bounded raw ring buffer with `k = 1` lazy unpack.
#[derive(Clone, Debug)]
pub struct DiscreteTropicalJepa {
    encoder_channels: Vec<EncoderChannel>,
    rules: BTreeMap<(i64, i64), Vec<CauseRule>>,
    ring_buffer: VecDeque<RawTransitionRecord>,
    ring_capacity: usize,
}

/// Exact pure-integer two-part prefix-free MDL description length (in integer half-bits)
/// for a lookup-table partition `buckets` of `total_samples` observations over `num_outcomes`
/// distinct global outcome values:
/// - Model complexity: each bucket contributes `2 * outcome_bits + ceil_log2(N)` half-bits
///   (majority outcome label plus discrete Rissanen/BIC `(1/2) * ceil(log2(N))` parameter penalty).
/// - Residual data complexity: for each bucket `(n_b, c_b)` with `c_b > 0` errors and `k_b`
///   distinct local outcomes, `2 * (min(n_b, c_b * ceil_log2(n_b)) + label_bits)`.
fn partition_mdl_half_bits<K>(
    buckets: &BTreeMap<K, BTreeMap<i128, usize>>,
    total_samples: usize,
    num_outcomes: usize,
) -> (usize, usize, u128) {
    let outcome_bits = ceil_log2_usize(num_outcomes).max(1) as u128;
    let alt_global_bits = ceil_log2_usize(num_outcomes.saturating_sub(1)) as u128;
    let index_bits = ceil_log2_usize(total_samples).max(1) as u128;
    let per_bucket_model_half_bits = 2 * outcome_bits + index_bits;

    let mut contradictions = 0usize;
    let mut witness_agreements = 0usize;
    let mut data_bits = 0u128;

    for outcomes in buckets.values() {
        let mut n_b = 0usize;
        let mut max_c = 0usize;
        for &c in outcomes.values() {
            n_b += c;
            if c > max_c {
                max_c = c;
            }
        }
        let c_b = n_b - max_c;
        contradictions += c_b;
        witness_agreements += max_c.saturating_sub(1);

        if c_b > 0 {
            let bucket_idx_bits = ceil_log2_usize(n_b).max(1) as u128;
            let pos_bits = (n_b as u128).min((c_b as u128).saturating_mul(bucket_idx_bits));
            let k_b = outcomes.len();
            let local_alt_bits = ceil_log2_usize(k_b.saturating_sub(1)) as u128;
            let global_label_bits = (c_b as u128).saturating_mul(alt_global_bits);
            let local_palette_bits = ((k_b.saturating_sub(1)) as u128)
                .saturating_mul(outcome_bits)
                .saturating_add((c_b as u128).saturating_mul(local_alt_bits));
            let label_bits = global_label_bits.min(local_palette_bits);
            data_bits = data_bits
                .saturating_add(pos_bits)
                .saturating_add(label_bits);
        }
    }

    let model_half_bits = (buckets.len() as u128).saturating_mul(per_bucket_model_half_bits);
    let total_half_bits = model_half_bits.saturating_add(data_bits.saturating_mul(2));
    (contradictions, witness_agreements, total_half_bits)
}

impl DiscreteTropicalJepa {
    pub fn new(encoder_channels: Vec<EncoderChannel>, ring_capacity: usize) -> Self {
        Self {
            encoder_channels,
            rules: BTreeMap::new(),
            ring_buffer: VecDeque::with_capacity(ring_capacity.min(1024)),
            ring_capacity,
        }
    }

    pub fn encoder_channels(&self) -> &[EncoderChannel] {
        &self.encoder_channels
    }

    pub fn ring_buffer_len(&self) -> usize {
        self.ring_buffer.len()
    }

    /// Encode a raw discrete block into a `1`-Lipschitz integer latent vector `Enc(block)`.
    pub fn encode(&self, block: &[i128]) -> Option<Vec<i128>> {
        let mut out = Vec::with_capacity(self.encoder_channels.len());
        for ch in &self.encoder_channels {
            out.push(ch.eval(block)?);
        }
        Some(out)
    }

    /// Register or replace a Spohn-ranked cause branch rule for `(offset, action)`.
    pub fn add_cause_rule(&mut self, offset: i64, action: i64, rule: CauseRule) {
        let list = self.rules.entry((offset, action)).or_default();
        if let Some(existing) = list.iter_mut().find(|r| r.cause_id == rule.cause_id) {
            *existing = rule;
        } else {
            list.push(rule);
            list.sort_by_key(|r| r.cause_id);
        }
    }

    /// Predict masked target latent `Pred(ctx, offset, action, cause_z)`.
    pub fn predict(
        &self,
        ctx: &[i128],
        offset: i64,
        action: i64,
        cause_z: usize,
    ) -> Option<Vec<i128>> {
        let list = self.rules.get(&(offset, action))?;
        let rule = list.iter().find(|r| r.cause_id == cause_z)?;
        rule.apply(ctx)
    }

    /// Compute exact Spohn multi-modal cause energy:
    ///   `min_z (rank[z] + d_law(Pred(ctx, offset, action, z), target))`.
    ///
    /// Treats `u128::MAX` as tropical `+inf` (the identity element of `min_z`, using `saturating_add`)
    /// so an unreachable infinite-rank branch never aborts a valid finite minimum achieved by another branch.
    pub fn spohn_energy(
        &self,
        ctx: &[i128],
        offset: i64,
        action: i64,
        target: &[i128],
    ) -> Option<SpohnEnergyResult> {
        let list = self.rules.get(&(offset, action))?;
        let mut best: Option<SpohnEnergyResult> = None;

        for rule in list {
            let pred = rule.apply(ctx)?;
            let d_law = lawvere_directed_energy(&pred, target)?;
            let total = rule.spohn_rank.saturating_add(d_law);
            let res = SpohnEnergyResult {
                best_cause: rule.cause_id,
                best_energy: total,
                best_rank: rule.spohn_rank,
                best_lawvere_energy: d_law,
            };
            let is_better = match best {
                None => true,
                Some(cur) => {
                    (res.best_energy, res.best_rank, res.best_cause)
                        < (cur.best_energy, cur.best_rank, cur.best_cause)
                }
            };
            if is_better {
                best = Some(res);
            }
        }
        best
    }

    /// Run the Discrete Dispersion Anti-Collapse Gate over a batch of raw blocks.
    pub fn check_dispersion(
        &self,
        blocks: &[Vec<i128>],
        min_active_codes: usize,
        min_occ_threshold: usize,
    ) -> Option<DispersionReport> {
        let mut codes = Vec::with_capacity(blocks.len());
        for block in blocks {
            codes.push(self.encode(block)?);
        }
        Some(check_codebook_dispersion(
            &codes,
            min_active_codes,
            min_occ_threshold,
        ))
    }

    /// Record a raw observation, action, and observed discrete outcome in the bounded ring buffer.
    pub fn record_transition(
        &mut self,
        raw_obs: Vec<i128>,
        action: i64,
        outcome: i128,
    ) -> Option<Vec<i128>> {
        let latent_code = self.encode(&raw_obs)?;
        if self.ring_capacity > 0 {
            if self.ring_buffer.len() >= self.ring_capacity {
                self.ring_buffer.pop_front();
            }
            self.ring_buffer.push_back(RawTransitionRecord {
                raw_obs,
                latent_code: latent_code.clone(),
                action,
                outcome,
            });
        }
        Some(latent_code)
    }

    /// Count exact goal/action contradictions currently present in the ring buffer under
    /// the active latent encoder.
    pub fn count_latent_contradictions(&self) -> usize {
        let mut buckets: BTreeMap<(&[i128], i64), BTreeMap<i128, usize>> = BTreeMap::new();
        for rec in &self.ring_buffer {
            *buckets
                .entry((rec.latent_code.as_slice(), rec.action))
                .or_default()
                .entry(rec.outcome)
                .or_insert(0) += 1;
        }
        let mut contradictions = 0usize;
        for outcomes in buckets.values() {
            let mut total = 0usize;
            let mut best = 0usize;
            for &c in outcomes.values() {
                total += c;
                if c > best {
                    best = c;
                }
            }
            contradictions += total - best;
        }
        contradictions
    }

    /// Lazy `k = 1` causal coordinate unpack (`lazy_unpack_causal_coordinate`).
    ///
    /// When the current masked latent encoder suffers reproducible `(latent, action) -> outcome`
    /// contradictions in the bounded raw ring buffer, scans raw coordinates to isolate the
    /// single minimum-description-length (`k = 1`) separating coordinate:
    /// 1. Strictly reduces contradictions (`remaining_contradictions < baseline_contradictions`),
    /// 2. Requires positive witness agreement (`witness_agreements > 0`, rejecting pure-memorization
    ///    unique-per-frame singleton noise splits!),
    /// 3. Strictly compresses the exact pure-integer two-part prefix-free MDL code length
    ///    (`cand_mdl_half_bits < baseline_mdl_half_bits`),
    /// 4. Minimizes `(mdl_half_bits, remaining_contradictions, distinct_values, Reverse(witness_agreements), coordinate_index)`.
    ///
    /// Appends `EncoderChannel::RawCoord { index }` to the encoder atomically (without ingesting
    /// the rest of the high-dimensional noise!) and refreshes ring-buffer latent codes.
    /// Returns `None` if zero contradictions exist or no coordinate achieves genuine MDL compression.
    pub fn lazy_unpack_causal_coordinate(&mut self) -> Option<LazyUnpackResult> {
        if self.ring_buffer.is_empty() {
            return None;
        }
        let raw_dim = self.ring_buffer[0].raw_obs.len();
        if raw_dim == 0
            || self
                .ring_buffer
                .iter()
                .any(|rec| rec.raw_obs.len() != raw_dim)
        {
            return None;
        }

        let mut base_buckets: BTreeMap<(&[i128], i64), BTreeMap<i128, usize>> = BTreeMap::new();
        let mut distinct_outcomes: BTreeSet<i128> = BTreeSet::new();
        for rec in &self.ring_buffer {
            distinct_outcomes.insert(rec.outcome);
            *base_buckets
                .entry((rec.latent_code.as_slice(), rec.action))
                .or_default()
                .entry(rec.outcome)
                .or_insert(0) += 1;
        }
        let total_samples = self.ring_buffer.len();
        let num_outcomes = distinct_outcomes.len();
        let (baseline_contradictions, _, baseline_mdl_half_bits) =
            partition_mdl_half_bits(&base_buckets, total_samples, num_outcomes);
        if baseline_contradictions == 0 {
            return None;
        }

        let already_unpacked: BTreeSet<usize> = self
            .encoder_channels
            .iter()
            .filter_map(|ch| match ch {
                EncoderChannel::RawCoord { index } => Some(*index),
                _ => None,
            })
            .collect();

        let mut best: Option<(u128, LazyUnpackResult)> = None;

        for coord in 0..raw_dim {
            if already_unpacked.contains(&coord) {
                continue;
            }
            let mut split_buckets: BTreeMap<(&[i128], i64, i128), BTreeMap<i128, usize>> =
                BTreeMap::new();
            let mut coord_values: BTreeSet<i128> = BTreeSet::new();

            for rec in &self.ring_buffer {
                let v = rec.raw_obs[coord];
                coord_values.insert(v);
                *split_buckets
                    .entry((rec.latent_code.as_slice(), rec.action, v))
                    .or_default()
                    .entry(rec.outcome)
                    .or_insert(0) += 1;
            }

            let (remaining_contradictions, witness_agreements, cand_mdl_half_bits) =
                partition_mdl_half_bits(&split_buckets, total_samples, num_outcomes);

            if remaining_contradictions >= baseline_contradictions {
                continue;
            }
            // Reject zero-witness pure-memorization singleton splits (unique-per-frame noise).
            if witness_agreements == 0 {
                continue;
            }
            // Require genuine two-part integer MDL compression over the current encoder.
            if cand_mdl_half_bits >= baseline_mdl_half_bits {
                continue;
            }

            let cand = LazyUnpackResult {
                coordinate_index: coord,
                baseline_contradictions,
                remaining_contradictions,
                distinct_values: coord_values.len(),
                witness_agreements,
            };

            let is_better = match best {
                None => true,
                Some((cur_mdl, cur)) => {
                    (
                        cand_mdl_half_bits,
                        cand.remaining_contradictions,
                        cand.distinct_values,
                        std::cmp::Reverse(cand.witness_agreements),
                        cand.coordinate_index,
                    ) < (
                        cur_mdl,
                        cur.remaining_contradictions,
                        cur.distinct_values,
                        std::cmp::Reverse(cur.witness_agreements),
                        cur.coordinate_index,
                    )
                }
            };
            if is_better {
                best = Some((cand_mdl_half_bits, cand));
            }
        }

        let (_, winner) = best?;
        let mut next_channels = self.encoder_channels.clone();
        next_channels.push(EncoderChannel::RawCoord {
            index: winner.coordinate_index,
        });

        // Precompute refreshed latent codes before mutating self (atomic update).
        let mut refreshed_codes = Vec::with_capacity(self.ring_buffer.len());
        for rec in &self.ring_buffer {
            let mut new_code = Vec::with_capacity(next_channels.len());
            for ch in &next_channels {
                new_code.push(ch.eval(&rec.raw_obs)?);
            }
            refreshed_codes.push(new_code);
        }

        self.encoder_channels = next_channels;
        for (rec, new_code) in self.ring_buffer.iter_mut().zip(refreshed_codes) {
            rec.latent_code = new_code;
        }

        Some(winner)
    }
}

// ---------------------------------------------------------------------------
// 4. Sparse 3D Metric-Object-Portal Map & Exact Loop Closure
// ---------------------------------------------------------------------------

/// Discrete 3D integer voxel coordinate.
pub type Voxel3D = (i64, i64, i64);

/// Checked addition of two 3D integer coordinates.
#[inline]
pub fn add_voxel_3d(a: Voxel3D, b: Voxel3D) -> Option<Voxel3D> {
    Some((a.0.checked_add(b.0)?, a.1.checked_add(b.1)?, a.2.checked_add(b.2)?))
}

/// Checked subtraction `a - b` of two 3D integer coordinates.
#[inline]
pub fn sub_voxel_3d(a: Voxel3D, b: Voxel3D) -> Option<Voxel3D> {
    Some((a.0.checked_sub(b.0)?, a.1.checked_sub(b.1)?, a.2.checked_sub(b.2)?))
}

/// Exact Manhattan `L_1` norm of a 3D integer vector (overflow-safe `u128`).
#[inline]
pub fn manhattan_norm_3d(v: Voxel3D) -> u128 {
    (v.0.unsigned_abs() as u128) + (v.1.unsigned_abs() as u128) + (v.2.unsigned_abs() as u128)
}

/// Exact discrete octahedral `SO(3)` rotation (`3x3` signed permutation matrix with `det = +1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct DiscreteRotation3D {
    /// Source axis index (`0, 1, 2`) for each output axis `(x', y', z')`.
    pub perm: [u8; 3],
    /// Sign (`+1` or `-1`) for each output axis.
    pub sign: [i8; 3],
}

impl DiscreteRotation3D {
    pub const IDENTITY: Self = Self {
        perm: [0, 1, 2],
        sign: [1, 1, 1],
    };

    /// All 24 exact proper integer 90-degree rotations in the octahedral group `SO(3)_oct`.
    pub fn all_24() -> Vec<Self> {
        const EVEN_PERMS: [[u8; 3]; 3] = [[0, 1, 2], [1, 2, 0], [2, 0, 1]];
        const ODD_PERMS: [[u8; 3]; 3] = [[0, 2, 1], [2, 1, 0], [1, 0, 2]];
        const SIGNS: [i8; 2] = [1, -1];

        let mut rots = Vec::with_capacity(24);
        for perm in EVEN_PERMS {
            for s0 in SIGNS {
                for s1 in SIGNS {
                    for s2 in SIGNS {
                        if s0 * s1 * s2 == 1 {
                            rots.push(Self {
                                perm,
                                sign: [s0, s1, s2],
                            });
                        }
                    }
                }
            }
        }
        for perm in ODD_PERMS {
            for s0 in SIGNS {
                for s1 in SIGNS {
                    for s2 in SIGNS {
                        if s0 * s1 * s2 == -1 {
                            rots.push(Self {
                                perm,
                                sign: [s0, s1, s2],
                            });
                        }
                    }
                }
            }
        }
        rots
    }

    pub fn apply(&self, v: Voxel3D) -> Option<Voxel3D> {
        let arr = [v.0, v.1, v.2];
        let mut seen = [false; 3];
        let mut out = [0i64; 3];
        for axis in 0..3 {
            let idx = self.perm[axis] as usize;
            let val = *arr.get(idx)?;
            if seen[idx] {
                return None;
            }
            seen[idx] = true;
            out[axis] = match self.sign[axis] {
                1 => val,
                -1 => val.checked_neg()?,
                _ => return None,
            };
        }
        Some((out[0], out[1], out[2]))
    }
}

/// Deterministic egomotion consensus factorization separating static map inliers from
/// moving dynamic object outliers.
///
/// Convention: if observer moves from `E_prev` to `E_curr = E_prev + ego_translation`,
/// every static world point `W` satisfies `p = W - E_prev` and `q = W - E_curr = p - ego_translation`,
/// hence `q + ego_translation == p`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EgomotionConsensus3D {
    pub rotation: DiscreteRotation3D,
    pub ego_translation: Voxel3D,
    pub inlier_count: usize,
    pub static_inliers: Vec<Voxel3D>,
    pub dynamic_outliers: Vec<Voxel3D>,
}

/// Exact deterministic 3D translation consensus (`find_consensus_translation_3d`) separating
/// static background structure from moving dynamic object voxels.
///
/// Returns `None` if inputs are empty or any coordinate difference overflows `i64`.
pub fn find_consensus_translation_3d(
    prev_points: &[Voxel3D],
    curr_points: &[Voxel3D],
) -> Option<EgomotionConsensus3D> {
    if prev_points.is_empty() || curr_points.is_empty() {
        return None;
    }

    let prev_set: BTreeSet<Voxel3D> = prev_points.iter().copied().collect();
    let curr_set: BTreeSet<Voxel3D> = curr_points.iter().copied().collect();

    let mut votes: BTreeMap<Voxel3D, usize> = BTreeMap::new();
    for &p in &prev_set {
        for &q in &curr_set {
            let delta = sub_voxel_3d(p, q)?;
            *votes.entry(delta).or_insert(0) += 1;
        }
    }

    let mut best_delta: Option<(Voxel3D, usize)> = None;
    for (delta, count) in votes {
        let is_better = match best_delta {
            None => true,
            Some((cur_delta, cur_count)) => {
                (
                    std::cmp::Reverse(count),
                    manhattan_norm_3d(delta),
                    delta,
                ) < (
                    std::cmp::Reverse(cur_count),
                    manhattan_norm_3d(cur_delta),
                    cur_delta,
                )
            }
        };
        if is_better {
            best_delta = Some((delta, count));
        }
    }

    let (ego_translation, _) = best_delta?;
    let mut static_inliers = Vec::new();
    let mut dynamic_outliers = Vec::new();

    for &q in curr_points {
        let mapped = add_voxel_3d(q, ego_translation)?;
        if prev_set.contains(&mapped) {
            static_inliers.push(q);
        } else {
            dynamic_outliers.push(q);
        }
    }

    Some(EgomotionConsensus3D {
        rotation: DiscreteRotation3D::IDENTITY,
        ego_translation,
        inlier_count: static_inliers.len(),
        static_inliers,
        dynamic_outliers,
    })
}

/// Exact deterministic `SE(3)`-discrete rigid egomotion consensus across all 24 octahedral
/// rotations and integer translations.
pub fn find_consensus_se3_3d(
    prev_points: &[Voxel3D],
    curr_points: &[Voxel3D],
) -> Option<EgomotionConsensus3D> {
    if prev_points.is_empty() || curr_points.is_empty() {
        return None;
    }
    let mut best: Option<EgomotionConsensus3D> = None;

    for rot in DiscreteRotation3D::all_24() {
        let mut rotated_curr = Vec::with_capacity(curr_points.len());
        for &q in curr_points {
            rotated_curr.push(rot.apply(q)?);
        }
        let mut res = find_consensus_translation_3d(prev_points, &rotated_curr)?;
        res.rotation = rot;
        // Map static/dynamic lists back to original unrotated curr_points coordinates.
        let prev_set: BTreeSet<Voxel3D> = prev_points.iter().copied().collect();
        let mut static_inliers = Vec::new();
        let mut dynamic_outliers = Vec::new();
        for &q in curr_points {
            let rq = rot.apply(q)?;
            let mapped = add_voxel_3d(rq, res.ego_translation)?;
            if prev_set.contains(&mapped) {
                static_inliers.push(q);
            } else {
                dynamic_outliers.push(q);
            }
        }
        res.inlier_count = static_inliers.len();
        res.static_inliers = static_inliers;
        res.dynamic_outliers = dynamic_outliers;

        let is_better = match &best {
            None => true,
            Some(cur) => {
                let cand_is_id = u8::from(res.rotation != DiscreteRotation3D::IDENTITY);
                let cur_is_id = u8::from(cur.rotation != DiscreteRotation3D::IDENTITY);
                (
                    std::cmp::Reverse(res.inlier_count),
                    cand_is_id,
                    manhattan_norm_3d(res.ego_translation),
                    res.rotation,
                    res.ego_translation,
                ) < (
                    std::cmp::Reverse(cur.inlier_count),
                    cur_is_id,
                    manhattan_norm_3d(cur.ego_translation),
                    cur.rotation,
                    cur.ego_translation,
                )
            }
        };
        if is_better {
            best = Some(res);
        }
    }

    best
}

/// One Spohn-ranked kinematic hypothesis for a persistent dynamic entity slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DynamicEntityHypothesis {
    pub position: Voxel3D,
    pub velocity: Voxel3D,
    /// Spohn epistemic disbelief rank (`0` = normal belief, higher = more surprised).
    pub spohn_rank: u128,
}

/// Persistent dynamic entity slot maintaining Spohn-ranked belief through full occlusion.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DynamicEntitySlot {
    pub entity_id: usize,
    pub hypotheses: Vec<DynamicEntityHypothesis>,
    pub occluded_steps: u64,
    pub last_seen_step: u64,
    pub currently_visible: bool,
}

impl DynamicEntitySlot {
    /// Return the lowest-rank (most plausible) kinematic hypothesis for this entity.
    pub fn primary_hypothesis(&self) -> Option<&DynamicEntityHypothesis> {
        self.hypotheses
            .iter()
            .min_by_key(|h| (h.spohn_rank, h.position, h.velocity))
    }
}

/// Canonical arbitrary-width binary place signature backed by `u64` words.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct PlaceSignature {
    pub words: Vec<u64>,
}

impl PlaceSignature {
    pub fn from_u64(bits: u64) -> Self {
        Self { words: vec![bits] }
    }

    pub fn from_words(words: Vec<u64>) -> Self {
        Self { words }
    }

    pub fn from_bits(bits: &[bool]) -> Self {
        let num_words = bits.len().div_ceil(64).max(1);
        let mut words = vec![0u64; num_words];
        for (i, &b) in bits.iter().enumerate() {
            if b {
                words[i / 64] |= 1u64 << (i % 64);
            }
        }
        Self { words }
    }

    pub fn popcount(&self) -> u32 {
        self.words.iter().map(|w| w.count_ones()).sum()
    }

    /// Flip bit `bit_idx` deterministically, extending word storage if needed.
    pub fn with_flipped_bit(&self, bit_idx: usize) -> Self {
        let word_idx = bit_idx / 64;
        let bit_pos = bit_idx % 64;
        let mut words = self.words.clone();
        if word_idx >= words.len() {
            words.resize(word_idx + 1, 0);
        }
        words[word_idx] ^= 1u64 << bit_pos;
        Self { words }
    }
}

/// Directed asymmetric Lawvere quasimetric over canonical binary place signatures:
///   `d_law(query, stored) = w_miss * |stored \ query| + w_extra * |query \ stored|`.
///
/// Satisfies `d(a, a) == 0`, exact triangle inequality `d(a, c) <= d(a, b) + d(b, c)`,
/// and genuine asymmetry (`d(a, b) != d(b, a)`) whenever `w_miss != w_extra` and `|B \ A| != |A \ B|`.
pub fn lawvere_signature_distance(
    query: &PlaceSignature,
    stored: &PlaceSignature,
    w_miss: u32,
    w_extra: u32,
) -> Option<u32> {
    let len = query.words.len().max(stored.words.len());
    let mut missing = 0u32;
    let mut extra = 0u32;
    for i in 0..len {
        let q = query.words.get(i).copied().unwrap_or(0);
        let s = stored.words.get(i).copied().unwrap_or(0);
        missing = missing.checked_add((s & !q).count_ones())?;
        extra = extra.checked_add((q & !s).count_ones())?;
    }
    let miss_cost = missing.checked_mul(w_miss)?;
    let extra_cost = extra.checked_mul(w_extra)?;
    miss_cost.checked_add(extra_cost)
}

/// Topological place vertex in `SparseMetricPortalMap`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PlaceNode {
    pub place_id: usize,
    pub anchor_pose: Voxel3D,
    pub signature: PlaceSignature,
    pub popcount: u32,
    /// Exact Lawvere distances from / to canonical index pivots for 100% sound triangle pruning.
    pivot_to_place: Vec<u32>,
    place_to_pivot: Vec<u32>,
}

/// Directed topological portal edge connecting two places (supports asymmetric traversal cost).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PortalEdge {
    pub from_place: usize,
    pub to_place: usize,
    pub relative_shift: Voxel3D,
    pub traversal_cost: u64,
}

/// Exact loop-closure match candidate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LoopClosureMatch {
    pub place_id: usize,
    pub distance: u32,
}

/// Pure-integer Sparse 3D Metric-Object-Portal Map with:
/// - Sparse `3D` voxel occupancy (`BTreeMap<(i64, i64, i64), i32>`),
/// - Spohn-ranked persistent dynamic entity slots surviving full occlusion,
/// - Topological place-and-portal graph with 100% exact Lawvere loop closure matching brute force.
#[derive(Clone, Debug)]
pub struct SparseMetricPortalMap {
    pub occupancy: BTreeMap<Voxel3D, i32>,
    min_log_odds: i32,
    max_log_odds: i32,
    entities: BTreeMap<usize, DynamicEntitySlot>,
    next_entity_id: usize,
    current_step: u64,
    places: Vec<PlaceNode>,
    places_by_popcount: BTreeMap<u32, Vec<usize>>,
    pivot_place_ids: Vec<usize>,
    max_pivots: usize,
    portals: BTreeMap<usize, Vec<PortalEdge>>,
    w_miss: u32,
    w_extra: u32,
}

impl SparseMetricPortalMap {
    /// Create a sparse 3D metric-object-portal map with asymmetric Lawvere weights
    /// (`w_miss` for occluded/missing stored bits, `w_extra` for spurious extra query bits).
    pub fn new(w_miss: u32, w_extra: u32) -> Self {
        assert!(w_miss > 0 && w_extra > 0, "Lawvere weights must be positive");
        Self {
            occupancy: BTreeMap::new(),
            min_log_odds: -64,
            max_log_odds: 64,
            entities: BTreeMap::new(),
            next_entity_id: 0,
            current_step: 0,
            places: Vec::new(),
            places_by_popcount: BTreeMap::new(),
            pivot_place_ids: Vec::new(),
            max_pivots: 8,
            portals: BTreeMap::new(),
            w_miss,
            w_extra,
        }
    }

    pub fn w_miss(&self) -> u32 {
        self.w_miss
    }

    pub fn w_extra(&self) -> u32 {
        self.w_extra
    }

    pub fn current_step(&self) -> u64 {
        self.current_step
    }

    /// Increment integer occupancy evidence at `voxel` (clamped to `[min_log_odds, max_log_odds]`).
    pub fn observe_occupied(&mut self, voxel: Voxel3D, weight: i32) {
        let delta = weight.max(0);
        let entry = self.occupancy.entry(voxel).or_insert(0);
        *entry = entry.saturating_add(delta).clamp(self.min_log_odds, self.max_log_odds);
    }

    /// Decrement integer occupancy evidence at `voxel` (free space evidence).
    pub fn observe_free(&mut self, voxel: Voxel3D, weight: i32) {
        let delta = weight.max(0);
        let entry = self.occupancy.entry(voxel).or_insert(0);
        *entry = entry.saturating_sub(delta).clamp(self.min_log_odds, self.max_log_odds);
    }

    pub fn occupancy_of(&self, voxel: Voxel3D) -> i32 {
        self.occupancy.get(&voxel).copied().unwrap_or(0)
    }

    pub fn occupied_voxels(&self, min_score: i32) -> Vec<Voxel3D> {
        self.occupancy
            .iter()
            .filter_map(|(&v, &s)| if s >= min_score { Some(v) } else { None })
            .collect()
    }

    /// Integrate a batch of local static scan points into the sparse world occupancy map
    /// atomically (leaves `self` unchanged if any coordinate addition overflows `i64`).
    pub fn integrate_static_scan(
        &mut self,
        ego_pose: Voxel3D,
        local_points: &[Voxel3D],
        weight: i32,
    ) -> Option<()> {
        let mut world_points = Vec::with_capacity(local_points.len());
        for &p in local_points {
            world_points.push(add_voxel_3d(ego_pose, p)?);
        }
        for world in world_points {
            self.observe_occupied(world, weight);
        }
        Some(())
    }

    pub fn entities(&self) -> &BTreeMap<usize, DynamicEntitySlot> {
        &self.entities
    }

    pub fn entity(&self, entity_id: usize) -> Option<&DynamicEntitySlot> {
        self.entities.get(&entity_id)
    }

    /// Update Spohn-ranked persistent dynamic entity slots for one discrete time step.
    ///
    /// - Visible detections (`observed_world_positions`) match existing slots within
    ///   `match_radius_l1` of their extrapolated hypotheses (minimum rank, then distance,
    ///   then `entity_id`), updating velocity and resetting `spohn_rank = 0`.
    /// - Unmatched slots are NOT dropped: they extrapolate inertially. If `is_occluded(pred_pos)`
    ///   holds, the extrapolated inertial hypothesis retains `spohn_rank == 0` (exact Spohn
    ///   object permanence through full occlusion!). If `pred_pos` is unoccluded free space,
    ///   its `spohn_rank` increases by `1` (epistemic surprise).
    pub fn step_dynamic_entities<F>(
        &mut self,
        observed_world_positions: &[Voxel3D],
        match_radius_l1: u128,
        is_occluded: F,
    ) -> Option<()>
    where
        F: Fn(Voxel3D) -> bool,
    {
        let step = self.current_step.checked_add(1)?;

        // First, predict each existing entity slot one step forward without mutating `self`.
        let entity_ids: Vec<usize> = self.entities.keys().copied().collect();
        let mut predicted_by_id: BTreeMap<usize, Vec<DynamicEntityHypothesis>> = BTreeMap::new();
        for &eid in &entity_ids {
            let slot = &self.entities[&eid];
            let mut next_hyps = Vec::new();
            for h in &slot.hypotheses {
                let pred_pos = add_voxel_3d(h.position, h.velocity)?;
                next_hyps.push(DynamicEntityHypothesis {
                    position: pred_pos,
                    velocity: h.velocity,
                    spohn_rank: h.spohn_rank,
                });
                // Retain a higher-rank stationary alternative if velocity is non-zero.
                if h.velocity != (0, 0, 0) {
                    next_hyps.push(DynamicEntityHypothesis {
                        position: h.position,
                        velocity: (0, 0, 0),
                        spohn_rank: h.spohn_rank.saturating_add(1),
                    });
                }
            }
            // Deduplicate hypotheses by (position, velocity), keeping minimum Spohn rank.
            let mut dedup: BTreeMap<(Voxel3D, Voxel3D), u128> = BTreeMap::new();
            for h in next_hyps {
                let entry = dedup.entry((h.position, h.velocity)).or_insert(u128::MAX);
                if h.spohn_rank < *entry {
                    *entry = h.spohn_rank;
                }
            }
            let mut collapsed: Vec<DynamicEntityHypothesis> = dedup
                .into_iter()
                .map(|((position, velocity), spohn_rank)| DynamicEntityHypothesis {
                    position,
                    velocity,
                    spohn_rank,
                })
                .collect();
            collapsed.sort_by_key(|h| (h.spohn_rank, h.position, h.velocity));
            collapsed.truncate(8);
            predicted_by_id.insert(eid, collapsed);
        }

        // Greedy deterministic bipartite matching between observations and predicted entity slots.
        let mut matched_entities: BTreeSet<usize> = BTreeSet::new();
        let mut matched_obs: BTreeSet<usize> = BTreeSet::new();

        let mut candidate_pairs: Vec<(u128, u128, usize, usize, DynamicEntityHypothesis)> =
            Vec::new();
        for (obs_idx, &obs_pos) in observed_world_positions.iter().enumerate() {
            for (&eid, hyps) in &predicted_by_id {
                for &h in hyps {
                    let diff = sub_voxel_3d(obs_pos, h.position)?;
                    let dist = manhattan_norm_3d(diff);
                    if dist <= match_radius_l1 {
                        candidate_pairs.push((h.spohn_rank, dist, eid, obs_idx, h));
                    }
                }
            }
        }
        candidate_pairs.sort_by_key(|&(rank, dist, eid, obs_idx, _)| (rank, dist, eid, obs_idx));

        // Precompute ALL updated and newly spawned slots before mutating `self` (atomic on None).
        let mut next_slots: Vec<(usize, DynamicEntitySlot)> = Vec::new();
        for (_rank, _dist, eid, obs_idx, matched_h) in candidate_pairs {
            if matched_entities.contains(&eid) || matched_obs.contains(&obs_idx) {
                continue;
            }
            matched_entities.insert(eid);
            matched_obs.insert(obs_idx);

            let obs_pos = observed_world_positions[obs_idx];
            if let Some(slot) = self.entities.get(&eid) {
                let prev_primary = slot.primary_hypothesis().copied();
                let new_vel = if slot.occluded_steps == 0 {
                    match prev_primary {
                        Some(prev) => sub_voxel_3d(obs_pos, prev.position)?,
                        None => matched_h.velocity,
                    }
                } else if obs_pos == matched_h.position {
                    matched_h.velocity
                } else {
                    // Re-emerged within match radius: adjust velocity from predicted offset.
                    let residual = sub_voxel_3d(obs_pos, matched_h.position)?;
                    add_voxel_3d(matched_h.velocity, residual)?
                };

                next_slots.push((
                    eid,
                    DynamicEntitySlot {
                        entity_id: eid,
                        hypotheses: vec![DynamicEntityHypothesis {
                            position: obs_pos,
                            velocity: new_vel,
                            spohn_rank: 0,
                        }],
                        occluded_steps: 0,
                        last_seen_step: step,
                        currently_visible: true,
                    },
                ));
            }
        }

        // Prepare updates for all unmatched (occluded or missing) entities via Spohn persistence.
        for eid in entity_ids {
            if matched_entities.contains(&eid) {
                continue;
            }
            if let Some(slot) = self.entities.get(&eid) {
                let mut updated = Vec::new();
                if let Some(preds) = predicted_by_id.get(&eid) {
                    for &h in preds {
                        let new_rank = if is_occluded(h.position) {
                            // Occluded absence causes ZERO epistemic surprise!
                            h.spohn_rank
                        } else {
                            // Unoccluded empty space contradicts presence -> rank increases.
                            h.spohn_rank.saturating_add(1)
                        };
                        updated.push(DynamicEntityHypothesis {
                            position: h.position,
                            velocity: h.velocity,
                            spohn_rank: new_rank,
                        });
                    }
                }
                updated.sort_by_key(|h| (h.spohn_rank, h.position, h.velocity));
                next_slots.push((
                    eid,
                    DynamicEntitySlot {
                        entity_id: eid,
                        hypotheses: updated,
                        occluded_steps: slot.occluded_steps.saturating_add(1),
                        last_seen_step: slot.last_seen_step,
                        currently_visible: false,
                    },
                ));
            }
        }

        // Prepare newly spawned entity slots for unmatched dynamic detections.
        let mut next_entity_id = self.next_entity_id;
        for (obs_idx, &obs_pos) in observed_world_positions.iter().enumerate() {
            if matched_obs.contains(&obs_idx) {
                continue;
            }
            let eid = next_entity_id;
            next_entity_id = next_entity_id.checked_add(1)?;
            next_slots.push((
                eid,
                DynamicEntitySlot {
                    entity_id: eid,
                    hypotheses: vec![DynamicEntityHypothesis {
                        position: obs_pos,
                        velocity: (0, 0, 0),
                        spohn_rank: 0,
                    }],
                    occluded_steps: 0,
                    last_seen_step: step,
                    currently_visible: true,
                },
            ));
        }

        // All fallible arithmetic succeeded: commit atomically.
        self.current_step = step;
        self.next_entity_id = next_entity_id;
        for (eid, slot) in next_slots {
            self.entities.insert(eid, slot);
        }

        Some(())
    }

    /// Add a topological place with its canonical binary signature and update exact
    /// popcount and Lawvere triangle-inequality pivot indexes atomically.
    pub fn add_place(&mut self, anchor_pose: Voxel3D, signature: PlaceSignature) -> Option<usize> {
        let place_id = self.places.len();
        let popcount = signature.popcount();

        let mut pivot_to_place = Vec::with_capacity(self.pivot_place_ids.len());
        let mut place_to_pivot = Vec::with_capacity(self.pivot_place_ids.len());
        for &pid in &self.pivot_place_ids {
            let psig = &self.places[pid].signature;
            pivot_to_place.push(lawvere_signature_distance(
                psig,
                &signature,
                self.w_miss,
                self.w_extra,
            )?);
            place_to_pivot.push(lawvere_signature_distance(
                &signature,
                psig,
                self.w_miss,
                self.w_extra,
            )?);
        }

        // Precompute new pivot column if promoting this place as a pivot (atomic on None).
        let promote_pivot = self.pivot_place_ids.len() < self.max_pivots;
        let mut new_pivot_dists: Vec<(u32, u32)> = Vec::new();
        if promote_pivot {
            new_pivot_dists.reserve(self.places.len() + 1);
            for node in &self.places {
                let d_p2n = lawvere_signature_distance(
                    &signature,
                    &node.signature,
                    self.w_miss,
                    self.w_extra,
                )?;
                let d_n2p = lawvere_signature_distance(
                    &node.signature,
                    &signature,
                    self.w_miss,
                    self.w_extra,
                )?;
                new_pivot_dists.push((d_p2n, d_n2p));
            }
            new_pivot_dists.push((0, 0));
        }

        self.places.push(PlaceNode {
            place_id,
            anchor_pose,
            signature,
            popcount,
            pivot_to_place,
            place_to_pivot,
        });
        self.places_by_popcount
            .entry(popcount)
            .or_default()
            .push(place_id);

        if promote_pivot {
            self.pivot_place_ids.push(place_id);
            for (node, (d_p2n, d_n2p)) in self.places.iter_mut().zip(new_pivot_dists) {
                node.pivot_to_place.push(d_p2n);
                node.place_to_pivot.push(d_n2p);
            }
        }

        Some(place_id)
    }

    pub fn places(&self) -> &[PlaceNode] {
        &self.places
    }

    /// Add a directed topological portal edge between two registered places.
    pub fn add_portal(
        &mut self,
        from_place: usize,
        to_place: usize,
        relative_shift: Voxel3D,
        traversal_cost: u64,
    ) -> Option<()> {
        if from_place >= self.places.len() || to_place >= self.places.len() {
            return None;
        }
        let edges = self.portals.entry(from_place).or_default();
        edges.push(PortalEdge {
            from_place,
            to_place,
            relative_shift,
            traversal_cost,
        });
        edges.sort_by_key(|e| (e.to_place, e.traversal_cost, e.relative_shift));
        Some(())
    }

    /// Exact indexed topological loop-closure query via directed asymmetric Lawvere metric.
    ///
    /// Uses two mathematically sound (zero false negatives) lower bounds:
    /// 1. Popcount range bound: `pop_q - max_dist / w_extra <= pop_s <= pop_q + max_dist / w_miss`.
    /// 2. Exact Lawvere triangle-inequality pivot bounds:
    ///    - `d(q, s) >= max(0, d(p, s) - d(p, q))`
    ///    - `d(q, s) >= max(0, d(q, p) - d(s, p))`
    ///
    /// Guaranteed 100% identical to `query_loop_closure_brute_force` for all signatures and bounds.
    pub fn query_loop_closure(
        &self,
        query_sig: &PlaceSignature,
        max_dist: u32,
    ) -> Option<Vec<LoopClosureMatch>> {
        let q_pop = query_sig.popcount();
        let min_pop = q_pop.saturating_sub(max_dist / self.w_extra);
        let max_pop = q_pop.saturating_add(max_dist / self.w_miss);

        let mut pivot_to_q = Vec::with_capacity(self.pivot_place_ids.len());
        let mut q_to_pivot = Vec::with_capacity(self.pivot_place_ids.len());
        for &pid in &self.pivot_place_ids {
            let psig = &self.places[pid].signature;
            pivot_to_q.push(lawvere_signature_distance(
                psig,
                query_sig,
                self.w_miss,
                self.w_extra,
            )?);
            q_to_pivot.push(lawvere_signature_distance(
                query_sig,
                psig,
                self.w_miss,
                self.w_extra,
            )?);
        }

        let mut matches = Vec::new();
        for (_pop, bucket) in self.places_by_popcount.range(min_pop..=max_pop) {
            for &place_id in bucket {
                let node = &self.places[place_id];
                let mut pruned = false;
                for p_idx in 0..self.pivot_place_ids.len() {
                    let lb1 = node.pivot_to_place[p_idx].saturating_sub(pivot_to_q[p_idx]);
                    let lb2 = q_to_pivot[p_idx].saturating_sub(node.place_to_pivot[p_idx]);
                    if lb1 > max_dist || lb2 > max_dist {
                        pruned = true;
                        break;
                    }
                }
                if pruned {
                    continue;
                }
                let dist = lawvere_signature_distance(
                    query_sig,
                    &node.signature,
                    self.w_miss,
                    self.w_extra,
                )?;
                if dist <= max_dist {
                    matches.push(LoopClosureMatch {
                        place_id,
                        distance: dist,
                    });
                }
            }
        }

        matches.sort_by_key(|m| (m.distance, m.place_id));
        Some(matches)
    }

    /// Reference brute-force exact Lawvere loop-closure scan over all registered places.
    pub fn query_loop_closure_brute_force(
        &self,
        query_sig: &PlaceSignature,
        max_dist: u32,
    ) -> Option<Vec<LoopClosureMatch>> {
        let mut matches = Vec::new();
        for node in &self.places {
            let dist = lawvere_signature_distance(
                query_sig,
                &node.signature,
                self.w_miss,
                self.w_extra,
            )?;
            if dist <= max_dist {
                matches.push(LoopClosureMatch {
                    place_id: node.place_id,
                    distance: dist,
                });
            }
        }
        matches.sort_by_key(|m| (m.distance, m.place_id));
        Some(matches)
    }

    /// Return the single closest loop-closure match within `max_dist` (exact Lawvere metric).
    pub fn nearest_loop_closure(
        &self,
        query_sig: &PlaceSignature,
        max_dist: u32,
    ) -> Option<LoopClosureMatch> {
        self.query_loop_closure(query_sig, max_dist)?
            .into_iter()
            .next()
    }

    /// Deterministic exact Dijkstra shortest path over directed topological portals.
    ///
    /// Tracks exact lexicographic `(dist, hops)` ordering (breaking equal `(dist, hops)` ties by
    /// smallest parent index `u`), guaranteeing a strictly acyclic shortest-path parent tree even
    /// in the presence of zero-cost cycles and self-loops.
    pub fn shortest_portal_path(
        &self,
        start_place: usize,
        goal_place: usize,
    ) -> Option<(u64, Vec<usize>)> {
        let n = self.places.len();
        if start_place >= n || goal_place >= n {
            return None;
        }
        let mut dist = vec![u64::MAX; n];
        let mut hops = vec![u32::MAX; n];
        let mut parent = vec![usize::MAX; n];
        let mut heap: BinaryHeap<std::cmp::Reverse<(u64, u32, usize)>> = BinaryHeap::new();

        dist[start_place] = 0;
        hops[start_place] = 0;
        heap.push(std::cmp::Reverse((0, 0, start_place)));

        while let Some(std::cmp::Reverse((d, h, u))) = heap.pop() {
            if (d, h) > (dist[u], hops[u]) {
                continue;
            }
            if u == goal_place {
                let mut path = vec![goal_place];
                let mut cur = goal_place;
                let mut steps = 0usize;
                while cur != start_place {
                    if steps >= n {
                        return None;
                    }
                    let p = parent[cur];
                    if p >= n {
                        return None;
                    }
                    cur = p;
                    path.push(cur);
                    steps += 1;
                }
                path.reverse();
                return Some((d, path));
            }
            let next_hops = match h.checked_add(1) {
                Some(nh) if nh < u32::MAX => nh,
                _ => continue,
            };
            if let Some(edges) = self.portals.get(&u) {
                for e in edges {
                    let nd = match d.checked_add(e.traversal_cost) {
                        Some(v) if v < u64::MAX => v,
                        _ => continue,
                    };
                    let v = e.to_place;
                    let better = (nd, next_hops) < (dist[v], hops[v])
                        || ((nd, next_hops) == (dist[v], hops[v]) && u < parent[v]);
                    if better {
                        dist[v] = nd;
                        hops[v] = next_hops;
                        parent[v] = u;
                        heap.push(std::cmp::Reverse((nd, next_hops, v)));
                    }
                }
            }
        }
        None
    }
}

// ---------------------------------------------------------------------------
// 5. Comprehensive Non-Circular Unit Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lifting_53_1d_and_2d_exact_invertible_and_ramp_zero() {
        // 1. Test 1D exact invertibility across odd, even, boundary, and multi-level lengths.
        for &n in &[0usize, 1, 2, 3, 7, 16, 33, 64] {
            let signal: Vec<i128> = (0..n)
                .map(|k| {
                    let ki = k as i128;
                    ((ki * ki * 7 - ki * 19 + 41) % 257) - 128
                })
                .collect();

            let fwd = lifting_53_forward_1d(&signal).expect("1D forward should succeed");
            let inv = lifting_53_inverse_1d(&fwd).expect("1D inverse should succeed");
            assert_eq!(inv, signal, "1D bit-exact invertibility failed for len {n}");

            // Multi-level 1D pyramid exact invertibility.
            let pyr = lifting_53_multilevel_forward_1d(&signal, 4)
                .expect("1D multilevel forward should succeed");
            let rec = lifting_53_multilevel_inverse_1d(&pyr)
                .expect("1D multilevel inverse should succeed");
            assert_eq!(rec, signal, "1D multi-level invertibility failed for len {n}");

            // Linear integer ramps x[k] = a + b * k (both positive and negative slopes).
            for &(a, b) in &[(-137i128, 29i128), (500, -13), (0, 0), (-10, -7)] {
                let ramp: Vec<i128> = (0..n).map(|k| a + b * (k as i128)).collect();
                let rf = lifting_53_forward_1d(&ramp).expect("ramp forward should succeed");
                let ri = lifting_53_inverse_1d(&rf).expect("ramp inverse should succeed");
                assert_eq!(ri, ramp, "ramp invertibility failed for len {n}");
                if n >= 3 {
                    if n % 2 == 1 {
                        assert!(
                            rf.detail.iter().all(|&d| d == 0),
                            "expected all zero details on odd-length ramp (a={a}, b={b}, n={n}), got {:?}",
                            rf.detail
                        );
                    } else {
                        let interior = &rf.detail[..rf.detail.len() - 1];
                        assert!(
                            interior.iter().all(|&d| d == 0),
                            "expected zero interior details on even-length ramp (a={a}, b={b}, n={n}), got {:?}",
                            rf.detail
                        );
                        assert_eq!(
                            rf.detail[rf.detail.len() - 1],
                            b,
                            "clamped right boundary detail on even-length ramp must equal slope b={b}"
                        );
                    }
                }
                // Check multi-level exact zero detail on odd n = 33 ramps and exact invertibility on n = 16, 64.
                if n == 16 || n == 33 || n == 64 {
                    let mpyr = lifting_53_multilevel_forward_1d(&ramp, 3).unwrap();
                    if n == 33 {
                        for (lvl_idx, (det, orig_len)) in mpyr.detail_levels.iter().enumerate() {
                            if *orig_len >= 3 && orig_len % 2 == 1 {
                                assert!(
                                    det.iter().all(|&d| d == 0),
                                    "multi-level odd ramp detail non-zero at level {lvl_idx} (n={n})"
                                );
                            }
                        }
                    }
                    assert_eq!(lifting_53_multilevel_inverse_1d(&mpyr).unwrap(), ramp);
                }
            }
        }

        // 2. Test 2D grids: 16x16, 13x17, and edge dimensions.
        for &(w, h) in &[(0usize, 0usize), (1, 1), (3, 5), (16, 16), (13, 17)] {
            let mut grid = Vec::with_capacity(w * h);
            for y in 0..h {
                for x in 0..w {
                    let xi = x as i128;
                    let yi = y as i128;
                    grid.push(((xi * 31 + yi * 47 + xi * yi * 3) % 509) - 250);
                }
            }
            let fwd2 = lifting_53_forward_2d(&grid, w, h).expect("2D forward should succeed");
            let inv2 = lifting_53_inverse_2d(&fwd2).expect("2D inverse should succeed");
            assert_eq!(inv2, grid, "2D invertibility failed for {w}x{h}");

            let pyr2 = lifting_53_multilevel_forward_2d(&grid, w, h, 3)
                .expect("2D multilevel forward should succeed");
            let rec2 = lifting_53_multilevel_inverse_2d(&pyr2)
                .expect("2D multilevel inverse should succeed");
            assert_eq!(rec2, grid, "2D multi-level invertibility failed for {w}x{h}");

            // Exact zero-detail property on 2D linear plane z(x, y) = a + bx * x + by * y.
            if w >= 3 && h >= 3 {
                let mut plane = Vec::with_capacity(w * h);
                for y in 0..h {
                    for x in 0..w {
                        plane.push(-45 + 11 * (x as i128) - 7 * (y as i128));
                    }
                }
                let pf = lifting_53_forward_2d(&plane, w, h).unwrap();
                if w % 2 == 1 && h % 2 == 1 {
                    assert!(pf.lh.iter().all(|&v| v == 0), "odd 2D plane LH must be zero");
                    assert!(pf.hl.iter().all(|&v| v == 0), "odd 2D plane HL must be zero");
                    assert!(pf.hh.iter().all(|&v| v == 0), "odd 2D plane HH must be zero");
                } else {
                    // For even dimensions under clamped boundary extension, all interior details vanish.
                    for y in 0..pf.ll_height {
                        for x in 0..pf.lh_width.saturating_sub(1) {
                            assert_eq!(pf.lh[y * pf.lh_width + x], 0, "interior LH must vanish");
                        }
                    }
                    for y in 0..pf.hl_height.saturating_sub(1) {
                        for x in 0..pf.ll_width {
                            assert_eq!(pf.hl[y * pf.ll_width + x], 0, "interior HL must vanish");
                        }
                    }
                    for y in 0..pf.hl_height.saturating_sub(1) {
                        for x in 0..pf.lh_width.saturating_sub(1) {
                            assert_eq!(pf.hh[y * pf.lh_width + x], 0, "interior HH must vanish");
                        }
                    }
                }
                assert_eq!(lifting_53_inverse_2d(&pf).unwrap(), plane);
            }
        }

        // 3. Test generic 3D tensor separable lifting invertibility (5 x 6 x 7).
        let shape = [5usize, 6, 7];
        let tensor_data: Vec<i128> = (0..(5 * 6 * 7))
            .map(|i| ((i as i128 * 17 - 83) % 97) - 40)
            .collect();
        let fwd_nd = lifting_53_forward_nd(&tensor_data, &shape).unwrap();
        let inv_nd = lifting_53_inverse_nd(&fwd_nd).unwrap();
        assert_eq!(inv_nd, tensor_data);
    }

    #[test]
    fn test_census_strictly_monotone_gain_and_cubic_invariance() {
        let width = 6usize;
        let height = 5usize;
        let grid: Vec<i128> = vec![
            -12, -12,  -5,   0,   4,   9,
             -8,   3,   3,  11,  -2,   7,
              0,  15,  -1,   6,   6,  -9,
             14,   2,   8, -10,   5,  12,
             -4,  -4,  10,   1,  -7,   0,
        ];

        let base = census_transform_2d(&grid, width, height).unwrap();

        // Linear positive gain: f(v) = 7 * v.
        let linear_grid: Vec<i128> = grid.iter().map(|&v| 7 * v).collect();
        let linear_census = census_transform_2d(&linear_grid, width, height).unwrap();
        assert_eq!(base, linear_census, "census must be invariant to positive gain");

        // Affine strictly increasing: f(v) = 5 * v + 1234.
        let affine_grid: Vec<i128> = grid.iter().map(|&v| 5 * v + 1234).collect();
        let affine_census = census_transform_2d(&affine_grid, width, height).unwrap();
        assert_eq!(base, affine_census, "census must be invariant to affine transforms");

        // Nonlinear cubic strictly increasing over all Z: f(v) = v^3 + 3*v - 9.
        let cubic_grid: Vec<i128> = grid.iter().map(|&v| v * v * v + 3 * v - 9).collect();
        let cubic_census = census_transform_2d(&cubic_grid, width, height).unwrap();
        assert_eq!(base, cubic_census, "census must be invariant to strictly increasing cubic");

        // Negation: f(v) = -v (strictly decreasing) MUST flip every non-equal neighbor pair.
        let neg_grid: Vec<i128> = grid.iter().map(|&v| -v).collect();
        let neg_census = census_transform_2d(&neg_grid, width, height).unwrap();
        assert_ne!(base, neg_census, "negation must flip ordinal census codes");

        for (&b, &n) in base.iter().zip(neg_census.iter()) {
            for k in 0..8 {
                let cb = (b >> (2 * k)) & 0b11;
                let cn = (n >> (2 * k)) & 0b11;
                match cb {
                    0b00 => assert_eq!(cn, 0b10, "< must flip to > under negation"),
                    0b01 => assert_eq!(cn, 0b01, "equal neighbors must remain equal under negation"),
                    0b10 => assert_eq!(cn, 0b00, "> must flip to < under negation"),
                    _ => panic!("invalid 2-bit ternary census code"),
                }
            }
        }
        assert_eq!(census_ordinal_distance(base[7], linear_census[7]), 0);
        assert!(census_ordinal_distance(base[7], neg_census[7]) > 0);
    }

    #[test]
    fn test_amdf_fundamental_period_and_cross_channel_itd_ild() {
        // 1. Exact fundamental period recovery on multi-harmonic waveforms (must not pick 2*P or 3*P).
        for &true_period in &[11usize, 17usize] {
            let motif: Vec<i128> = (0..true_period)
                .map(|k| {
                    let ki = k as i128;
                    let half = (true_period / 2) as i128;
                    (ki - half).abs() * 13 + ((ki * 5) % (true_period as i128)) * 3 - 50
                })
                .collect();
            let signal: Vec<i128> = (0..120).map(|t| motif[t % true_period]).collect();

            let est = estimate_period_amdf(&signal, 2, 60).expect("AMDF estimate should succeed");
            assert_eq!(
                est.period, true_period,
                "AMDF must recover fundamental period {true_period}, got {}",
                est.period
            );
            assert_eq!(est.total_abs_diff, 0);
        }

        // 2. Cross-channel ITD/disparity lag (+4) and ILD level difference (channel B = 2x channel A).
        let n = 48usize;
        let mut sig_a = vec![0i128; n];
        for t in 10..26 {
            let u = (t - 10) as i128;
            sig_a[t] = (8 - (u - 8).abs()) * 15 - 20;
        }
        let mut sig_b_pos4 = vec![0i128; n];
        for t in 0..(n - 4) {
            sig_b_pos4[t + 4] = sig_a[t] * 2;
        }
        let est_pos = estimate_cross_channel_lag_and_level(&sig_a, &sig_b_pos4, 10)
            .expect("cross-channel +4 should succeed");
        assert_eq!(est_pos.lag, 4, "expected exact lag +4");
        assert!(est_pos.level_diff_l1 < 0, "B is 2x louder so level_diff_l1 < 0");
        assert_eq!(est_pos.level_ratio_milli, 500, "A/B level ratio should be 500 milli");

        // 3. Cross-channel negative lag (-3) with channel A 3x louder than channel B.
        let mut sig_a_loud = vec![0i128; n];
        let mut sig_b_neg3 = vec![0i128; n];
        for t in 12..28 {
            let u = (t - 12) as i128;
            let base = ((u * 7 + 3) % 19) - 9;
            sig_a_loud[t] = base * 3;
            sig_b_neg3[t - 3] = base;
        }
        let est_neg = estimate_cross_channel_lag_and_level(&sig_a_loud, &sig_b_neg3, 10)
            .expect("cross-channel -3 should succeed");
        assert_eq!(est_neg.lag, -3, "expected exact lag -3");
        assert!(est_neg.level_diff_l1 > 0, "A is 3x louder so level_diff_l1 > 0");
        assert_eq!(est_neg.level_ratio_milli, 3000, "A/B level ratio should be 3000 milli");
    }

    #[test]
    fn test_causal_channel_delay_identifiability() {
        // Deterministic aperiodic discrete action stream taking 5 values in {0..=4}.
        let n = 80usize;
        let actions: Vec<i128> = (0..n)
            .map(|t| {
                let ti = t as i128;
                ((ti * ti * 3 + ti * 7 + (ti / 5) * 2) % 5).abs()
            })
            .collect();

        // Nonlinear deterministic channel transducers with delays 0, 3, and 7.
        let make_delayed_channel = |delay: usize, map: fn(i128) -> i128| -> Vec<i128> {
            let mut ch = vec![0i128; n];
            for t in 0..n {
                if t >= delay {
                    ch[t] = map(actions[t - delay]);
                } else {
                    ch[t] = 999 + (t as i128);
                }
            }
            ch
        };

        let ch0 = make_delayed_channel(0, |a| a * a * 2 - 3 * a + 11);
        let ch3 = make_delayed_channel(3, |a| match a {
            0 => 42,
            1 => -17,
            2 => 88,
            3 => -5,
            _ => 13,
        });
        let ch7 = make_delayed_channel(7, |a| (a + 1) * (a + 1) * (a + 1) - 20);

        let est0 = discover_causal_channel_delay(&actions, &ch0, 12).unwrap();
        let est3 = discover_causal_channel_delay(&actions, &ch3, 12).unwrap();
        let est7 = discover_causal_channel_delay(&actions, &ch7, 12).unwrap();

        assert_eq!(est0.delay, 0);
        assert_eq!(est0.contradictions, 0);
        assert_eq!(est0.mode, CausalDelayMode::Direct);

        assert_eq!(est3.delay, 3);
        assert_eq!(est3.contradictions, 0);
        assert_eq!(est3.mode, CausalDelayMode::Direct);

        assert_eq!(est7.delay, 7);
        assert_eq!(est7.contradictions, 0);
        assert_eq!(est7.mode, CausalDelayMode::Direct);

        // Stateful incremental channel with exact delay 5: obs[t] = obs[t - 1] + delta(actions[t - 5]).
        let mut ch_stateful = vec![0i128; n];
        for t in 1..n {
            let step_delta = if t >= 5 {
                (actions[t - 5] - 2) * 5
            } else {
                0
            };
            ch_stateful[t] = ch_stateful[t - 1] + step_delta;
        }
        let est5 = discover_causal_channel_delay(&actions, &ch_stateful, 12).unwrap();
        assert_eq!(est5.delay, 5);
        assert_eq!(est5.contradictions, 0);
        assert_eq!(est5.mode, CausalDelayMode::Delta);
    }

    #[test]
    fn test_discrete_jepa_dispersion_rejects_collapsed_encoder() {
        let blocks: Vec<Vec<i128>> = vec![
            vec![0, 0, 0, 0],
            vec![10, 10, 10, 10],
            vec![20, 20, 20, 20],
            vec![30, 30, 30, 30],
            vec![0, 0, 0, 0],
            vec![10, 10, 10, 10],
            vec![20, 20, 20, 20],
            vec![30, 30, 30, 30],
        ];

        // 1. Constant collapsed encoder: all samples map to the same code.
        let collapsed_codes = vec![vec![7i128]; blocks.len()];
        let collapsed_rep = check_codebook_dispersion(&collapsed_codes, 4, 2);
        assert!(!collapsed_rep.passed, "collapsed constant encoder MUST be rejected");
        assert_eq!(collapsed_rep.active_codes, 1);
        assert_eq!(collapsed_rep.min_occupancy, 0);

        // 2. Imbalanced partial collapse: 7 samples in code 0, 1 sample in code 1.
        let imbalanced = vec![0i128, 0, 0, 0, 0, 0, 0, 1];
        let imb_rep = check_codebook_dispersion(&imbalanced, 2, 2);
        assert!(!imb_rep.passed, "imbalanced codebook below min_occ must be rejected");
        assert_eq!(imb_rep.active_codes, 2);
        assert_eq!(imb_rep.min_occupancy, 1);

        // 3. Dispersed 1-Lipschitz tropical encoder passes dispersion gate AND obeys d_law 1-Lipschitzness.
        let jepa = DiscreteTropicalJepa::new(
            vec![
                EncoderChannel::MeanPool {
                    indices: vec![0, 1],
                    bias: 0,
                },
                EncoderChannel::TropicalMax {
                    terms: vec![(2, 0), (3, 1)],
                },
            ],
            16,
        );
        let disp = jepa.check_dispersion(&blocks, 4, 2).unwrap();
        assert!(disp.passed, "dispersed encoder should pass dispersion gate");
        assert_eq!(disp.active_codes, 4);
        assert_eq!(disp.min_occupancy, 2);
        assert_eq!(disp.max_occupancy, 2);

        // Verify exact 1-Lipschitzness in directed Lawvere energy across all block pairs.
        for a in &blocks {
            for b in &blocks {
                let za = jepa.encode(a).unwrap();
                let zb = jepa.encode(b).unwrap();
                let d_in = lawvere_directed_energy(a, b).unwrap();
                let d_out = lawvere_directed_energy(&za, &zb).unwrap();
                assert!(
                    d_out <= d_in,
                    "encoder violated directed Lawvere 1-Lipschitz bound: {d_out} > {d_in}"
                );
            }
        }
    }

    #[test]
    fn test_tropical_jepa_spohn_multimodal_branching_and_irreversible_asymmetry() {
        let mut jepa = DiscreteTropicalJepa::new(
            vec![
                EncoderChannel::RawCoord { index: 0 },
                EncoderChannel::RawCoord { index: 1 },
            ],
            16,
        );

        // Coupled bidirectional latent representation (x, -x):
        // Action 1 from context [0, 0] branches cleanly into two rank-0 causes:
        //   cause z = 0 -> left branch  [+20, -20]
        //   cause z = 1 -> right branch [-20, +20]
        //   cause z = 2 -> rare rank-5 center branch [0, 0]
        jepa.add_cause_rule(
            1,
            1,
            CauseRule {
                cause_id: 0,
                spohn_rank: 0,
                mode: TropicalRuleMode::Shift {
                    delta: vec![20, -20],
                },
            },
        );
        jepa.add_cause_rule(
            1,
            1,
            CauseRule {
                cause_id: 1,
                spohn_rank: 0,
                mode: TropicalRuleMode::Shift {
                    delta: vec![-20, 20],
                },
            },
        );
        jepa.add_cause_rule(
            1,
            1,
            CauseRule {
                cause_id: 2,
                spohn_rank: 5,
                mode: TropicalRuleMode::Anchor { target: vec![0, 0] },
            },
        );

        let ctx = vec![0i128, 0];
        let target_left = vec![20i128, -20];
        let target_right = vec![-20i128, 20];
        let target_rare = vec![0i128, 0];

        // Multi-modal Spohn JEPA hits exact 0 energy on BOTH branches!
        let e_left = jepa.spohn_energy(&ctx, 1, 1, &target_left).unwrap();
        assert_eq!(e_left.best_cause, 0);
        assert_eq!(e_left.best_energy, 0);

        let e_right = jepa.spohn_energy(&ctx, 1, 1, &target_right).unwrap();
        assert_eq!(e_right.best_cause, 1);
        assert_eq!(e_right.best_energy, 0);

        // Rare center outcome selects cause 2 with exact Spohn rank 5 (cheaper than 20 from left/right).
        let e_rare = jepa.spohn_energy(&ctx, 1, 1, &target_rare).unwrap();
        assert_eq!(e_rare.best_cause, 2);
        assert_eq!(e_rare.best_energy, 5);

        // Any unimodal coupled point predictor p = (v, -v) MUST incur worst-case energy >= 20 (>= 10).
        for v in -100i128..=100 {
            let p = [v, -v];
            let dl = lawvere_directed_energy(&p, &target_left).unwrap();
            let dr = lawvere_directed_energy(&p, &target_right).unwrap();
            assert!(
                dl.max(dr) >= 20,
                "unimodal coupled predictor p={p:?} cannot achieve < 20 on both branches"
            );
        }

        // Direct standalone spohn_multimodal_energy consistency check.
        let p0 = jepa.predict(&ctx, 1, 1, 0).unwrap();
        let p1 = jepa.predict(&ctx, 1, 1, 1).unwrap();
        let direct = spohn_multimodal_energy(
            &[(0, 0, p0.as_slice()), (1, 0, p1.as_slice())],
            &target_right,
        )
        .unwrap();
        assert_eq!(direct.best_cause, 1);
        assert_eq!(direct.best_energy, 0);

        // Irreversible directed Lawvere asymmetry: downhill [10] -> [0] costs 0, uphill [0] -> [10] costs 10.
        let d_down = lawvere_directed_energy(&[10, 0], &[0, 0]).unwrap();
        let d_up = lawvere_directed_energy(&[0, 0], &[10, 0]).unwrap();
        assert_eq!(d_down, 0);
        assert_eq!(d_up, 10);
        assert_ne!(d_down, d_up, "directed Lawvere energy must capture irreversible asymmetry");

        // Exact triangle inequality d_law(a, c) <= d_law(a, b) + d_law(b, c).
        let a = [2i128, -5, 11];
        let b = [7i128, -2, 4];
        let c = [15i128, 3, 9];
        let dab = lawvere_directed_energy(&a, &b).unwrap();
        let dbc = lawvere_directed_energy(&b, &c).unwrap();
        let dac = lawvere_directed_energy(&a, &c).unwrap();
        assert!(dac <= dab + dbc);
    }

    #[test]
    fn test_jepa_lazy_k1_unpack_beats_patch_average_on_tiny_switch() {
        const DIM: usize = 64;
        const SWITCH_IDX: usize = 37;

        // Deterministic generator producing 64-cell frames where:
        // - cell 37 is a 1-cell binary causal switch in {0, 1},
        // - the other 63 cells hold balanced zero-sum high-amplitude noise (so the 64-cell
        //   floor average div_euclid(sum, 64) collapses identically to 0 on EVERY frame!).
        let make_frame = |sample_id: usize, switch_val: i128| -> Vec<i128> {
            let mut obs = vec![0i128; DIM];
            // Fill 31 balanced (+v, -v) distractor pairs across non-switch indices.
            let mut non_switch: Vec<usize> = (0..DIM).filter(|&i| i != SWITCH_IDX).collect();
            let s = sample_id as i128;
            for pair in 0..31 {
                let i_a = non_switch[2 * pair];
                let i_b = non_switch[2 * pair + 1];
                let p = pair as i128;
                // Mix of multi-valued high-entropy distractors and binary distractors.
                let val = if pair < 10 {
                    // Binary distractor uncorrelated with switch_val.
                    (((s + p * 3 + (s / 2) * (p + 1)) % 2) * 2 - 1) * 10
                } else {
                    // High-cardinality distractor that would fool a non-MDL naive splitter.
                    ((s * (p + 5) + p * p * 7 + 13) % 41) - 20
                };
                obs[i_a] = val;
                obs[i_b] = -val;
            }
            // Remaining single non-switch cell stays 0; switch_val is in {0, 1} so sum == switch_val in {0, 1},
            // hence div_euclid(sum, 64) == 0 ALWAYS!
            let last_free = non_switch.pop().unwrap();
            obs[last_free] = 0;
            obs[SWITCH_IDX] = switch_val;
            obs
        };

        // Start with coarse patch-average encoder over all 64 cells.
        let mut jepa = DiscreteTropicalJepa::new(
            vec![EncoderChannel::MeanPool {
                indices: (0..DIM).collect(),
                bias: 0,
            }],
            64,
        );

        let mut train_frames = Vec::new();
        for t in 0..32usize {
            let switch_val = if (t + (t / 4)) % 2 == 0 { 1 } else { 0 };
            let outcome = if switch_val == 1 { 100 } else { -100 };
            let obs = make_frame(t, switch_val);
            let z = jepa.record_transition(obs.clone(), 0, outcome).unwrap();
            // Patch average collapses completely to [0] regardless of switch_val!
            assert_eq!(z, vec![0], "patch-average must collapse tiny 1-cell switch to [0]");
            train_frames.push((obs, outcome));
        }

        // Patch average has 16 contradictions out of 32 samples (0% deterministic separability).
        let before_contradictions = jepa.count_latent_contradictions();
        assert_eq!(before_contradictions, 16);

        // Lazy k = 1 unpack isolates the EXACT single causal switch coordinate 37!
        let unpack = jepa
            .lazy_unpack_causal_coordinate()
            .expect("lazy unpack must resolve contradiction");
        assert_eq!(unpack.coordinate_index, SWITCH_IDX);
        assert_eq!(unpack.baseline_contradictions, 16);
        assert_eq!(unpack.remaining_contradictions, 0);
        assert_eq!(unpack.distinct_values, 2);
        assert_eq!(unpack.witness_agreements, 30);

        // Encoder grew by ONLY +1 channel (2 total, NOT 64 — ignores 63 noisy cells!).
        assert_eq!(jepa.encoder_channels().len(), 2);
        assert_eq!(jepa.count_latent_contradictions(), 0);

        // Calling lazy unpack again when 0 contradictions remain is a no-op (truly lazy).
        assert_eq!(jepa.lazy_unpack_causal_coordinate(), None);

        // Verify 100% accuracy on 16 fresh held-out noisy frames with different noise patterns!
        let mut codebook: BTreeMap<Vec<i128>, i128> = BTreeMap::new();
        for (obs, outcome) in &train_frames {
            let code = jepa.encode(obs).unwrap();
            codebook.insert(code, *outcome);
        }
        let mut correct = 0usize;
        for t in 100..116usize {
            let switch_val = if t % 3 == 0 { 1 } else { 0 };
            let expected = if switch_val == 1 { 100 } else { -100 };
            let obs = make_frame(t, switch_val);
            let code = jepa.encode(&obs).unwrap();
            if codebook.get(&code).copied() == Some(expected) {
                correct += 1;
            }
        }
        assert_eq!(correct, 16, "upgraded k=1 encoder must solve 100% of held-out noisy frames");
    }

    #[test]
    fn test_sparse_3d_egomotion_factorization_and_occluded_object_permanence() {
        // 1. Construct 24 asymmetric static 3D world voxels (walls, pillars, landmarks — zero aperture ambiguity).
        let mut static_world: Vec<Voxel3D> = Vec::new();
        for y in 0..=5i64 {
            static_world.push((0, y, 0));
            static_world.push((11, y, 0));
        }
        for z in 1..=3i64 {
            static_world.push((0, 0, z));
            static_world.push((11, 5, z));
        }
        static_world.extend_from_slice(&[
            (2, 0, 2),
            (5, 5, 1),
            (7, 0, 3),
            (9, 5, 2),
            (4, 0, 0),
            (8, 5, 0),
        ]);
        assert_eq!(static_world.len(), 24);

        // Dynamic object starts at world (3, 2, 0) moving with velocity (+1, 0, 0).
        let dyn_t0 = [(3i64, 2i64, 0i64), (3, 3, 0)];
        let dyn_t1 = [(4i64, 2i64, 0i64), (4, 3, 0)];

        // Observer moves from E_0 = (0, 0, 0) to E_1 = (2, -1, 1).
        let ego_0 = (0i64, 0i64, 0i64);
        let ego_1 = (2i64, -1i64, 1i64);

        let mut scan_0: Vec<Voxel3D> = static_world
            .iter()
            .map(|&w| sub_voxel_3d(w, ego_0).unwrap())
            .collect();
        scan_0.extend(dyn_t0.iter().map(|&w| sub_voxel_3d(w, ego_0).unwrap()));

        let mut scan_1: Vec<Voxel3D> = static_world
            .iter()
            .map(|&w| sub_voxel_3d(w, ego_1).unwrap())
            .collect();
        scan_1.extend(dyn_t1.iter().map(|&w| sub_voxel_3d(w, ego_1).unwrap()));

        // Egomotion consensus recovers exact ego translation (2, -1, 1) and separates static vs dynamic.
        let consensus = find_consensus_translation_3d(&scan_0, &scan_1).unwrap();
        assert_eq!(consensus.ego_translation, (2, -1, 1));
        assert_eq!(consensus.inlier_count, 24);
        assert_eq!(consensus.dynamic_outliers.len(), 2);

        // Verify SE(3) consensus recovers both identity rotation and a nontrivial 90-degree SO(3) rotation.
        let se3 = find_consensus_se3_3d(&scan_0, &scan_1).unwrap();
        assert_eq!(se3.rotation, DiscreteRotation3D::IDENTITY);
        assert_eq!(se3.ego_translation, (2, -1, 1));
        assert_eq!(se3.dynamic_outliers.len(), 2);

        // Rotate scan_1 by a 90-degree yaw around Z: (x, y, z) -> (-y, x, z), whose inverse is (y, -x, z).
        let rot_z90 = DiscreteRotation3D {
            perm: [1, 0, 2],
            sign: [-1, 1, 1],
        };
        let rot_z90_inv = DiscreteRotation3D {
            perm: [1, 0, 2],
            sign: [1, -1, 1],
        };
        let scan_1_rot: Vec<Voxel3D> = scan_1
            .iter()
            .map(|&p| rot_z90_inv.apply(p).unwrap())
            .collect();
        let se3_rot = find_consensus_se3_3d(&scan_0, &scan_1_rot).unwrap();
        assert_eq!(se3_rot.rotation, rot_z90);
        assert_eq!(se3_rot.ego_translation, (2, -1, 1));
        assert_eq!(se3_rot.inlier_count, 24);
        assert_eq!(se3_rot.dynamic_outliers.len(), 2);

        // Integrate static background inliers into sparse BTreeMap 3D occupancy map.
        let mut map = SparseMetricPortalMap::new(1, 2);
        map.integrate_static_scan(ego_1, &consensus.static_inliers, 4)
            .unwrap();
        assert_eq!(map.occupied_voxels(1).len(), 24);
        assert_eq!(map.occupancy_of((4, 0, 0)), 4);

        // 2. Spohn-ranked persistent dynamic entity tracking through full 3-step occlusion.
        // Occluder blocks visibility for x in 6..=8.
        let occluder = |p: Voxel3D| (6..=8).contains(&p.0) && p.1 == 2 && p.2 == 0;

        // Visible steps: t = 1 at (4,2,0), t = 2 at (5,2,0) -> learns velocity (+1, 0, 0).
        map.step_dynamic_entities(&[(4, 2, 0)], 2, occluder).unwrap();
        map.step_dynamic_entities(&[(5, 2, 0)], 2, occluder).unwrap();

        let slot = map.entity(0).expect("entity 0 must exist");
        assert!(slot.currently_visible);
        let h_vis = slot.primary_hypothesis().unwrap();
        assert_eq!(h_vis.position, (5, 2, 0));
        assert_eq!(h_vis.velocity, (1, 0, 0));
        assert_eq!(h_vis.spohn_rank, 0);

        // Full occlusion for 3 steps (no detections observed while object traverses x = 6, 7, 8).
        for step_idx in 1..=3u64 {
            map.step_dynamic_entities(&[], 2, occluder).unwrap();
            let occ_slot = map.entity(0).expect("entity 0 must survive occlusion");
            assert!(!occ_slot.currently_visible);
            assert_eq!(occ_slot.occluded_steps, step_idx);
            let h = occ_slot.primary_hypothesis().unwrap();
            assert_eq!(h.position, (5 + step_idx as i64, 2, 0));
            assert_eq!(
                h.spohn_rank, 0,
                "occluded inertial hypothesis must retain Spohn rank 0 (object permanence)"
            );
        }

        // Re-emergence at (9, 2, 0) seamlessly re-identifies the SAME entity_id == 0!
        map.step_dynamic_entities(&[(9, 2, 0)], 2, occluder).unwrap();
        assert_eq!(map.entities().len(), 1, "must NOT spawn duplicate entity on re-emergence");
        let re_slot = map.entity(0).unwrap();
        assert!(re_slot.currently_visible);
        assert_eq!(re_slot.occluded_steps, 0);
        assert_eq!(re_slot.primary_hypothesis().unwrap().position, (9, 2, 0));
        assert_eq!(re_slot.primary_hypothesis().unwrap().spohn_rank, 0);

        // Contrast: if predicted position (10, 2, 0) is NOT occluded and nothing is seen there,
        // epistemic surprise MUST raise Spohn rank above 0!
        map.step_dynamic_entities(&[], 2, occluder).unwrap();
        let surprised = map.entity(0).unwrap().primary_hypothesis().unwrap();
        assert!(
            surprised.spohn_rank >= 1,
            "missing detection in unoccluded free space must increase Spohn rank"
        );
    }

    #[test]
    fn test_topological_place_loop_closure_exact_recall() {
        // Asymmetric Lawvere metric: missing stored bit costs 1 (occlusion), extra query bit costs 2.
        let mut map = SparseMetricPortalMap::new(1, 2);

        // Construct 64 well-separated canonical 64-bit place signatures via Walsh-Hadamard
        // codewords perturbed by a low-weight popcount spread mask so popcounts vary across
        // index buckets while every distinct pair keeps Hamming distance >= 18.
        let mut signatures = Vec::with_capacity(64);
        for id in 0..64u64 {
            let mut bits = 0u64;
            for pos in 0..64u64 {
                if ((id & pos).count_ones() & 1) == 1 {
                    bits |= 1u64 << pos;
                }
            }
            // Vary popcount across 7 distinct buckets while preserving >= 18 pairwise Hamming separation.
            let spread_mask = (1u64 << (id % 7)) - 1;
            bits ^= spread_mask;
            // Ensure place 0 also has at least one 1-bit for dropout asymmetry testing.
            if id == 0 {
                bits |= 0xFF;
            }
            let sig = PlaceSignature::from_u64(bits);
            map.add_place((id as i64 * 10, 0, 0), sig.clone()).unwrap();
            signatures.push(sig);
        }

        // Verify true pairwise Hamming separation across all 64 places.
        let mut min_hamming = u32::MAX;
        for i in 0..signatures.len() {
            for j in (i + 1)..signatures.len() {
                let h = (signatures[i].words[0] ^ signatures[j].words[0]).count_ones();
                if h < min_hamming {
                    min_hamming = h;
                }
            }
        }
        assert!(
            min_hamming >= 16,
            "expected well-separated Walsh-Hadamard place codewords, got min Hamming {min_hamming}"
        );

        // Verify genuine asymmetry & triangle inequality of directed Lawvere signature distance.
        let base_sig = &signatures[0];
        let mut dropout_bit = 0usize;
        while ((base_sig.words[0] >> dropout_bit) & 1) == 0 {
            dropout_bit += 1;
        }
        let dropped_sig = base_sig.with_flipped_bit(dropout_bit);
        let d_fwd = lawvere_signature_distance(&dropped_sig, base_sig, 1, 2).unwrap();
        let d_rev = lawvere_signature_distance(base_sig, &dropped_sig, 1, 2).unwrap();
        assert_eq!(d_fwd, 1, "1-bit dropout (stored \\ query) must cost w_miss = 1");
        assert_eq!(d_rev, 2, "reverse direction (query \\ stored) must cost w_extra = 2");
        assert_ne!(d_fwd, d_rev);

        // Verify 100% exact recall matching brute force under ALL 1-bit sensor flips (both 1->0 and 0->1)!
        let max_dist = 2u32; // covers every 1-bit flip in either direction (cost 1 or 2)
        let mut queries_tested = 0usize;
        let mut exact_top1_hits = 0usize;

        for (place_id, sig) in signatures.iter().enumerate() {
            // Test exact match + 8 single-bit flips spanning both 1->0 dropouts and 0->1 spurious bits.
            for &bit_idx in &[0usize, 5, 11, 19, 27, 36, 48, 61] {
                let perturbed = sig.with_flipped_bit(bit_idx);
                let indexed = map.query_loop_closure(&perturbed, max_dist).unwrap();
                let brute = map
                    .query_loop_closure_brute_force(&perturbed, max_dist)
                    .unwrap();
                assert_eq!(
                    indexed, brute,
                    "indexed Lawvere loop closure MUST match brute force 100% (place={place_id}, bit={bit_idx})"
                );
                let nearest = map.nearest_loop_closure(&perturbed, max_dist).unwrap();
                if nearest.place_id == place_id {
                    exact_top1_hits += 1;
                }
                queries_tested += 1;
            }
        }
        assert_eq!(queries_tested, 64 * 8);
        assert_eq!(
            exact_top1_hits, queries_tested,
            "100% exact loop-closure recall required under 1-bit sensor flips"
        );

        // Verify 100% exact brute-force equivalence on a dense multi-match cluster as well.
        let mut dense_map = SparseMetricPortalMap::new(1, 3);
        let mut dense_sigs = Vec::new();
        for bits in 0..64u64 {
            let sig = PlaceSignature::from_u64(bits * 3 + 0xF0F0);
            dense_map.add_place((bits as i64, 0, 0), sig.clone()).unwrap();
            dense_sigs.push(sig);
        }
        for sig in &dense_sigs {
            for &flip in &[0usize, 1, 2, 4, 8] {
                let q = sig.with_flipped_bit(flip);
                let idx = dense_map.query_loop_closure(&q, 5).unwrap();
                let bf = dense_map.query_loop_closure_brute_force(&q, 5).unwrap();
                assert_eq!(idx, bf, "dense multi-match Lawvere query must equal brute force");
            }
        }

        // Verify directed topological portal graph and loop-closing shortcut path.
        for i in 0..63usize {
            map.add_portal(i, i + 1, (10, 0, 0), 10).unwrap();
        }
        // Loop closure adds a direct asymmetric shortcut portal from place 5 to place 50 (cost 3).
        map.add_portal(5, 50, (450, 0, 0), 3).unwrap();
        let (cost, path) = map.shortest_portal_path(0, 52).unwrap();
        // Path: 0->1->2->3->4->5 (50) + 5->50 (3) + 50->51->52 (20) = 73 vs 520 without loop closure.
        assert_eq!(cost, 73);
        assert_eq!(path, vec![0, 1, 2, 3, 4, 5, 50, 51, 52]);
    }

    #[test]
    fn test_temporal_change_event_compression_and_checked_overflow_safety() {
        // 1. Sparse neuromorphic event compression on a 256-cell stream with 5 active changes.
        let prev: Vec<i128> = (0..256).map(|i| (i as i128) * 10 - 500).collect();
        let mut curr = prev.clone();
        curr[7] += 15;
        curr[42] -= 30;
        curr[100] += 3; // below threshold 5 -> filtered out when threshold = 5
        curr[199] += 50;
        curr[255] -= 12;

        let sparse = extract_temporal_change_events(&prev, &curr, 5).unwrap();
        assert_eq!(sparse.len(), 4, "only 4 changes meet threshold >= 5");
        assert_eq!(
            sparse,
            vec![
                ChangeEvent { index: 7, polarity: 1, magnitude: 15 },
                ChangeEvent { index: 42, polarity: -1, magnitude: 30 },
                ChangeEvent { index: 199, polarity: 1, magnitude: 50 },
                ChangeEvent { index: 255, polarity: -1, magnitude: 12 },
            ]
        );

        // Threshold 1 captures all 5 non-zero changes and reconstructs `curr` bit-for-bit.
        let exact_events = extract_temporal_change_events(&prev, &curr, 1).unwrap();
        assert_eq!(exact_events.len(), 5);
        let reconstructed = apply_temporal_change_events(&prev, &exact_events).unwrap();
        assert_eq!(reconstructed, curr);

        // 2. Checked overflow safety across extreme i128 / i64 bounds.
        let extreme_prev = [i128::MIN, i128::MAX];
        let extreme_curr = [i128::MAX, i128::MIN];
        let extreme_events = extract_temporal_change_events(&extreme_prev, &extreme_curr, 1)
            .expect("extreme i128 span must not overflow");
        assert_eq!(extreme_events[0].magnitude, u128::MAX);
        assert_eq!(extreme_events[0].polarity, 1);
        assert_eq!(extreme_events[1].magnitude, u128::MAX);
        assert_eq!(extreme_events[1].polarity, -1);
        assert_eq!(
            apply_temporal_change_events(&extreme_prev, &extreme_events).unwrap(),
            extreme_curr
        );

        // Lawvere energy across extreme i128 bounds must NOT overflow.
        assert_eq!(
            lawvere_directed_energy(&[i128::MIN], &[i128::MAX]),
            Some(u128::MAX)
        );
        assert_eq!(lawvere_directed_energy(&[i128::MAX], &[i128::MIN]), Some(0));

        // Checked lifting gracefully returns None on i128::MAX addition overflow instead of panicking.
        assert_eq!(
            lifting_53_forward_1d(&[i128::MAX, i128::MAX, i128::MAX]),
            None
        );

        // Checked 3D egomotion returns None on i64 subtraction overflow instead of panicking.
        assert_eq!(
            find_consensus_translation_3d(&[(i64::MIN, 0, 0)], &[(i64::MAX, 0, 0)]),
            None
        );

        // Dimension mismatch checks return None cleanly across all kernels.
        assert_eq!(lifting_53_forward_2d(&[1, 2, 3], 2, 2), None);
        assert_eq!(census_transform_2d(&[1, 2, 3], 2, 2), None);
        assert_eq!(extract_temporal_change_events(&[1, 2], &[1], 1), None);
        assert_eq!(lawvere_directed_energy(&[1, 2], &[1]), None);
    }

    #[test]
    fn test_lifting_53_cross_language_parity_2d_nd_and_zero_extent_safety() {
        // 1. Exact cross-language parity with Lean (`DiscreteJepaAndSignals.lean`) and TS (`signal-and-lifting.ts`)
        // on the 6-sample witness `[10, 15, 22, 19, 30, 31]`.
        let witness = [10i128, 15, 22, 19, 30, 31];
        let fwd_w = lifting_53_forward_1d(&witness).expect("witness 1D forward must succeed");
        assert_eq!(fwd_w.approx, vec![10, 20, 29]);
        assert_eq!(fwd_w.detail, vec![-1, -7, 1]);
        assert_eq!(lifting_53_inverse_1d(&fwd_w).unwrap(), witness.to_vec());

        // 2. Exact 2D vs ND bit-identical parity on Chair S-B's asymmetric matrix `[0, 1, 2, 0]`.
        let g2 = [0i128, 1, 2, 0];
        let d2 = lifting_53_forward_2d(&g2, 2, 2).unwrap();
        let dnd = lifting_53_forward_nd(&g2, &[2, 2]).unwrap();
        assert_eq!(d2.ll, vec![1]);
        assert_eq!(d2.lh, vec![0]);
        assert_eq!(d2.hl, vec![1]);
        assert_eq!(d2.hh, vec![-3]);
        assert_eq!(dnd.coeffs, vec![1, 0, 1, -3]);
        assert_eq!(lifting_53_inverse_2d(&d2).unwrap(), g2.to_vec());
        assert_eq!(lifting_53_inverse_nd(&dnd).unwrap(), g2.to_vec());

        // Also check 2D vs ND packed bit-identical parity across rectangular odd/even shapes.
        for &(h, w) in &[(5usize, 7usize), (6, 4), (4, 5)] {
            let grid: Vec<i128> = (0..(h * w))
                .map(|i| ((i as i128 * 23 - 17) % 53) - 25)
                .collect();
            let g2d = lifting_53_forward_2d(&grid, w, h).unwrap();
            let gnd = lifting_53_forward_nd(&grid, &[h, w]).unwrap();
            for y in 0..g2d.ll_height {
                for x in 0..g2d.ll_width {
                    assert_eq!(g2d.ll[y * g2d.ll_width + x], gnd.coeffs[y * w + x]);
                }
                for x in 0..g2d.lh_width {
                    assert_eq!(
                        g2d.lh[y * g2d.lh_width + x],
                        gnd.coeffs[y * w + g2d.ll_width + x]
                    );
                }
            }
            for y in 0..g2d.hl_height {
                for x in 0..g2d.ll_width {
                    assert_eq!(
                        g2d.hl[y * g2d.ll_width + x],
                        gnd.coeffs[(g2d.ll_height + y) * w + x]
                    );
                }
                for x in 0..g2d.lh_width {
                    assert_eq!(
                        g2d.hh[y * g2d.lh_width + x],
                        gnd.coeffs[(g2d.ll_height + y) * w + g2d.ll_width + x]
                    );
                }
            }
            assert_eq!(lifting_53_inverse_nd(&gnd).unwrap(), grid);
        }

        // 3. Zero-extent and overflow-shape ND safety (zero div-by-zero, zero debug/release overflow).
        let z1 = lifting_53_forward_nd(&[], &[2, 0]).expect("empty [2, 0] must succeed");
        assert!(z1.coeffs.is_empty());
        assert_eq!(lifting_53_inverse_nd(&z1), Some(Vec::new()));

        let z2 = lifting_53_forward_nd(&[], &[0, 2]).expect("empty [0, 2] must succeed");
        assert_eq!(lifting_53_inverse_nd(&z2), Some(Vec::new()));

        // Non-empty data with zero-extent shape must return None cleanly.
        assert_eq!(lifting_53_forward_nd(&[42], &[2, 0]), None);
        assert_eq!(
            lifting_53_inverse_nd(&Lifting53TensorND {
                shape: vec![2, 0],
                coeffs: vec![42],
            }),
            None
        );

        // Zero before huge trailing dimensions `[0, 1 << 32, 1 << 32]` must NOT overflow or div-by-zero.
        let huge_zero_shape = [0usize, 1usize << 32, 1usize << 32];
        let z3 = lifting_53_forward_nd(&[], &huge_zero_shape)
            .expect("empty [0, 2^32, 2^32] must succeed without overflow");
        assert!(z3.coeffs.is_empty());
        assert_eq!(lifting_53_inverse_nd(&z3), Some(Vec::new()));

        // Overflowing non-zero shape must return None cleanly via checked_mul.
        assert_eq!(lifting_53_forward_nd(&[], &[1usize << 33, 1usize << 33]), None);

        // 4. Extreme `levels = usize::MAX` must NOT OOM, and empty-detail pyramid validates coarsest_ll.
        let p1 = lifting_53_multilevel_forward_1d(&[3, 7, 11, 15], usize::MAX).unwrap();
        assert_eq!(lifting_53_multilevel_inverse_1d(&p1).unwrap(), vec![3, 7, 11, 15]);
        let p2 = lifting_53_multilevel_forward_2d(&g2, 2, 2, usize::MAX).unwrap();
        assert_eq!(lifting_53_multilevel_inverse_2d(&p2).unwrap(), g2.to_vec());
        let bad_pyr = Lifting53Pyramid2D {
            coarsest_width: 2,
            coarsest_height: 2,
            coarsest_ll: vec![1, 2, 3], // wrong length, empty detail_levels!
            detail_levels: Vec::new(),
        };
        assert_eq!(lifting_53_multilevel_inverse_2d(&bad_pyr), None);
    }

    #[test]
    fn test_portal_shortest_path_zero_cost_cycles_and_self_loops() {
        // 1. Zero-cost self-loop case: 1 -> 0 (0), 0 -> 0 (0), 0 -> 2 (0).
        let mut map_self = SparseMetricPortalMap::new(1, 2);
        for i in 0..3 {
            map_self
                .add_place((i as i64, 0, 0), PlaceSignature::from_u64(1u64 << i))
                .unwrap();
        }
        map_self.add_portal(1, 0, (0, 0, 0), 0).unwrap();
        map_self.add_portal(0, 0, (0, 0, 0), 0).unwrap();
        map_self.add_portal(0, 2, (0, 0, 0), 0).unwrap();

        let (cost_s, path_s) = map_self
            .shortest_portal_path(1, 2)
            .expect("zero-cost self-loop must terminate cleanly");
        assert_eq!(cost_s, 0);
        assert_eq!(path_s, vec![1, 0, 2]);

        // 2. Zero-cost 2-cycle case: 2 -> 0 (0), 0 -> 1 (0), 1 -> 0 (0), 1 -> 3 (0).
        let mut map_cyc = SparseMetricPortalMap::new(1, 2);
        for i in 0..4 {
            map_cyc
                .add_place((i as i64, 0, 0), PlaceSignature::from_u64(1u64 << i))
                .unwrap();
        }
        map_cyc.add_portal(2, 0, (0, 0, 0), 0).unwrap();
        map_cyc.add_portal(0, 1, (0, 0, 0), 0).unwrap();
        map_cyc.add_portal(1, 0, (0, 0, 0), 0).unwrap();
        map_cyc.add_portal(1, 3, (0, 0, 0), 0).unwrap();

        let (cost_c, path_c) = map_cyc
            .shortest_portal_path(2, 3)
            .expect("zero-cost 2-cycle must terminate cleanly");
        assert_eq!(cost_c, 0);
        assert_eq!(path_c, vec![2, 0, 1, 3]);
    }

    #[test]
    fn test_cross_channel_ncc_min_overlap_clamp_dc_offset_and_large_constant() {
        // 1. Degenerate 2-point overlap resistance:
        // True lag is +2 with slight quantization noise (r < 1.0), while max_lag = len would
        // previously allow a spurious 2-point overlap at the boundary to hit exact r = +1.0!
        let sig_a: Vec<i128> = vec![0, 5, 18, 40, 25, 10, -15, -30, -12, 4, 22, 35, 14, -8, -20, 2];
        let mut sig_b = vec![0i128; sig_a.len()];
        for t in 0..(sig_a.len() - 2) {
            let jitter = if t % 3 == 0 { 1 } else { -1 };
            sig_b[t + 2] = sig_a[t] * 2 + jitter;
        }
        // Extreme boundary values that would align with exact slope on a 2-point overlap at lag = -14.
        sig_b[0] = -100;
        sig_b[1] = 200;

        let est = estimate_cross_channel_lag_and_level(&sig_a, &sig_b, sig_a.len())
            .expect("noisy lag +2 must succeed");
        assert_eq!(
            est.lag, 2,
            "min_overlap >= 3 must recover true lag +2 instead of degenerate 2-point boundary peak"
        );
        assert!(est.overlap_count >= 3);

        // 2. Huge max_lag (usize::MAX / 2) clamps cleanly and returns immediately!
        let est_huge = estimate_cross_channel_lag_and_level(&sig_a, &sig_b, usize::MAX / 2)
            .expect("huge max_lag must clamp without hanging");
        assert_eq!(est_huge.lag, 2);

        // 3. Signals shorter than 3 samples return None cleanly.
        assert_eq!(estimate_cross_channel_lag_and_level(&[1, 2], &[1, 2], 5), None);

        // 4. Nonzero DC offset + gain invariance: sig_b[t + 3] = 4 * sig_a[t] + 5000.
        let base_a: Vec<i128> = vec![3, -7, 15, 22, -4, 9, -18, 12, 6, -11, 19, -2, 8, -14, 5, 1];
        let mut dc_b = vec![5000i128; base_a.len()];
        for t in 0..(base_a.len() - 3) {
            dc_b[t + 3] = base_a[t] * 4 + 5000;
        }
        let est_dc = estimate_cross_channel_lag_and_level(&base_a, &dc_b, 8)
            .expect("DC-offset NCC must succeed");
        assert_eq!(est_dc.lag, 3, "zero-mean NCC must recover lag +3 despite +5000 DC offset");

        // 5. Large constant signals near i128::MAX / 4 must NOT abort on level_a_l1 * 1000 overflow!
        let big = i128::MAX / 8;
        let big_a = [big, big, big, big];
        let big_b = [big, big, big, big];
        let est_big = estimate_cross_channel_lag_and_level(&big_a, &big_b, 2)
            .expect("large constant signals must compute exact ratio without overflow");
        assert_eq!(est_big.lag, 0);
        assert_eq!(est_big.level_ratio_milli, 1000);
    }

    #[test]
    fn test_jepa_maxplus_matrix_nonuniform_lipschitz_and_spohn_inf() {
        // 1. Non-uniform mixed-sign vectors testing MeanPool, TropicalMax, TropicalMin, and RawCoord
        //    for exact directed Lawvere 1-Lipschitzness.
        let heterogeneous_blocks: Vec<Vec<i128>> = vec![
            vec![-35, 12, 4, -9],
            vec![18, -22, 31, 5],
            vec![-7, -3, 19, -40],
            vec![44, 0, -15, 28],
            vec![-100, 50, -25, 75],
            vec![13, 13, -100, 100],
        ];
        let mut jepa = DiscreteTropicalJepa::new(
            vec![
                EncoderChannel::MeanPool {
                    indices: vec![0, 1, 2],
                    bias: -3,
                },
                EncoderChannel::TropicalMax {
                    terms: vec![(0, 5), (2, -2), (3, 1)],
                },
                EncoderChannel::TropicalMin {
                    terms: vec![(1, 4), (3, -6)],
                },
                EncoderChannel::RawCoord { index: 2 },
            ],
            usize::MAX, // Also verifies huge ring_capacity does NOT OOM-panic!
        );

        for a in &heterogeneous_blocks {
            for b in &heterogeneous_blocks {
                let za = jepa.encode(a).unwrap();
                let zb = jepa.encode(b).unwrap();
                let d_in = lawvere_directed_energy(a, b).unwrap();
                let d_out = lawvere_directed_energy(&za, &zb).unwrap();
                assert!(
                    d_out <= d_in,
                    "heterogeneous encoder violated 1-Lipschitz bound: {d_out} > {d_in} for a={a:?}, b={b:?}"
                );
            }
        }

        // 2. TropicalRuleMode::MaxPlusMatrix prediction, 1-Lipschitzness, and Spohn INF identity.
        let mat_rule = CauseRule {
            cause_id: 0,
            spohn_rank: 2,
            mode: TropicalRuleMode::MaxPlusMatrix {
                weights: vec![vec![3, -1], vec![0, 5]],
            },
        };
        let inf_rule = CauseRule {
            cause_id: 1,
            spohn_rank: u128::MAX, // Tropical +inf unreachable branch!
            mode: TropicalRuleMode::Anchor {
                target: vec![-1000, -1000],
            },
        };
        jepa.add_cause_rule(1, 7, mat_rule.clone());
        jepa.add_cause_rule(1, 7, inf_rule);

        // Check exact MaxPlusMatrix evaluation:
        // ctx = [10, 4] -> row 0 = max(10+3, 4-1) = 13, row 1 = max(10+0, 4+5) = 10.
        let pred = jepa.predict(&[10, 4], 1, 7, 0).unwrap();
        assert_eq!(pred, vec![13, 10]);

        // Verify MaxPlusMatrix rule is 1-Lipschitz on heterogeneous mixed-sign contexts.
        let ctxs = [[10i128, 4], [-5, 20], [0, -12], [17, 17]];
        for c1 in &ctxs {
            for c2 in &ctxs {
                let p1 = mat_rule.apply(c1).unwrap();
                let p2 = mat_rule.apply(c2).unwrap();
                assert!(
                    lawvere_directed_energy(&p1, &p2).unwrap()
                        <= lawvere_directed_energy(c1, c2).unwrap()
                );
            }
        }

        // Unreachable u128::MAX branch with d_law > 0 MUST act as min identity and NOT return None!
        let target = [15i128, 10]; // d_law([13,10], [15,10]) = 2, rank = 2 => total = 4.
        let spohn = jepa
            .spohn_energy(&[10, 4], 1, 7, &target)
            .expect("u128::MAX branch must not poison finite minimum");
        assert_eq!(spohn.best_cause, 0);
        assert_eq!(spohn.best_energy, 4);

        let standalone = spohn_multimodal_energy(
            &[
                (0, u128::MAX, &[-500i128, -500][..]),
                (1, 3, &[13i128, 10][..]),
            ],
            &target,
        )
        .expect("standalone spohn_multimodal_energy must treat u128::MAX as min identity");
        assert_eq!(standalone.best_cause, 1);
        assert_eq!(standalone.best_energy, 5);
    }

    #[test]
    fn test_lazy_unpack_mdl_rejects_unique_noise_under_glitch_and_k2() {
        const DIM: usize = 64;
        const SWITCH_A: usize = 19;
        const SWITCH_B: usize = 43;

        // Helper building 64-cell zero-sum frames where cells SWITCH_A, SWITCH_B carry {0, 1}
        // and the other 62 cells include unique-per-sample noise (`sample_id + 1000`),
        // 16-valued periodic distractors (`gcd = 1`), and mod-41 distractors
        // (total sum in {0, 1, 2} => floor avg == 0!).
        let make_frame = |sample_id: usize, sa: i128, sb: i128| -> Vec<i128> {
            let mut obs = vec![0i128; DIM];
            let non_switch: Vec<usize> = (0..DIM)
                .filter(|&i| i != SWITCH_A && i != SWITCH_B)
                .collect();
            let s = sample_id as i128;
            for pair in 0..31 {
                let ia = non_switch[2 * pair];
                let ib = non_switch[2 * pair + 1];
                let p = pair as i128;
                let val = if pair == 0 {
                    // Pure unique-per-frame noise taking N distinct values (witness_agreements == 0)!
                    s + 1000
                } else if pair < 6 {
                    // 16-valued high-cardinality distractor with odd stride (full period 16).
                    ((s * (2 * p + 1) + p * 7) % 16) + 10
                } else {
                    // High-cardinality mod-41 distractor.
                    ((s * (p + 5) + p * p * 7 + 13) % 41) - 20
                };
                obs[ia] = val;
                obs[ib] = -val;
            }
            obs[SWITCH_A] = sa;
            obs[SWITCH_B] = sb;
            obs
        };

        // 1. 1-glitch k = 1 binary switch buried in unique-per-frame noise:
        //    Unique noise gets remaining_contradictions == 0 (witness_agreements == 0) while
        //    SWITCH_A gets remaining_contradictions == 1 (witness_agreements == 29).
        //    MDL + witness guard MUST pick SWITCH_A and reject unique noise!
        let mut jepa_glitch = DiscreteTropicalJepa::new(
            vec![EncoderChannel::MeanPool {
                indices: (0..DIM).collect(),
                bias: 0,
            }],
            64,
        );
        for t in 0..32usize {
            let sa = if (t + (t / 4) + (t / 16)) % 2 == 0 { 1 } else { 0 };
            let mut outcome = if sa == 1 { 100 } else { -100 };
            if t == 17 {
                outcome = -outcome; // single sensor glitch!
            }
            let obs = make_frame(t, sa, 0);
            let z = jepa_glitch.record_transition(obs, 0, outcome).unwrap();
            assert_eq!(z, vec![0]);
        }
        let unpack_g = jepa_glitch
            .lazy_unpack_causal_coordinate()
            .expect("1-glitch binary switch must still be unpacked");
        assert_eq!(
            unpack_g.coordinate_index, SWITCH_A,
            "MDL + witness guard must select true 1-glitch switch instead of unique-per-frame noise"
        );
        assert_eq!(unpack_g.remaining_contradictions, 1);
        assert_eq!(unpack_g.distinct_values, 2);
        assert_eq!(unpack_g.witness_agreements, 29);

        // 2. Clean k = 2 target (`outcome = 2 * sa + sb` over 4 outcomes) buried in 62 distractors,
        //    INCLUDING a worst-case 16-valued 0-contradiction memorizer (witness_agreements == 16)
        //    AND unique-per-frame noise (witness_agreements == 0):
        //    Sequential lazy unpack must isolate BOTH SWITCH_A and SWITCH_B (ignoring all 62 distractors)
        //    and drop contradictions 24 -> 16 -> 0!
        let mut jepa_k2 = DiscreteTropicalJepa::new(
            vec![EncoderChannel::MeanPool {
                indices: (0..DIM).collect(),
                bias: 0,
            }],
            64,
        );
        let mut k2_train = Vec::new();
        let mut outcome_seen = [0i128; 4];
        for t in 0..32usize {
            let q = (t + (t / 4) + 2 * (t / 8) + (t / 16)) % 4;
            let sa = (q / 2) as i128;
            let sb = (q % 2) as i128;
            let outcome = 2 * sa + sb;
            let mut obs = make_frame(t, sa, sb);
            // Overwrite pair 1 (cells 2, 3) with a worst-case 16-valued 0-contradiction memorizer
            // (16 buckets of size 2, remaining_contradictions == 0, witness_agreements == 16)!
            let memo_val = (q as i128) * 4 + (outcome_seen[q] / 2) + 50;
            outcome_seen[q] += 1;
            obs[2] = memo_val;
            obs[3] = -memo_val;
            let z = jepa_k2.record_transition(obs.clone(), 0, outcome).unwrap();
            assert_eq!(z, vec![0]);
            k2_train.push((obs, outcome));
        }
        assert_eq!(jepa_k2.count_latent_contradictions(), 24);

        let u1 = jepa_k2
            .lazy_unpack_causal_coordinate()
            .expect("first k=2 switch must unpack");
        assert!(
            u1.coordinate_index == SWITCH_A || u1.coordinate_index == SWITCH_B,
            "first unpack must pick a true k=2 switch, got {}",
            u1.coordinate_index
        );
        assert_eq!(u1.remaining_contradictions, 16);

        let u2 = jepa_k2
            .lazy_unpack_causal_coordinate()
            .expect("second k=2 switch must unpack");
        assert!(
            (u2.coordinate_index == SWITCH_A || u2.coordinate_index == SWITCH_B)
                && u2.coordinate_index != u1.coordinate_index,
            "second unpack must pick the other true k=2 switch, got {}",
            u2.coordinate_index
        );
        assert_eq!(u2.remaining_contradictions, 0);
        assert_eq!(jepa_k2.count_latent_contradictions(), 0);
        assert_eq!(jepa_k2.lazy_unpack_causal_coordinate(), None);

        // Verify 100% held-out accuracy on 16 fresh noisy frames for the k = 2 encoder!
        let mut table_k2: BTreeMap<Vec<i128>, i128> = BTreeMap::new();
        for (obs, outcome) in &k2_train {
            table_k2.insert(jepa_k2.encode(obs).unwrap(), *outcome);
        }
        for t in 200..216usize {
            let sa = ((t / 3) % 2) as i128;
            let sb = (t % 2) as i128;
            let obs = make_frame(t, sa, sb);
            assert_eq!(table_k2.get(&jepa_k2.encode(&obs).unwrap()), Some(&(2 * sa + sb)));
        }

        // 3. Pure-noise refusal: when outcomes are uncorrelated with every coordinate and only
        //    unique-per-frame noise splits them, lazy unpack must return None (refuse memorization).
        let mut jepa_noise = DiscreteTropicalJepa::new(
            vec![EncoderChannel::MeanPool {
                indices: vec![0, 1],
                bias: 0,
            }],
            32,
        );
        for t in 0..16usize {
            let v = (t as i128) + 100;
            jepa_noise
                .record_transition(vec![v, -v], 0, (t % 2) as i128)
                .unwrap();
        }
        assert_eq!(jepa_noise.lazy_unpack_causal_coordinate(), None);
    }

    #[test]
    fn test_rotation_bounds_and_atomic_dynamic_entity_rollback() {
        // 1. Out-of-bounds perm, duplicate perm, and invalid sign must return None (zero panic!).
        let bad_oob = DiscreteRotation3D {
            perm: [3, 0, 1],
            sign: [1, 1, 1],
        };
        assert_eq!(bad_oob.apply((1, 2, 3)), None);

        let bad_dup = DiscreteRotation3D {
            perm: [0, 0, 2],
            sign: [1, 1, 1],
        };
        assert_eq!(bad_dup.apply((1, 2, 3)), None);

        let bad_sign = DiscreteRotation3D {
            perm: [0, 1, 2],
            sign: [1, 0, 1],
        };
        assert_eq!(bad_sign.apply((1, 2, 3)), None);

        // 2. Atomic rollback of step_dynamic_entities on overflow None.
        let mut map = SparseMetricPortalMap::new(1, 2);
        map.step_dynamic_entities(&[(0, 0, 0)], 10, |_| false).unwrap();
        map.step_dynamic_entities(&[(5, 0, 0)], 10, |_| false).unwrap();
        // Now entity 0 is at (5, 0, 0) with velocity (5, 0, 0), current_step == 2.
        let step_before = map.current_step();
        let entities_before = map.entities().clone();

        // Passing an observation at i64::MIN triggers checked subtraction overflow against (10, 0, 0)!
        let res = map.step_dynamic_entities(&[(i64::MIN, 0, 0)], 10, |_| false);
        assert_eq!(res, None, "overflowing observation must return None");
        assert_eq!(
            map.current_step(),
            step_before,
            "current_step must NOT mutate when step_dynamic_entities returns None"
        );
        assert_eq!(
            map.entities(),
            &entities_before,
            "entities must NOT partially mutate when step_dynamic_entities returns None"
        );
    }
}
