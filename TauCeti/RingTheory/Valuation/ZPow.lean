/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic

/-!
# Comparing valuations with integer powers

For a valuation `v` on a division ring and an element `x` with `v x ≠ 0`, multiplying `a` by
`x ^ (-s)` shifts a comparison with an integer power of `x` by `s`:
`v (x ^ m) < v (a * x ^ (-s))` exactly when `v (x ^ (m + s)) < v a`. In additive notation, with
`x` of valuation `1`, this is `m < v(a) - s ↔ m + s < v(a)`.

## Main results

* `Valuation.map_zpow_lt_map_mul_zpow_neg_iff`: `v (x ^ m) < v (a * x ^ (-s))` exactly when
  `v (x ^ (m + s)) < v a`.
* `Valuation.eq_of_mul_eq_mul_of_map_eq_zpow`: if `v x` is neither `0` nor `1`, an equation
  `c' * d = e * c`, where `c` and `c'` have the same nonzero valuation and `d`, `e` have those of
  `x ^ m`, `x ^ n`, forces `m = n`.
-/

public section

namespace Valuation

variable {K Γ₀ : Type*} [DivisionRing K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- Multiplying by `x ^ (-s)` shifts a comparison with an integer power of `x` by `s`:
`v (x ^ m) < v (a * x ^ (-s))` exactly when `v (x ^ (m + s)) < v a`, if `v x ≠ 0`. -/
theorem map_zpow_lt_map_mul_zpow_neg_iff {x : K} (hx : v x ≠ 0) (m s : ℤ) (a : K) :
    v (x ^ m) < v (a * x ^ (-s)) ↔ v (x ^ (m + s)) < v a := by
  rw [map_mul, map_zpow₀, map_zpow₀, map_zpow₀, zpow_neg,
    lt_mul_inv_iff₀ (zpow_pos (pos_iff_ne_zero.2 hx) s), zpow_add₀ hx]

/-- Let `v x` be neither `0` nor `1`. If `c' * d = e * c`, where `c ≠ 0` and `c'` have the same
valuation and `d` and `e` have the valuations of `x ^ m` and `x ^ n`, then `m = n`. -/
theorem eq_of_mul_eq_mul_of_map_eq_zpow {x c c' d e : K} (hx : v x ≠ 0) (hx' : v x ≠ 1)
    (hc : c ≠ 0) (hc' : v c' = v c) {m n : ℤ} (hd : v d = v x ^ m) (he : v e = v x ^ n)
    (h : c' * d = e * c) : m = n := by
  refine zpow_right_injective₀ (pos_iff_ne_zero.2 hx) hx'
    (mul_left_cancel₀ ((map_ne_zero v).2 hc) ?_)
  simpa only [map_mul, hc', hd, he, mul_comm] using congrArg v h

end Valuation
