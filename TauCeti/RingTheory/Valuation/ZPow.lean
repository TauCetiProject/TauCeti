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

end Valuation
