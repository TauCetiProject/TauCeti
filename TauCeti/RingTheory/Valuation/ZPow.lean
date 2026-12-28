/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.RingTheory.Valuation.Basic

/-!
# Valuations of integer powers

For a valuation `v` on a division ring and an element `x` with `v x ≠ 0`, multiplying `a` by
`x ^ (-s)` shifts a comparison with an integer power of `x` by `s`:
`v (x ^ m) < v (a * x ^ (-s))` exactly when `v (x ^ (m + s)) < v a`. In additive notation, with
`x` of valuation `1`, this is `m < v(a) - s ↔ m + s < v(a)`.

For a valuation with values in `ℤᵐ⁰` and an element `x` of additive valuation `1`, that is
`v x = exp (-1)`, the power `x ^ m` has the value `exp (-m)`.

If a self-map `σ` preserves a valuation, so do its iterates. This gives the valuations of the
elements `σ^[n] (x ^ m)`.

## Main results

* `Valuation.map_zpow_lt_map_mul_zpow_neg_iff`: `v (x ^ m) < v (a * x ^ (-s))` exactly when
  `v (x ^ (m + s)) < v a`.
* `Valuation.eq_of_mul_eq_mul_of_map_eq_zpow`: if `v x` is neither `0` nor `1`, an equation
  `c' * d = e * c`, where `c` and `c'` have the same nonzero valuation and `d`, `e` have those of
  `x ^ m`, `x ^ n`, forces `m = n`.
* `Valuation.eq_zero_of_apply_eq_zpow_mul`: if `σ` preserves `v`, and `v u ≠ 1` for a unit `u`, then
  `σ c = u ^ n * c` with `n ≠ 0` forces `c = 0`.
* `Valuation.map_iterate_eq_of_forall_map_eq`: if `σ` preserves `v`, then `v (σ^[n] x) = v x`.
* `Valuation.map_zpow_of_eq_exp_neg_one`: if `v x = exp (-1)`, then `v (x ^ m) = exp (-m)`.
-/

public section

namespace Valuation

/-- If a map `σ` preserves the valuation `v`, then so does every iterate of `σ`. -/
theorem map_iterate_eq_of_forall_map_eq {R Γ₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀]
    (v : Valuation R Γ₀) {σ : R → R} (hv : ∀ x, v (σ x) = v x) (n : ℕ) (x : R) :
    v (σ^[n] x) = v x :=
  congrFun (Function.iterate_invariant (funext hv) n) x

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

/-- A map `σ` that preserves the valuation `v` has no eigenvector whose eigenvalue is a nonzero
power of a unit `u` with `v u ≠ 1`: if `σ c = u ^ n * c` and `n ≠ 0`, then `c = 0`. -/
theorem eq_zero_of_apply_eq_zpow_mul {σ : K → K} (hv : ∀ x, v (σ x) = v x) {u : Kˣ} (hu : v u ≠ 1)
    {n : ℤ} (hn : n ≠ 0) {c : K} (hc : σ c = ((u ^ n : Kˣ) : K) * c) : c = 0 := by
  by_contra h₀
  exact hn (v.eq_of_mul_eq_mul_of_map_eq_zpow (x := u) (d := 1) (m := 0)
    ((map_ne_zero v).2 u.ne_zero) hu h₀ (hv c) (by simp) (by simp) ((mul_one _).trans hc)).symm

open scoped WithZero in
/-- An integer power `x ^ m` of an element with `v x = exp (-1)` has the valuation `exp (-m)`. -/
theorem map_zpow_of_eq_exp_neg_one {K : Type*} [DivisionRing K] (v : Valuation K ℤᵐ⁰) {x : K}
    (hx : v x = WithZero.exp (-1)) (m : ℤ) : v (x ^ m) = WithZero.exp (-m) := by
  rw [map_zpow₀, hx, ← WithZero.exp_zsmul, smul_neg, smul_eq_mul, mul_one]

end Valuation
