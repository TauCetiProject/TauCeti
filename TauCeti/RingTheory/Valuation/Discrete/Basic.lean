/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Discrete.Basic
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt

/-!
# Basic facts about discrete valuations

A surjective valuation into a linearly ordered commutative group with zero whose units form a
nontrivial cyclic group (such as `ℤᵐ⁰`) is rank-one discrete
(`Valuation.IsRankOneDiscrete.of_surjective`). For `ℤᵐ⁰`-valued valuations on a field, vanishing of
the log-gap `(v (y / x)).log.toNat` forces `v x = v y`
(`Valuation.eq_of_le_of_log_div_toNat_eq_zero`), and a positive log-gap across an adjacent pair
`a ⋖ b` allows dividing a monotone unit tuple by a step cocharacter while preserving monotonicity
(`Valuation.monotone_div_step_of_log_div_toNat_eq_succ`).

## Main results

* `Valuation.IsRankOneDiscrete.of_surjective`: a surjective valuation into a linearly ordered
  commutative group with zero whose units form a nontrivial cyclic group is rank-one discrete.
* `Valuation.eq_of_le_of_log_div_toNat_eq_zero`: for units `x y : Kˣ` with `v x ≤ v y`, vanishing of
  `(v (y / x)).log.toNat` forces `v x = v y`.
* `Valuation.monotone_div_step_of_log_div_toNat_eq_succ`: dividing a monotone unit tuple
  `t : m → Kˣ` with positive log-gap across `a ⋖ b` by the step cocharacter
  `fun j ↦ if j < b then ϖ else 1` preserves monotonicity.
-/

public section

namespace Valuation

/-- A surjective valuation into a linearly ordered commutative group with zero whose units form a
nontrivial cyclic group (such as `ℤᵐ⁰`) is rank-one discrete. -/
theorem IsRankOneDiscrete.of_surjective {R Γ : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Γ] [IsCyclic Γˣ] [Nontrivial Γˣ]
    {v : Valuation R Γ} (hv : Function.Surjective v) : v.IsRankOneDiscrete :=
  have := v.nontrivial_valueGroup_of_surjective hv
  .mk' v

/-- For two units `x y : Kˣ` with `v x ≤ v y` under a `ℤᵐ⁰`-valued valuation, vanishing of the
log-gap `(v (y / x)).log.toNat` forces `v x = v y`. -/
theorem eq_of_le_of_log_div_toNat_eq_zero {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) {x y : Kˣ}
    (hle : v (x : K) ≤ v (y : K)) (hgap : (v ((y / x : Kˣ) : K)).log.toNat = 0) :
    v (x : K) = v (y : K) := by
  have hlog : (v (y : K)).log - (v (x : K)).log ≤ 0 := by
    have hdiv : (v ((y / x : Kˣ) : K)).log = (v (y : K)).log - (v (x : K)).log := by
      simp [WithZero.log_div]
    rw [← hdiv]
    exact Int.toNat_eq_zero.mp hgap
  have hge : v (y : K) ≤ v (x : K) := by
    simpa only [WithZero.exp_zero, mul_one] using
      (TauCeti.mul_exp_le_iff_log_add_le (by simp) (by simp) 0).mpr (by omega)
  exact le_antisymm hle hge

/-- If `t : m → Kˣ` has monotone `ℤᵐ⁰`-valuation with positive log-gap across `a ⋖ b`, then
dividing `t` by the step cocharacter `w i := if i < b then ϖ else 1` (`v ϖ = exp (-1)`) preserves
monotonicity of valuations. -/
theorem monotone_div_step_of_log_div_toNat_eq_succ {K m : Type*} [Field K]
    [LinearOrder m] (v : Valuation K (WithZero (Multiplicative ℤ))) {ϖ : Kˣ}
    (hϖ : v (ϖ : K) = WithZero.exp (-1)) {a b : m} (hab : a ⋖ b) {t : m → Kˣ}
    (ht : Monotone fun i ↦ v (t i : K)) {n : ℕ}
    (hgap : (v ((t b / t a : Kˣ) : K)).log.toNat = n + 1) :
    Monotone fun i ↦ v ((t / fun j ↦ if j < b then ϖ else 1) i : K) := by
  intro i j hij
  simp only [Pi.div_apply, Units.val_div_eq_div_val, map_div₀]
  by_cases hi : i < b <;> by_cases hj : j < b <;>
    simp only [hi, hj, ↓reduceIte, Units.val_one, map_one, div_one, hϖ, WithZero.exp_neg,
      div_inv_eq_mul]
  · exact mul_le_mul_of_nonneg_right (ht hij) zero_le
  · have h1 : (v ((t b / t a : Kˣ) : K)).log = (v (t b : K)).log - (v (t a : K)).log := by
      simp [WithZero.log_div]
    have hstep : v (t a : K) * WithZero.exp 1 ≤ v (t b : K) :=
      (TauCeti.mul_exp_le_iff_log_add_le (by simp) (by simp) 1).mpr (by omega)
    exact (mul_le_mul_of_nonneg_right (ht (hab.le_of_lt hi)) zero_le).trans
      (hstep.trans (ht (le_of_not_gt hj)))
  · exact absurd (hij.trans_lt hj) hi
  · exact ht hij

end Valuation
