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
(`Valuation.IsRankOneDiscrete.of_surjective`).

## Main results

* `Valuation.IsRankOneDiscrete.of_surjective`: a surjective valuation into a linearly ordered
  commutative group with zero whose units form a nontrivial cyclic group is rank-one discrete.
* `Valuation.log_div_units`, `Valuation.eq_of_le_of_log_div_toNat_eq_zero`: log-gap lemmas for
  `ℤᵐ⁰`-valued valuations on fields.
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

/-- The log of the valuation of a quotient of units `y / x` is `log (v y) - log (v x)`. -/
theorem log_div_units {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) (x y : Kˣ) :
    (v ((y / x : Kˣ) : K)).log = (v (y : K)).log - (v (x : K)).log := by
  simp [WithZero.log_div]

/-- For two units `x y : Kˣ` with `v x ≤ v y` under a `ℤᵐ⁰`-valued valuation, vanishing of the
log-gap `(v (y / x)).log.toNat` forces `v x = v y`. -/
theorem eq_of_le_of_log_div_toNat_eq_zero {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) {x y : Kˣ}
    (hle : v (x : K) ≤ v (y : K)) (hgap : (v ((y / x : Kˣ) : K)).log.toNat = 0) :
    v (x : K) = v (y : K) := by
  have hlog : (v (y : K)).log - (v (x : K)).log ≤ 0 := by
    rw [← v.log_div_units x y]; exact Int.toNat_eq_zero.mp hgap
  have hge : v (y : K) ≤ v (x : K) := by
    simpa only [WithZero.exp_zero, mul_one] using
      (TauCeti.mul_exp_le_iff_log_add_le (by simp) (by simp) 0).mpr (by omega)
  exact le_antisymm hle hge

end Valuation
