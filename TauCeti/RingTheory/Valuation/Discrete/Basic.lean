/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Discrete.Basic
import TauCeti.Algebra.GroupWithZero.Range

/-!
# Basic facts about discrete valuations

A surjective valuation into a linearly ordered commutative group with zero whose units form a
nontrivial cyclic group (such as `ℤᵐ⁰`) is rank-one discrete
(`Valuation.IsRankOneDiscrete.of_surjective`).

## Main results

* `Valuation.IsRankOneDiscrete.of_surjective`: a surjective valuation into a linearly ordered
  commutative group with zero whose units form a nontrivial cyclic group is rank-one discrete.
* `Valuation.log_div_units`: log of the valuation of a quotient of units `y / x`.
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

end Valuation
