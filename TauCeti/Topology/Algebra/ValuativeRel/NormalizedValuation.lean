/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
public import Mathlib.Topology.Instances.Int
public import TauCeti.RingTheory.Valuation.Discrete.AddVal
import Mathlib.Topology.Algebra.Group.Units

/-!
# Continuity of the normalized valuation

Let `R` be a ring with a valuative topology and let `v` be a compatible valuation of `R` which is
discrete of rank one. The normalized valuation `Rˣ → ℤ` of `v` is continuous for the discrete
topology on `ℤ`. Neither completeness nor local compactness is assumed, so this applies to the
completion of the maximal unramified extension of a local field.

## Main results

* `Valuation.continuous_normalizedValuation`: the normalized valuation is continuous.
-/

public section

namespace Valuation

/-- The normalized valuation of a rank-one discrete valuation that is compatible with a valuative
topology is continuous for the discrete topology on `ℤ`. -/
theorem continuous_normalizedValuation {R Γ₀ : Type*} [Ring R] [ValuativeRel R]
    [TopologicalSpace R] [IsValuativeTopology R] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation R Γ₀) [v.Compatible] [v.IsRankOneDiscrete] :
    Continuous v.normalizedValuation := by
  refine continuous_of_continuousAt_one _ ((continuousAt_const (y := 1)).congr ?_)
  filter_upwards [Units.continuous_val.continuousAt.preimage_mem_nhds
    (v.locally_const (x := ((1 : Rˣ) : R)) (by simp))] with x hx
  exact (v.normalizedValuation_eq_one_iff.mpr (by simpa using hx)).symm

end Valuation
