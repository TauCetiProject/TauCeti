/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Valued.ValuedField

import TauCeti.Topology.Algebra.ValuativeRel.Completion

/-!
# Compatibility of `Valued` and `ValuativeRel` structures on completions

Let `K` be a valued field carrying a compatible `ValuativeRel` structure with valuative topology.
Both the `Valued` and `ValuativeRel` APIs extend the valuation of `K` to
`UniformSpace.Completion K`. This file shows that the resulting integer rings on
`UniformSpace.Completion K` coincide and that the extended `Valued` valuation is compatible with
the extended `ValuativeRel` structure, allowing `Valuation.Compatible` results such as
`Valuation.valuationSubringEquivInteger` to apply directly on completions.

## Main results

* `Valued.integer_completion_eq_valuationSubring`: on the completion of a valued field with a
  compatible `ValuativeRel` structure, the `ValuativeRel` integer ring agrees with the extended
  `Valued` valuation subring.
* `Valued.compatible_valuedCompletion`: the extended `Valued` valuation on the completion is
  compatible with the extended `ValuativeRel` structure.
-/

public section

namespace Valued

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]

/-- On the completion of a valued field `K` with a compatible `ValuativeRel` structure, the
`ValuativeRel` integer ring agrees with the valuation subring of the extended `Valued`
structure. -/
theorem integer_completion_eq_valuationSubring [ValuativeRel K] [IsValuativeTopology K]
    [(Valued.v : Valuation K Γ₀).Compatible] :
    (ValuativeRel.valuation (UniformSpace.Completion K)).integer =
      (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).valuationSubring.toSubring := by
  ext z
  have hcl : IsClosed {z : UniformSpace.Completion K |
      z ∈ (ValuativeRel.valuation (UniformSpace.Completion K)).integer ↔
        z ∈ (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).valuationSubring} :=
    (Homeomorph.refl _).isClosed_setOfPred_iff
      (Valuation.isClopen_integer (v := ValuativeRel.valuation (UniformSpace.Completion K)))
      (Valued.isClopen_integer _)
  refine UniformSpace.Completion.induction_on z hcl fun a ↦ ?_
  rw [UniformSpace.Completion.coe_mem_integer_iff, ValuationSubring.mem_toSubring,
    Valuation.mem_valuationSubring_iff, Valued.valuedCompletion_apply, Valuation.mem_integer_iff]
  exact (ValuativeRel.isEquiv (ValuativeRel.valuation K)
    (Valued.v : Valuation K Γ₀)).le_one_iff_le_one

/-- On the completion of a valued field `K` with a compatible `ValuativeRel` structure, the
extended `Valued` valuation is compatible with the extended `ValuativeRel` structure. This lets
`Valuation.Compatible` results such as `Valuation.valuationSubringEquivInteger` apply directly on
`UniformSpace.Completion K`. -/
instance compatible_valuedCompletion [ValuativeRel K] [IsValuativeTopology K]
    [(Valued.v : Valuation K Γ₀).Compatible] :
    (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).Compatible :=
  (Valuation.isEquiv_of_val_le_one
    (v := ValuativeRel.valuation (UniformSpace.Completion K))
    (v' := (Valued.v : Valuation (UniformSpace.Completion K) Γ₀)) fun z ↦ by
      simpa only [Valuation.mem_integer_iff, ValuationSubring.mem_toSubring,
        Valuation.mem_valuationSubring_iff] using
        SetLike.ext_iff.mp
          (integer_completion_eq_valuationSubring (K := K) (Γ₀ := Γ₀)) z).compatible

end Valued
