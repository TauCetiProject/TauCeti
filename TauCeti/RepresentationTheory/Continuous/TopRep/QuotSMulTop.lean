/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.Subquotients
import TauCeti.Algebra.Module.Torsion.Snake
import TauCeti.RepresentationTheory.Continuous.TopRep.KernelCokernel
import TauCeti.RepresentationTheory.QuotSMulTop

/-!
# The quotient of a topological representation by a scalar

Let `X` be a topological representation of a monoid `G` over a commutative ring `R`, and let
`r : R`. The submodule `rX` is invariant, and the sequence `X → X → X/rX`, with first map
multiplication by `r`, is exact.

## Main results

* `TopRep.smul_top_stable`: the submodule `rX` is invariant.
* `TopRep.exact_smul_quotientπ`: the sequence `X → X → X/rX` is exact.
* `TopRep.smul_quotientπ` and `TopRep.smul_comp_quotientπ`: the projection `X → X/rX` is killed by
  `r`.
-/

public section

open CategoryTheory
open scoped Pointwise

namespace TopRep

variable {R G : Type*} [CommRing R] [TopologicalSpace R] [Monoid G] (X : TopRep R G) (r : R)

/-- The submodule `rX` of a topological representation `X` is invariant. -/
theorem smul_top_stable (g : G) (x : X.V) (hx : x ∈ r • (⊤ : Submodule R X.V)) :
    X.ρ g x ∈ r • (⊤ : Submodule R X.V) :=
  X.ρ.toRepresentation.smul_top_le_comap_smul_top r g hx

/-- The sequence `X → X → X/rX`, with first map multiplication by `r`, is exact. -/
theorem exact_smul_quotientπ :
    Function.Exact (r • 𝟙 X : X ⟶ X).hom (quotientπ X (r • ⊤) (X.smul_top_stable r)).hom :=
  fun x ↦ by
    rw [quotientπ_apply]
    exact (TauCeti.exact_toLinearMap_mkQ r X.V x).trans
      (by simp only [Set.mem_range, smul_id_apply, DistribSMul.toLinearMap_apply])

/-- The scalar `r` kills the projection `X → X/rX`. -/
@[simp]
theorem smul_quotientπ : r • quotientπ X (r • ⊤) (X.smul_top_stable r) = 0 := by
  refine hom_ext (DFunLike.ext _ _ fun x ↦ ?_)
  rw [hom_smul, hom_zero, _root_.smul_apply, _root_.zero_apply, quotientπ_apply,
    ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_pointwise_smul x r ⊤ Submodule.mem_top

/-- Multiplication by `r` on `X` followed by the projection to `X/rX` is zero. -/
theorem smul_comp_quotientπ :
    (r • 𝟙 X) ≫ quotientπ X (r • ⊤) (X.smul_top_stable r) = 0 := by
  simp

end TopRep
