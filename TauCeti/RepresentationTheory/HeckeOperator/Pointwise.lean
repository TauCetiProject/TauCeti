/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.GelfandTrick
public import TauCeti.RepresentationTheory.HeckeOperator

/-!
# Comparison of linear and pointwise Hecke operators

Under finite coset support, evaluation of `Representation.heckeOperator` gives
`Representation.heckeOp`. This lets pointwise identities, such as the Gelfand-trick
adjoint formula, be used for the linear operators.
-/

public section

namespace Representation

/-- For a function supported on finitely many cosets, applying the linear Hecke operator agrees
with the pointwise Hecke action. -/
theorem heckeOperator_apply_eq_heckeOp {A G W : Type*} [CommSemiring A] [Group G]
    [AddCommMonoid W] [Module A W] (ρ : Representation A G W) {K : Subgroup G} {f : G → A}
    {v : W} (hf : (Function.support fun q : G ⧸ K ↦ f q.out).Finite) :
    ρ.heckeOperator K f v = ρ.heckeOp K f v := by
  rw [heckeOperator_eq_sum hf, LinearMap.sum_apply, heckeOp_def,
    finsum_eq_sum_of_support_subset _ (fun q hq ↦ hf.mem_toFinset.mpr (left_ne_zero_of_smul hq))]
  simp only [LinearMap.smul_apply]

end Representation
