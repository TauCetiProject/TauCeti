/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The Woodbury identity for continuous linear maps

Let `A : M →L[R] M` be invertible, and perturb it by a map `F ∘ Φ` factoring through a second
module `N`, with `F : N →L[R] M` and `Φ : M →L[R] N`. The perturbed map `A - F ∘ Φ` is invertible
exactly when the map `1 - Φ ∘ A⁻¹ ∘ F` on `N` is (`ContinuousLinearMap.isUnit_sub_comp_iff`), and
then

`(A - F ∘ Φ)⁻¹ = A⁻¹ + A⁻¹ ∘ F ∘ (1 - Φ ∘ A⁻¹ ∘ F)⁻¹ ∘ Φ ∘ A⁻¹`

(`ContinuousLinearMap.ringInverse_sub_comp`). Inverses are `Ring.inverse` in the endomorphism
rings. This is the Woodbury identity, the operator form of Mathlib's matrix identity
`Matrix.add_mul_mul_inv_eq_sub`. When `N` is finite-dimensional it reduces the inversion of a
finite-rank perturbation of `A` to the inversion of an operator on `N`, that is, to a determinant.
-/

public section

namespace ContinuousLinearMap

variable {R M N : Type*} [Ring R]
  [TopologicalSpace M] [AddCommGroup M] [Module R M] [IsTopologicalAddGroup M]
  [TopologicalSpace N] [AddCommGroup N] [Module R N] [IsTopologicalAddGroup N]

omit [IsTopologicalAddGroup N] in
private theorem sub_comp_eq_mul {A : M →L[R] M} (hA : IsUnit A) (F : N →L[R] M) (Φ : M →L[R] N) :
    A - F.comp Φ = A * (1 - ((Ring.inverse A).comp F).comp Φ) := by
  ext x
  simp [mul_apply_eq_comp, ← mul_apply_eq_comp A (Ring.inverse A), Ring.mul_inverse_cancel _ hA]

/-- A perturbation `A - F ∘ Φ` of an invertible map `A` by a map factoring through `N` is invertible
exactly when `1 - Φ ∘ A⁻¹ ∘ F` is invertible on `N`. -/
theorem isUnit_sub_comp_iff {A : M →L[R] M} (hA : IsUnit A) (F : N →L[R] M) (Φ : M →L[R] N) :
    IsUnit (A - F.comp Φ) ↔ IsUnit (1 - Φ.comp ((Ring.inverse A).comp F)) := by
  rw [sub_comp_eq_mul hA, ← hA.unit_spec, Units.isUnit_units_mul, isUnit_one_sub_comp_comm]

/-- **Woodbury identity.** If `A` and `1 - Φ ∘ A⁻¹ ∘ F` are invertible, then
`(A - F ∘ Φ)⁻¹ = A⁻¹ + A⁻¹ ∘ F ∘ (1 - Φ ∘ A⁻¹ ∘ F)⁻¹ ∘ Φ ∘ A⁻¹`. -/
theorem ringInverse_sub_comp {A : M →L[R] M} (hA : IsUnit A) (F : N →L[R] M) (Φ : M →L[R] N)
    (h : IsUnit (1 - Φ.comp ((Ring.inverse A).comp F))) :
    Ring.inverse (A - F.comp Φ) = Ring.inverse A + (Ring.inverse A).comp
      (F.comp ((Ring.inverse (1 - Φ.comp ((Ring.inverse A).comp F))).comp
        (Φ.comp (Ring.inverse A)))) := by
  -- Invert `A - F ∘ Φ = A * (1 - (A⁻¹ ∘ F) ∘ Φ)` factor by factor, the second factor by the
  -- rectangular Jacobson identity.
  rw [sub_comp_eq_mul hA, Ring.inverse_mul (Or.inl hA),
    ringInverse_one_sub_comp _ _ h, add_mul, one_mul]
  simp only [mul_def, comp_assoc]

end ContinuousLinearMap
