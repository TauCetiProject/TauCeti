/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Tactic.Abel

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

/-- A perturbation `A - F ∘ Φ` of an invertible map `A` by a map factoring through `N` is invertible
exactly when `1 - Φ ∘ A⁻¹ ∘ F` is invertible on `N`. -/
theorem isUnit_sub_comp_iff {A : M →L[R] M} (hA : IsUnit A) (F : N →L[R] M) (Φ : M →L[R] N) :
    IsUnit (A - F.comp Φ) ↔ IsUnit (1 - Φ.comp ((Ring.inverse A).comp F)) := by
  have hfac : A - F.comp Φ = A * (1 - ((Ring.inverse A).comp F).comp Φ) := by
    ext x
    simp [mul_apply_eq_comp, ← mul_apply_eq_comp A (Ring.inverse A), Ring.mul_inverse_cancel _ hA]
  rw [hfac, ← hA.unit_spec, Units.isUnit_units_mul, isUnit_one_sub_comp_comm]

/-- **Woodbury identity.** If `A` and `1 - Φ ∘ A⁻¹ ∘ F` are invertible, then
`(A - F ∘ Φ)⁻¹ = A⁻¹ + A⁻¹ ∘ F ∘ (1 - Φ ∘ A⁻¹ ∘ F)⁻¹ ∘ Φ ∘ A⁻¹`. -/
theorem ringInverse_sub_comp {A : M →L[R] M} (hA : IsUnit A) (F : N →L[R] M) (Φ : M →L[R] N)
    (h : IsUnit (1 - Φ.comp ((Ring.inverse A).comp F))) :
    Ring.inverse (A - F.comp Φ) = Ring.inverse A + (Ring.inverse A).comp
      (F.comp ((Ring.inverse (1 - Φ.comp ((Ring.inverse A).comp F))).comp
        (Φ.comp (Ring.inverse A)))) := by
  set B := Ring.inverse A
  set S := Ring.inverse (1 - Φ.comp (B.comp F))
  have hAB : ∀ y, A (B y) = y := fun y ↦ by
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hA, one_apply_eq_self]
  -- `S u = u + Φ (B (F (S u)))` is the statement `(1 - Φ ∘ B ∘ F) ∘ S = 1` at `u`.
  have hS : ∀ u, F (S u) = F u + F (Φ (B (F (S u)))) := fun u ↦ by
    have := congrArg F (DFunLike.congr_fun (Ring.mul_inverse_cancel _ h) u)
    simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, comp_apply, map_sub] at this
    rw [← this, sub_add_cancel]
  have hright : (A - F.comp Φ) * (B + B.comp (F.comp (S.comp (Φ.comp B)))) = 1 := by
    ext x
    have key := hS (Φ (B x))
    simp only [mul_apply_eq_comp, sub_apply, add_apply, comp_apply, map_add, hAB,
      one_apply_eq_self]
    generalize F (Φ (B (F (S (Φ (B x)))))) = y at key ⊢
    rw [key]
    abel
  calc Ring.inverse (A - F.comp Φ)
      = Ring.inverse (A - F.comp Φ) *
          ((A - F.comp Φ) * (B + B.comp (F.comp (S.comp (Φ.comp B))))) := by
        rw [hright, mul_one]
    _ = B + B.comp (F.comp (S.comp (Φ.comp B))) :=
        Ring.inverse_mul_cancel_left _ _ ((isUnit_sub_comp_iff hA F Φ).2 h)

end ContinuousLinearMap
