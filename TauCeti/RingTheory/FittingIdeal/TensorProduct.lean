/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FittingIdeal.Content

import Mathlib.LinearAlgebra.TensorProduct.Projective
import TauCeti.Algebra.TensorProduct.MapLinear
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Closed conditions on a projective base change

Let `B` be a projective `A`-algebra and `T` an `A`-algebra. For an ideal `I` of `B ⊗[A] T`, the
content of `I` over `T` (the ideal of `1 × 1` minors of its image in `T ⊗[A] B`) is an ideal `J`
of `T` such that a map `φ : T → T'` of `A`-algebras kills
`J` exactly when `B ⊗ φ` kills `I` (`Ideal.exists_forall_tensorProduct_map_eq_zero_iff`). This
is the algebraic input to the Weil restriction of closed conditions along `A → B`.

It holds more generally for a projective `R`-module `M` and a submodule `N` of a scalar extension
`A ⊗[R] M` (`Submodule.minorsIdeal_one_le_ker_iff_rTensor`): a map `φ : A → A'` of `R`-algebras
kills the content of `N` exactly when `φ ⊗ M` kills `N`, and for the submodule spanned by a set it
is enough to test the elements of the set (`Submodule.minorsIdeal_one_span_le_ker_iff`). This
follows from `IsBaseChange.minorsIdeal_one_le_ker_iff`, since `A' ⊗[R] M` is the base change of
`A ⊗[R] M` along `φ`.

## References

* S. Bosch, W. Lütkebohmert and M. Raynaud, *Néron Models*, §7.6, for Weil restriction.
-/

public section

open scoped TensorProduct

namespace Submodule

variable {R A A' M : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing A'] [Algebra R A']
  [AddCommGroup M] [Module R M] [Module.Projective R M]

/-- **The content of a submodule of a scalar extension.** For `M` projective over `R` and a
submodule `N` of `A ⊗[R] M`, a map `φ : A → A'` of `R`-algebras kills the content of `N` exactly
when `φ ⊗ M` kills `N`. -/
theorem minorsIdeal_one_le_ker_iff_rTensor (N : Submodule A (A ⊗[R] M)) (φ : A →ₐ[R] A') :
    N.minorsIdeal 1 ≤ RingHom.ker (φ : A →+* A') ↔
      ∀ x ∈ N, φ.toLinearMap.rTensor M x = 0 := by
  let : Algebra A A' := φ.toRingHom.toAlgebra
  have hφ : algebraMap A A' = (φ : A →+* A') := φ.toRingHom.algebraMap_toAlgebra
  have : IsScalarTower R A A' := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let f : A ⊗[R] M →ₗ[A] A' ⊗[R] M :=
    TensorProduct.AlgebraTensorModule.rTensor R M (Algebra.linearMap A A')
  have hf (x : A ⊗[R] M) : f x = φ.toLinearMap.rTensor M x := by
    rw [TensorProduct.AlgebraTensorModule.rTensor_linearMap_apply]
    exact congr(LinearMap.rTensor M (AlgHom.toLinearMap $(AlgHom.ext fun a ↦ congr($hφ a))) x)
  have hc : IsBaseChange A' ((f : A ⊗[R] M →ₗ[R] A' ⊗[R] M) ∘ₗ TensorProduct.mk R A M 1) := by
    convert TensorProduct.isBaseChange R M A' using 1
    ext m
    simp [f]
  rw [← hφ]
  simpa only [hf] using (IsBaseChange.of_comp (TensorProduct.isBaseChange R M A) hc)
    |>.minorsIdeal_one_le_ker_iff (N := N)

/-- For `M` projective over `R` and a set `S` of elements of `A ⊗[R] M`, a map `φ : A → A'` of
`R`-algebras kills the content of the submodule spanned by `S` exactly when `φ ⊗ M` kills `S`. -/
theorem minorsIdeal_one_span_le_ker_iff (S : Set (A ⊗[R] M)) (φ : A →ₐ[R] A') :
    (span A S).minorsIdeal 1 ≤ RingHom.ker (φ : A →+* A') ↔
      ∀ x ∈ S, φ.toLinearMap.rTensor M x = 0 := by
  rw [minorsIdeal_one_le_ker_iff_rTensor]
  refine ⟨fun h x hx ↦ h x (subset_span hx), fun h x hx ↦ ?_⟩
  induction hx using span_induction with
  | mem x hx => exact h x hx
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [AlgHom.rTensor_toLinearMap_apply_smul, hx, smul_zero]

end Submodule

namespace Ideal

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- **Closed conditions descend along a projective algebra.** For `B` projective over `A` and an
ideal `I` of `B ⊗[A] T`, there is an ideal `J` of `T` such that a map `φ : T → T'` of
`A`-algebras kills `J` exactly when `B ⊗ φ` kills `I`; `J` can be taken to be the content of
`I`. -/
theorem exists_forall_tensorProduct_map_eq_zero_iff [Module.Projective A B] {T : Type*}
    [CommRing T] [Algebra A T] (I : Ideal (B ⊗[A] T)) :
    ∃ J : Ideal T, ∀ {T' : Type*} [CommRing T'] [Algebra A T'] (φ : T →ₐ[A] T'),
      (∀ a ∈ I, Algebra.TensorProduct.map (AlgHom.id B B) φ a = 0) ↔ ∀ t ∈ J, φ t = 0 := by
  let e := Algebra.TensorProduct.comm A T B
  let N : Submodule T (T ⊗[A] B) := (I.comap e.toAlgHom).restrictScalars T
  refine ⟨N.minorsIdeal 1, fun {T'} _ _ φ ↦ ?_⟩
  have hfe (x : T ⊗[A] B) : Algebra.TensorProduct.comm A T' B (φ.toLinearMap.rTensor B x) =
      Algebra.TensorProduct.map (AlgHom.id B B) φ (e x) := by
    simp only [e]
    rw [Algebra.TensorProduct.map_id_left_restrictScalars_apply, ← AlgHom.lTensor_toLinearMap_apply,
      ← AlgEquiv.toLinearEquiv_apply, ← AlgEquiv.toLinearEquiv_apply,
      Algebra.TensorProduct.comm_toLinearEquiv, Algebra.TensorProduct.comm_toLinearEquiv,
      LinearMap.lTensor_comm]
  have h1 : (∀ a ∈ I, Algebra.TensorProduct.map (AlgHom.id B B) φ a = 0) ↔
      ∀ x ∈ N, φ.toLinearMap.rTensor B x = 0 := by
    refine ⟨fun h x hx ↦ ?_, fun h a ha ↦ ?_⟩
    · rw [← EmbeddingLike.map_eq_zero_iff (f := Algebra.TensorProduct.comm A T' B), hfe]
      exact h _ (by simpa [N] using hx)
    · obtain ⟨x, rfl⟩ := e.surjective a
      rw [← hfe, EmbeddingLike.map_eq_zero_iff]
      exact h x (by simpa [N] using ha)
  have h2 : N.minorsIdeal 1 ≤ RingHom.ker (φ : T →+* T') ↔ ∀ t ∈ N.minorsIdeal 1, φ t = 0 :=
    ⟨fun h t ht ↦ RingHom.mem_ker.1 (h ht), fun h t ht ↦ RingHom.mem_ker.2 (h t ht)⟩
  exact h1.trans ((N.minorsIdeal_one_le_ker_iff_rTensor φ).symm.trans h2)

end Ideal
