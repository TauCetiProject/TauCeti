/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FittingIdeal.Content

import Mathlib.LinearAlgebra.TensorProduct.Projective

/-!
# Closed conditions on a projective base change

Let `B` be a projective `A`-algebra and `T` an `A`-algebra. For an ideal `I` of `B ⊗[A] T`, the
content of `I` over `T` (the ideal of `1 × 1` minors of its image in `T ⊗[A] B`) is an ideal `J`
of `T` such that a map `φ : T → T'` of `A`-algebras kills
`J` exactly when `B ⊗ φ` kills `I` (`Ideal.exists_forall_tensorProduct_map_eq_zero_iff`). This
is the algebraic input to the Weil restriction of closed conditions along `A → B`. It follows
from `IsBaseChange.minorsIdeal_one_le_ker_iff`, after writing `B ⊗[A] T'` as the base change of
`T ⊗[A] B` along `T → T'`.

## References

* S. Bosch, W. Lütkebohmert and M. Raynaud, *Néron Models*, §7.6, for Weil restriction.
-/

public section

open scoped TensorProduct

namespace Ideal

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- **Closed conditions descend along a projective algebra.** For `B` projective over `A` and an
ideal `I` of `B ⊗[A] T`, there is an ideal `J` of `T` such that a map `φ : T → T'` of
`A`-algebras kills `J` exactly when `B ⊗ φ` kills `I`. The proof takes for `J` the content of
`I`. -/
theorem exists_forall_tensorProduct_map_eq_zero_iff [Module.Projective A B] {T : Type*}
    [CommRing T] [Algebra A T] (I : Ideal (B ⊗[A] T)) :
    ∃ J : Ideal T, ∀ {T' : Type*} [CommRing T'] [Algebra A T'] (φ : T →ₐ[A] T'),
      (∀ a ∈ I, Algebra.TensorProduct.map (AlgHom.id B B) φ a = 0) ↔ ∀ t ∈ J, φ t = 0 := by
  let e := Algebra.TensorProduct.comm A T B
  let N : Submodule T (T ⊗[A] B) := (I.comap e.toAlgHom).restrictScalars T
  refine ⟨N.minorsIdeal 1, fun {T'} _ _ φ ↦ ?_⟩
  let : Algebra T T' := φ.toRingHom.toAlgebra
  have : IsScalarTower A T T' := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let f : T ⊗[A] B →ₗ[T] T' ⊗[A] B :=
    TensorProduct.AlgebraTensorModule.map (Algebra.linearMap T T') LinearMap.id
  have hc : IsBaseChange T' ((f : T ⊗[A] B →ₗ[A] T' ⊗[A] B) ∘ₗ TensorProduct.mk A T B 1) := by
    convert TensorProduct.isBaseChange A B T' using 1
    ext b
    simp [f]
  have hbc := (IsBaseChange.of_comp (TensorProduct.isBaseChange A B T) hc)
    |>.minorsIdeal_one_le_ker_iff (N := N)
  have hfe (x : T ⊗[A] B) : Algebra.TensorProduct.comm A T' B (f x) =
      Algebra.TensorProduct.map (AlgHom.id B B) φ (e x) := by
    induction x with
    | tmul t b => simp [f, e, RingHom.algebraMap_toAlgebra]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h1 : (∀ a ∈ I, Algebra.TensorProduct.map (AlgHom.id B B) φ a = 0) ↔
      ∀ x ∈ N, f x = 0 := by
    refine ⟨fun h x hx ↦ ?_, fun h a ha ↦ ?_⟩
    · rw [← EmbeddingLike.map_eq_zero_iff (f := Algebra.TensorProduct.comm A T' B), hfe]
      exact h _ (by simpa [N] using hx)
    · obtain ⟨x, rfl⟩ := e.surjective a
      rw [← hfe, EmbeddingLike.map_eq_zero_iff]
      exact h x (by simpa [N] using ha)
  have h2 : N.minorsIdeal 1 ≤ RingHom.ker (algebraMap T T') ↔ ∀ t ∈ N.minorsIdeal 1, φ t = 0 :=
    ⟨fun h t ht ↦ RingHom.mem_ker.1 (h ht), fun h t ht ↦ RingHom.mem_ker.2 (h t ht)⟩
  exact h1.trans (hbc.symm.trans h2)

end Ideal
