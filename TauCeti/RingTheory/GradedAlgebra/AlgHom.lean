/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import TauCeti.Algebra.Module.GradedModule.Internal

/-!
# Graded algebra maps as homogeneous linear maps

A graded algebra map `φ : 𝒜 →ₐᵍ[R] ℬ` sends each piece `𝒜 i` into `ℬ i`, so its underlying
linear map is homogeneous of degree zero. For `ℤ`-graded algebras it therefore commutes with
every Koszul twist `a ↦ (-1) ^ (q * |a|) a`, the sign bookkeeping of differential graded
algebras.

A surjective graded additive map is surjective on each piece, for any grading index, so that
graded quotient properties can be checked on homogeneous preimages.

## Main results

* `GradedAlgHom.isHomogeneous_toLinearMap`: the linear map underlying a graded algebra map is
  homogeneous of degree zero.
* `GradedFunLike.exists_mem_eq_of_surjective`: homogeneous elements have homogeneous preimages
  under any surjective graded additive map.
* `GradedAlgHom.map_koszulTwist`: a graded algebra map commutes with the Koszul twists.
-/

public section

namespace GradedFunLike

variable {ι A B σ τ F : Type*} [DecidableEq ι] [AddCommMonoid A] [AddCommMonoid B]
  [SetLike σ A] [SetLike τ B] [AddSubmonoidClass σ A] [AddSubmonoidClass τ B]
  {𝒜 : ι → σ} {ℬ : ι → τ} [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ]
  [FunLike F A B] [GradedFunLike F 𝒜 ℬ] [AddMonoidHomClass F A B]

/-- Every homogeneous target element has a homogeneous preimage under a surjective graded
additive map. Neither multiplication nor a shared scalar ring is needed. -/
theorem exists_mem_eq_of_surjective (f : F) (hf : Function.Surjective f) {p : ι} {b : B}
    (hb : b ∈ ℬ p) : ∃ a ∈ 𝒜 p, f a = b := by
  obtain ⟨a, rfl⟩ := hf b
  refine ⟨(DirectSum.decompose 𝒜 a p : A), (DirectSum.decompose 𝒜 a p).property, ?_⟩
  rw [← DirectSum.decompose_of_mem_same ℬ hb]
  clear hb
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i m =>
    have hm := map_mem f m.property
    by_cases h : i = p
    · subst h
      rw [DirectSum.decompose_of_mem_same 𝒜 m.property, DirectSum.decompose_of_mem_same ℬ hm]
    · rw [DirectSum.decompose_of_mem_ne 𝒜 m.property h, DirectSum.decompose_of_mem_ne ℬ hm h,
        map_zero]
  | add x y hx hy =>
    simp only [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add, map_add]
    rw [hx, hy]

end GradedFunLike

namespace GradedAlgHom

variable {R A B : Type*}

section AddMonoid

variable {ι : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
  [DecidableEq ι] [AddMonoid ι] {𝒜 : ι → Submodule R A} {ℬ : ι → Submodule R B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- The linear map underlying a graded algebra map is homogeneous of degree zero. -/
theorem isHomogeneous_toLinearMap (φ : 𝒜 →ₐᵍ[R] ℬ) :
    LinearMap.IsHomogeneous φ.toAlgHom.toLinearMap 𝒜 ℬ 0 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
    simpa only [add_zero, AlgHom.toLinearMap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      using φ.map_mem hx

/-- A surjective graded algebra map carries a vanishing source piece to a vanishing target
piece of the same degree. -/
theorem piece_eq_bot_of_surjective (f : 𝒜 →ₐᵍ[R] ℬ) (hf : Function.Surjective f)
    {p : ι} (hp : 𝒜 p = ⊥) : ℬ p = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  obtain ⟨a, rfl⟩ := hf x
  have ha := (Submodule.eq_bot_iff _).mp hp _ (DirectSum.decompose 𝒜 a p).property
  rw [← DirectSum.decompose_of_mem_same ℬ hx, ← map_directSumDecompose 𝒜, ha, map_zero]

end AddMonoid

variable [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- A graded algebra map between `ℤ`-graded algebras commutes with the Koszul twist
`a ↦ (-1) ^ (q * |a|) a` of every parameter `q`, since it has degree zero. -/
theorem map_koszulTwist (φ : 𝒜 →ₐᵍ[R] ℬ) (q : ℤ) (a : A) :
    φ ((TauCeti.InternalGrading.ofDecomposition 𝒜).koszulTwist q a) =
      (TauCeti.InternalGrading.ofDecomposition ℬ).koszulTwist q (φ a) := by
  have hφ : LinearMap.IsHomogeneous φ.toAlgHom.toLinearMap
      (TauCeti.InternalGrading.ofDecomposition 𝒜).piece
      (TauCeti.InternalGrading.ofDecomposition ℬ).piece 0 := by
    rw [TauCeti.InternalGrading.ofDecomposition_piece,
      TauCeti.InternalGrading.ofDecomposition_piece]
    exact φ.isHomogeneous_toLinearMap
  have h := hφ.koszulTwist_apply q a
  simp only [mul_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul,
    AlgHom.toLinearMap_apply, coe_toAlgHom] at h
  exact h.symm

end GradedAlgHom
