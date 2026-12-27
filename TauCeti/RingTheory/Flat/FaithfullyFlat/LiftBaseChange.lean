/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Generation of a base change, tested over a faithfully flat algebra

Let `R → B → S` be maps of commutative rings such that `S` is faithfully flat over `B`, and let
`s : M → P` be an `R`-linear map to a `B`-module. If the image of `s` generates `S ⊗[B] P` over `S`,
then it generates `P` over `B`.

## Main statements

* `LinearMap.surjective_liftBaseChange_of_faithfullyFlat`: this statement, for the linear map
  `B ⊗[R] M → P` that extends `s`.
* `LinearMap.surjective_liftBaseChange_of_faithfullyFlat_rTensor`: the case `P = B ⊗[R] N`, where
  `S ⊗[B] P` is written as `S ⊗[R] N`.
-/

public section

open TensorProduct

namespace LinearMap

variable {R B S M N P : Type*} [CommRing R] [CommRing B] [CommRing S] [Algebra R B] [Algebra R S]
  [Algebra B S] [IsScalarTower R B S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [Module B P] [IsScalarTower R B P]

/-- Let `S` be faithfully flat over `B`. If the image of `s : M → P` spans `S ⊗[B] P`
over `S`, then it spans `P` over `B`. -/
theorem surjective_liftBaseChange_of_faithfullyFlat [Module.FaithfullyFlat B S]
    (s : M →ₗ[R] P)
    (h : Function.Surjective (LinearMap.liftBaseChange S
      ((TensorProduct.mk B S P 1).restrictScalars R ∘ₗ s))) :
    Function.Surjective (LinearMap.liftBaseChange B s) := by
  rw [← Module.FaithfullyFlat.lTensor_surjective_iff_surjective B S]
  let eM := AlgebraTensorModule.cancelBaseChange R B S S M
  have key (z : S ⊗[B] (B ⊗[R] M)) : (LinearMap.liftBaseChange B s).lTensor S z =
      LinearMap.liftBaseChange S ((TensorProduct.mk B S P 1).restrictScalars R ∘ₗ s) (eM z) := by
    induction z with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c y =>
      induction y with
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul b m =>
        rw [LinearMap.lTensor_tmul, LinearMap.liftBaseChange_tmul,
          AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.liftBaseChange_tmul,
          LinearMap.comp_apply, LinearMap.restrictScalars_apply, TensorProduct.mk_apply,
          ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  intro y
  obtain ⟨z, hz⟩ := h y
  exact ⟨eM.symm z, by rw [key, eM.apply_symm_apply, hz]⟩

/-- Let `S` be faithfully flat over `B`. If the image of `s : M → B ⊗ N` spans `S ⊗ N`
over `S`, then it spans `B ⊗ N` over `B`. -/
theorem surjective_liftBaseChange_of_faithfullyFlat_rTensor [Module.FaithfullyFlat B S]
    (s : M →ₗ[R] B ⊗[R] N)
    (h : Function.Surjective (LinearMap.liftBaseChange S
      ((IsScalarTower.toAlgHom R B S).toLinearMap.rTensor N ∘ₗ s))) :
    Function.Surjective (LinearMap.liftBaseChange B s) := by
  refine surjective_liftBaseChange_of_faithfullyFlat (S := S) s fun y ↦ ?_
  let e := AlgebraTensorModule.cancelBaseChange R B S S N
  have he : e.toLinearMap ∘ₗ LinearMap.liftBaseChange S
        ((TensorProduct.mk B S (B ⊗[R] N) 1).restrictScalars R ∘ₗ s) =
      LinearMap.liftBaseChange S ((IsScalarTower.toAlgHom R B S).toLinearMap.rTensor N ∘ₗ s) := by
    refine AlgebraTensorModule.ext fun c m ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.liftBaseChange_tmul,
      LinearMap.restrictScalars_apply, TensorProduct.mk_apply, map_smul, e,
      AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor, one_smul]
  obtain ⟨z, hz⟩ := h (e y)
  exact ⟨z, e.injective ((LinearMap.congr_fun he z).trans hz)⟩

end LinearMap
