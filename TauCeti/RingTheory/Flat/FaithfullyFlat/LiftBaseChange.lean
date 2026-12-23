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
`s : M → B ⊗[R] N` be an `R`-linear map. If the image of `s` generates `S ⊗[R] N` over `S`, then it
generates `B ⊗[R] N` over `B`.

## Main statements

* `LinearMap.surjective_liftBaseChange_of_faithfullyFlat`: this statement, for the linear map
  `B ⊗[R] M → B ⊗[R] N` that extends `s`.
-/

public section

open TensorProduct

namespace LinearMap

variable {R B S M N : Type*} [CommRing R] [CommRing B] [CommRing S] [Algebra R B] [Algebra R S]
  [Algebra B S] [IsScalarTower R B S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Let `S` be faithfully flat over `B`. If the image of `s : M → B ⊗ N` spans `S ⊗ N`
over `S`, then it spans `B ⊗ N` over `B`. -/
theorem surjective_liftBaseChange_of_faithfullyFlat [Module.FaithfullyFlat B S]
    (s : M →ₗ[R] B ⊗[R] N)
    (h : Function.Surjective (LinearMap.liftBaseChange S
      ((IsScalarTower.toAlgHom R B S).toLinearMap.rTensor N ∘ₗ s))) :
    Function.Surjective (LinearMap.liftBaseChange B s) := by
  rw [← Module.FaithfullyFlat.lTensor_surjective_iff_surjective B S]
  let eM := AlgebraTensorModule.cancelBaseChange R B S S M
  let eN := AlgebraTensorModule.cancelBaseChange R B S S N
  have key (z : S ⊗[B] (B ⊗[R] M)) : eN ((LinearMap.liftBaseChange B s).lTensor S z) =
      LinearMap.liftBaseChange S ((IsScalarTower.toAlgHom R B S).toLinearMap.rTensor N ∘ₗ s)
        (eM z) := by
    induction z with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c y =>
      induction y with
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul b m =>
        rw [LinearMap.lTensor_tmul, LinearMap.liftBaseChange_tmul, ← smul_tmul,
          AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor (b • c) (s m),
          AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.liftBaseChange_tmul,
          LinearMap.comp_apply]
  intro y
  obtain ⟨z, hz⟩ := h (eN y)
  exact ⟨eM.symm z, eN.injective (by rw [key, eM.apply_symm_apply, hz])⟩

end LinearMap
