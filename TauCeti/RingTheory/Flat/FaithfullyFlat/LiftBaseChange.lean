/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Generation of a base change, tested over a faithfully flat algebra

Let `R → B → S` be maps of commutative rings such that `S` is faithfully flat over `B`, and let
`s : M → B ⊗[R] N` be an `R`-linear map. If the image of `s` generates `S ⊗[R] N` over `S`, then it
generates `B ⊗[R] N` over `B`.

## Main statements

* `TauCeti.surjective_liftBaseChange_of_faithfullyFlat`: this statement, for the linear map
  `B ⊗[R] M → B ⊗[R] N` that extends `s`.
-/

public section

open TensorProduct

namespace TauCeti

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
  let eM := AlgebraTensorModule.cancelBaseChange R B B S M
  let eN := AlgebraTensorModule.cancelBaseChange R B B S N
  have key (z : S ⊗[B] (B ⊗[R] M)) : eN ((LinearMap.liftBaseChange B s).lTensor S z) =
      LinearMap.liftBaseChange S ((IsScalarTower.toAlgHom R B S).toLinearMap.rTensor N ∘ₗ s)
        (eM z) := by
    induction z with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c y =>
      induction y with
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul b m =>
        have h' (t : B ⊗[R] N) : eN (c ⊗ₜ[B] (b • t)) =
            (b • c) • (IsScalarTower.toAlgHom R B S).toLinearMap.rTensor N t := by
          induction t with
          | add x y hx hy => simp only [smul_add, tmul_add, map_add, hx, hy]
          | tmul b' n =>
            simp [eN, smul_tmul', Algebra.smul_def, mul_comm, mul_left_comm]
        simpa [eM] using h' (s m)
  intro y
  obtain ⟨z, hz⟩ := h (eN y)
  exact ⟨eM.symm z, eN.injective (by rw [key, eM.apply_symm_apply, hz])⟩

end TauCeti
