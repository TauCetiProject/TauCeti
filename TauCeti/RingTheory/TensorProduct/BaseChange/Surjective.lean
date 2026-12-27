/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Ideal.Maps
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Base change along a surjection of rings

Let `A → B` be a surjection of commutative rings with kernel `J`. An `A`-linear map `φ : M → N` into
a `B`-module exhibits `N` as the base change of `M` if and only if it is surjective with kernel
`J • M`. For `B = A ⧸ J` this is `IsBaseChange.quotient_iff`, to which the general case is reduced
by the isomorphism `A ⧸ J ≃ B`.

## Main results

* `IsBaseChange.iff_of_algebraMap_surjective`: the characterization of base change maps along a
  surjection.
-/

public section

open TensorProduct

namespace IsBaseChange

variable {A B M N : Type*} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] {φ : M →ₗ[A] N}

/-- A map exhibits scalar change along a surjection of rings `A → B` with kernel `J` exactly when it
is surjective and its kernel is `J • M`. -/
theorem iff_of_algebraMap_surjective (hB : Function.Surjective (algebraMap A B)) :
    IsBaseChange B φ ↔ Function.Surjective φ ∧
      LinearMap.ker φ = RingHom.ker (algebraMap A B) • (⊤ : Submodule A M) := by
  let J := RingHom.ker (algebraMap A B)
  let e : (A ⧸ J) ≃ₐ[A] B := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A B) hB
  let := Module.compHom N (e : A ⧸ J →+* B)
  have hsmul (x : A ⧸ J) (n : N) : x • n = e x • n := rfl
  have : IsScalarTower A (A ⧸ J) N := .of_algebraMap_smul fun a n ↦ by
    rw [hsmul, e.commutes, algebraMap_smul]
  refine Iff.trans ?_ (IsBaseChange.quotient_iff J φ)
  have key : ⇑(φ.liftBaseChange (A ⧸ J)) =
      φ.liftBaseChange B ∘ TensorProduct.congr e.toLinearEquiv (.refl A M) := by
    funext t
    induction t with
    | tmul x m => simp [hsmul]
    | add x y hx hy => simp only [map_add, hx, hy, Function.comp_apply]
  rw [iff_liftBaseChange_bijective, iff_liftBaseChange_bijective, key,
    Function.Bijective.of_comp_iff _ (LinearEquiv.bijective _)]

end IsBaseChange
