/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Extension.Cotangent.BaseChange

/-!
# Flat base change of the naive cotangent complex

Mathlib's `Algebra.tensorH1CotangentOfFlat` is the flat base change of `H¹` of the naive cotangent
complex for the tensor product `T ⊗[R] A`. This file has the statement for any pushout `B` of `T`
and `A` over `R`, as a property of the canonical map.

## Main results

* `Algebra.H1Cotangent.liftBaseChange_map_bijective_of_isPushout`: `B ⊗[A] H¹(L_{A/R})` is
  `H¹(L_{B/T})`.
-/

public section

open TensorProduct

namespace Algebra

variable (R T A B : Type*) [CommRing R] [CommRing T] [CommRing A] [CommRing B] [Algebra R T]
  [Algebra R A] [Algebra R B] [Algebra T B] [Algebra A B] [IsScalarTower R T B]
  [IsScalarTower R A B] [Algebra.IsPushout R T A B] [Module.Flat R T]

/-- **Flat base change of `H¹` of the naive cotangent complex.** If `R → T` is flat and
`B = T ⊗[R] A`, then the map `B ⊗[A] H¹(L_{A/R}) ⟶ H¹(L_{B/T})` is bijective. -/
theorem H1Cotangent.liftBaseChange_map_bijective_of_isPushout :
    Function.Bijective ((H1Cotangent.map R T A B).liftBaseChange B) := by
  let := TensorProduct.rightAlgebra (R := R) (A := T) (B := A)
  let e : (T ⊗[R] A) ≃ₐ[T] B := IsPushout.equiv R T A B
  let E := (IsPushout.cancelBaseChange R T A B (H1Cotangent R A)) ≪≫ₗ
    tensorH1CotangentOfFlat R A T ≪≫ₗ H1Cotangent.mapEquiv T (T ⊗[R] A) B e
  have h : ⇑((H1Cotangent.map R T A B).liftBaseChange B) = E := by
    suffices ((H1Cotangent.map R T A B).liftBaseChange B).restrictScalars T ∘ₗ
        (IsPushout.cancelBaseChange R T A B (H1Cotangent R A)).symm.toLinearMap =
        (tensorH1CotangentOfFlat R A T ≪≫ₗ
          H1Cotangent.mapEquiv T (T ⊗[R] A) B e).toLinearMap by
      funext x
      simpa [E] using congr($this (IsPushout.cancelBaseChange R T A B (H1Cotangent R A) x))
    refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring ?_)
    refine LinearMap.ext fun m ↦ ?_
    -- Both sides are now maps on `H¹` induced by maps of presentations over the same `A ⟶ B`.
    let := e.toRingHom.toAlgebra
    have : IsScalarTower T (T ⊗[R] A) B := .of_algebraMap_eq' e.toAlgHom.comp_algebraMap.symm
    have : IsScalarTower A (T ⊗[R] A) B := .of_algebraMap_eq fun a ↦ by
      rw [TensorProduct.right_algebraMap_apply, RingHom.algebraMap_toAlgebra]
      simp [e, IsPushout.equiv_tmul]
    suffices H1Cotangent.map R T A B m =
        H1Cotangent.map T T (T ⊗[R] A) B (H1Cotangent.map R T A (T ⊗[R] A) m) by
      simpa [tensorH1CotangentOfFlat_tmul]
    rw [H1Cotangent.map, H1Cotangent.map, H1Cotangent.map,
      ← Extension.H1Cotangent.map_comp_apply, Extension.H1Cotangent.map_eq]
  rw [h]
  exact E.bijective

end Algebra
