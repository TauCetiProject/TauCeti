/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Extension.Cotangent.BaseChange
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LocalRing.Module

/-!
# Descent of smoothness at a prime along flat base change

Let `A` be an `R`-algebra essentially of finite type, `R → T` flat and `B = T ⊗[R] A`. If `B` is
smooth over `T` at a prime `q`, then `A` is smooth over `R` at the prime of `A` under `q`.

Mathlib's `Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat` is the global statement, for a
faithfully flat `T`. At a prime flatness is enough, because `A_p ⟶ B_q` is faithfully flat. The
modules `H¹(L_{A/R})` and `Ω[A⁄R]` commute with the base change, so that the first vanishes at `p`
and the second is flat at `p`.

## Main results

* `Algebra.H1Cotangent.bijective_liftBaseChange_map_of_isPushout`: `B ⊗[A] H¹(L_{A/R})` is
  `H¹(L_{B/T})`.
* `Algebra.IsSmoothAt.of_isPushout`: descent of smoothness at a prime.
-/

public section

open TensorProduct

namespace Algebra

variable (R T A B : Type*) [CommRing R] [CommRing T] [CommRing A] [CommRing B] [Algebra R T]
  [Algebra R A] [Algebra R B] [Algebra T B] [Algebra A B] [IsScalarTower R T B]
  [IsScalarTower R A B] [Algebra.IsPushout R T A B] [Module.Flat R T]

/-- **Flat base change of `H¹` of the naive cotangent complex.** If `R → T` is flat and
`B = T ⊗[R] A`, then the map `B ⊗[A] H¹(L_{A/R}) ⟶ H¹(L_{B/T})` is bijective. -/
theorem H1Cotangent.bijective_liftBaseChange_map_of_isPushout :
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
      change _ = e (1 ⊗ₜ a)
      simp [e, IsPushout.equiv_tmul]
    suffices H1Cotangent.map R T A B m =
        H1Cotangent.map T T (T ⊗[R] A) B (H1Cotangent.map R T A (T ⊗[R] A) m) by
      simpa [tensorH1CotangentOfFlat_tmul]
    rw [H1Cotangent.map, H1Cotangent.map, H1Cotangent.map,
      ← Extension.H1Cotangent.map_comp_apply, Extension.H1Cotangent.map_eq]
  rw [h]
  exact E.bijective

variable {A B}

/-- **Smoothness at a prime descends along flat base change.** Let `A` be an `R`-algebra
essentially of finite type, `R → T` flat and `B = T ⊗[R] A`. If `B` is smooth over `T` at a prime
`q`, then `A` is smooth over `R` at the prime `p` under `q`. -/
theorem IsSmoothAt.of_isPushout [EssFiniteType R A] (p : Ideal A) [p.IsPrime] (q : Ideal B)
    [q.IsPrime] [q.LiesOver p] [IsSmoothAt T q] : IsSmoothAt R p := by
  let Ap := Localization.AtPrime p
  let Bq := Localization.AtPrime q
  have : Module.Flat A B :=
    have : IsPushout R A T B := .symm inferInstance
    .isBaseChange R A T B IsPushout.out
  let := Localization.AtPrime.algebraOfLiesOver p q
  rw [IsSmoothAt, formallySmooth_iff]
  constructor
  · -- `Bq ⊗ Ω[Ap⁄R]` is `Ω[Bq⁄T]`, so `Ω[Ap⁄R]` is flat.
    let eB : Bq ⊗[B] Ω[B⁄T] ≃ₗ[Bq] Ω[Bq⁄T] :=
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale T B Bq
    let eA : Ap ⊗[A] Ω[A⁄R] ≃ₗ[Ap] Ω[Ap⁄R] :=
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A Ap
    let e : Bq ⊗[Ap] (Ap ⊗[A] Ω[A⁄R]) ≃ₗ[Bq] Ω[Bq⁄T] :=
      AlgebraTensorModule.cancelBaseChange A Ap Bq Bq Ω[A⁄R] ≪≫ₗ
        (AlgebraTensorModule.cancelBaseChange A B Bq Bq Ω[A⁄R]).symm ≪≫ₗ
        AlgebraTensorModule.congr (.refl Bq Bq) (KaehlerDifferential.tensorKaehlerEquiv R T A B)
        ≪≫ₗ eB
    have : Module.Flat Bq (Bq ⊗[Ap] (Ap ⊗[A] Ω[A⁄R])) := .of_linearEquiv e
    have : Module.Flat Ap (Ap ⊗[A] Ω[A⁄R]) := .of_flat_tensorProduct _ _ Bq
    have : Module.Free Ap (Ap ⊗[A] Ω[A⁄R]) := Module.free_of_flat_of_isLocalRing
    exact .of_equiv eA
  · -- `Bq ⊗ H¹(L_{Ap/R})` is `H¹(L_{Bq/T})`, which vanishes.
    let eB : Bq ⊗[B] H1Cotangent T B ≃ₗ[Bq] H1Cotangent T Bq :=
      tensorH1CotangentOfIsLocalization T Bq q.primeCompl
    let eA : Ap ⊗[A] H1Cotangent R A ≃ₗ[Ap] H1Cotangent R Ap :=
      tensorH1CotangentOfIsLocalization R Ap p.primeCompl
    let e : Bq ⊗[Ap] (Ap ⊗[A] H1Cotangent R A) ≃ₗ[Bq] H1Cotangent T Bq :=
      AlgebraTensorModule.cancelBaseChange A Ap Bq Bq (H1Cotangent R A) ≪≫ₗ
        (AlgebraTensorModule.cancelBaseChange A B Bq Bq (H1Cotangent R A)).symm ≪≫ₗ
        AlgebraTensorModule.congr (.refl Bq Bq)
          (.ofBijective _ (H1Cotangent.bijective_liftBaseChange_map_of_isPushout R T A B)) ≪≫ₗ eB
    have : Subsingleton (Bq ⊗[Ap] (Ap ⊗[A] H1Cotangent R A)) := e.subsingleton
    have := Module.FaithfullyFlat.lTensor_reflects_triviality Ap Bq (Ap ⊗[A] H1Cotangent R A)
    exact eA.symm.subsingleton

end Algebra
