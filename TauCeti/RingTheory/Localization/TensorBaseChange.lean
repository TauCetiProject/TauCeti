/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Base change of `N ⊗[R] B → N ⊗[R] T` along a localization of `R`

For a commutative ring `R`, an `R`-algebra `B`, an `R`-module `N`, and a submonoid
`M : Submonoid R`, if `S` is a localization of `R` at `M` and `T` is a localization of `B` at
`Algebra.algebraMapSubmonoid B M`, then the `R`-linear map `N ⊗[R] B →ₗ[R] N ⊗[R] T` induced by
`algebraMap B T` becomes bijective after base change to `S`.

If `S` is any `R`-algebra in which `r : R` is a unit, and `B = A[1/r]` for an `R`-algebra `A`, then
`S ⊗[R] A → S ⊗[R] B` is an isomorphism of `S`-algebras.

## Main results

* `TauCeti.IsLocalization.bijective_lTensor_lTensor_toAlgHom`: `S ⊗[R] (N ⊗[R] B) →ₗ[R]
  S ⊗[R] (N ⊗[R] T)` is bijective.
* `TauCeti.IsLocalization.lTensorTensorLocalizationEquiv`: the resulting `R`-linear equivalence
  `S ⊗[R] (N ⊗[R] B) ≃ₗ[R] S ⊗[R] (N ⊗[R] T)`, together with the `@[simp]` evaluation lemma
  `lTensorTensorLocalizationEquiv_tmul`.
* `TauCeti.IsLocalization.Away.bijective_lTensor_lTensor_toAlgHom`: specialization to
  `Localization.Away a` and `Localization.Away (algebraMap R B a)`.
* `IsLocalization.Away.tensorProductEquivOfIsUnit`: the isomorphism `S ⊗[R] A[1/r] ≃ S ⊗[R] A` for
  `r : R` invertible in `S`. It is natural in `A`:
  `IsLocalization.Away.tensorProductEquivOfIsUnit_symm_comp_lTensor`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/Cohomology/Hodge/DepthVanishing.lean`
(`bijective_lTensor_lTensor_toAlgHom_away`).
-/

public section

namespace TauCeti.IsLocalization

open TensorProduct LinearMap

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
  (N : Type*) [AddCommGroup N] [Module R N]

/-- The map `N ⊗[R] B → N ⊗[R] T`, induced by localizing `B` at
`Algebra.algebraMapSubmonoid B M`, becomes bijective after tensoring on the left with a
localization `S` of `R` at `M`. -/
theorem bijective_lTensor_lTensor_toAlgHom (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S]
    (T : Type*) [CommRing T] [Algebra B T] [Algebra R T] [IsScalarTower R B T]
    [IsLocalization (Algebra.algebraMapSubmonoid B M) T] :
    Function.Bijective
      (((IsScalarTower.toAlgHom R B T).toLinearMap.lTensor N).lTensor S) := by
  let g : B →ₗ[R] T := (IsScalarTower.toAlgHom R B T).toLinearMap
  let F : N ⊗[R] B →ₗ[R] S ⊗[R] (N ⊗[R] T) :=
    (TensorProduct.assoc R S N T).toLinearMap ∘ₗ
      TensorProduct.map (TensorProduct.mk R S N 1) g
  have h_eq : (F.liftBaseChange S).restrictScalars R = (g.lTensor N).lTensor S := by
    ext s n b
    simp [F, smul_tmul']
  rw [← h_eq, LinearMap.coe_restrictScalars]
  exact IsLocalizedModule.isBaseChange M S F

/-- The `R`-linear equivalence `S ⊗[R] (N ⊗[R] B) ≃ₗ[R] S ⊗[R] (N ⊗[R] T)` obtained by base
changing `N ⊗[R] B → N ⊗[R] T` along the localization `R → S`. -/
noncomputable def lTensorTensorLocalizationEquiv (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S]
    (T : Type*) [CommRing T] [Algebra B T] [Algebra R T] [IsScalarTower R B T]
    [IsLocalization (Algebra.algebraMapSubmonoid B M) T] :
    S ⊗[R] (N ⊗[R] B) ≃ₗ[R] S ⊗[R] (N ⊗[R] T) :=
  LinearEquiv.ofBijective (((IsScalarTower.toAlgHom R B T).toLinearMap.lTensor N).lTensor S)
    (bijective_lTensor_lTensor_toAlgHom N M S T)

@[simp]
theorem lTensorTensorLocalizationEquiv_tmul (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S]
    (T : Type*) [CommRing T] [Algebra B T] [Algebra R T] [IsScalarTower R B T]
    [IsLocalization (Algebra.algebraMapSubmonoid B M) T] (s : S) (n : N) (b : B) :
    lTensorTensorLocalizationEquiv N M S T (s ⊗ₜ[R] (n ⊗ₜ[R] b)) =
      s ⊗ₜ[R] (n ⊗ₜ[R] algebraMap B T b) := by
  rfl

/-- Specialization of `bijective_lTensor_lTensor_toAlgHom` to `Localization.Away a` and
`Localization.Away (algebraMap R B a)`. -/
theorem Away.bijective_lTensor_lTensor_toAlgHom (a : R) :
    Function.Bijective
      (((IsScalarTower.toAlgHom R B
          (Localization.Away (algebraMap R B a))).toLinearMap.lTensor N).lTensor
        (Localization.Away a)) := by
  have : IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers a))
      (Localization.Away (algebraMap R B a)) := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    infer_instance
  exact TauCeti.IsLocalization.bijective_lTensor_lTensor_toAlgHom N (Submonoid.powers a)
    (Localization.Away a) (Localization.Away (algebraMap R B a))

end TauCeti.IsLocalization

namespace IsLocalization.Away

open TensorProduct

variable {R : Type*} [CommSemiring R] (S A : Type*) [CommSemiring S] [CommSemiring A] [Algebra R S]
  [Algebra R A] {r : R} (hr : IsUnit (algebraMap R S r)) (B : Type*) [CommSemiring B] [Algebra R B]
  [Algebra A B] [IsScalarTower R A B] [IsLocalization.Away (algebraMap R A r) B]

/-- Let `S` and `A` be `R`-algebras, and let `B = A[1/r]` for an element `r` of `R` that is a unit
in `S`. Then `S ⊗[R] B ≃ S ⊗[R] A`: inverting `r` in `A` does not change the base change to `S`. -/
noncomputable def tensorProductEquivOfIsUnit : S ⊗[R] B ≃ₐ[S] S ⊗[R] A :=
  have hu : IsUnit ((1 : S) ⊗ₜ[R] algebraMap R A r) := by
    rw [← Algebra.TensorProduct.includeRight_apply, AlgHom.commutes,
      IsScalarTower.algebraMap_apply R S (S ⊗[R] A)]
    exact hr.map _
  (tensorProductEquivTMulRight R S (algebraMap R A r) B).trans
    ((IsLocalization.atUnit (S ⊗[R] A) (Localization.Away ((1 : S) ⊗ₜ[R] algebraMap R A r)) _
      hu).restrictScalars S).symm

/-- The isomorphism `S ⊗[R] A ≃ S ⊗[R] B` is induced by `A → B`. -/
@[simp]
theorem tensorProductEquivOfIsUnit_symm_tmul (s : S) (a : A) :
    (tensorProductEquivOfIsUnit S A hr B).symm (s ⊗ₜ[R] a) = s ⊗ₜ[R] algebraMap A B a := by
  rw [AlgEquiv.symm_apply_eq]
  simp [tensorProductEquivOfIsUnit]

/-- The isomorphism `S ⊗[R] B ≃ S ⊗[R] A` is the identity on elements coming from `A`. -/
@[simp]
theorem tensorProductEquivOfIsUnit_tmul_algebraMap (s : S) (a : A) :
    tensorProductEquivOfIsUnit S A hr B (s ⊗ₜ[R] algebraMap A B a) = s ⊗ₜ[R] a := by
  rw [← tensorProductEquivOfIsUnit_symm_tmul S A hr, AlgEquiv.apply_symm_apply]

/-- If `r : R` is a unit in `S` and `B = A[1/r]`, then a homomorphism `f : C → A` and its
composition with `A → B` have the same base change to `S`, up to the isomorphism
`S ⊗[R] A ≃ S ⊗[R] B`. -/
theorem tensorProductEquivOfIsUnit_symm_comp_lTensor {C : Type*} [Semiring C] [Algebra R C]
    (f : C →ₐ[R] A) :
    ((tensorProductEquivOfIsUnit S A hr B).symm : S ⊗[R] A →ₐ[S] S ⊗[R] B).comp
        (Algebra.TensorProduct.lTensor S f) =
      Algebra.TensorProduct.lTensor S ((IsScalarTower.toAlgHom R A B).comp f) := by
  ext
  simp

end IsLocalization.Away

end
