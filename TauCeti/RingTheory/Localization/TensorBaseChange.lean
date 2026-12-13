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

## Main results

* `TauCeti.IsLocalization.bijective_lTensor_lTensor_toAlgHom`: `S ⊗[R] (N ⊗[R] B) →ₗ[R]
  S ⊗[R] (N ⊗[R] T)` is bijective.
* `TauCeti.IsLocalization.lTensorTensorLocalizationEquiv`: the resulting `R`-linear equivalence
  `S ⊗[R] (N ⊗[R] B) ≃ₗ[R] S ⊗[R] (N ⊗[R] T)`, together with the `@[simp]` evaluation lemma
  `lTensorTensorLocalizationEquiv_tmul`.
* `TauCeti.IsLocalization.Away.bijective_lTensor_lTensor_toAlgHom`: specialization to
  `Localization.Away a` and `Localization.Away (algebraMap R B a)`.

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

end
