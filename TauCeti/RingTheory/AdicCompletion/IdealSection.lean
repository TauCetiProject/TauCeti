/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.IdealSection
public import TauCeti.RingTheory.AdicCompletion.Map

/-!
# Completed ideal-multiplication maps after base change

Let `R` be a commutative semiring, `I` an ideal of `R`, `t ∈ I`, `S` a commutative ring with an
`R`-algebra structure, `J` an ideal of `S` and `M` an `S`-module that is an additive group. The maps
`idealMul R S M I : M ⊗[R] I →ₗ[S] M` and `idealSection R S M ht` compose to `algebraMap R S t • id`
in both orders, and `J`-adic completion keeps these identities
(`AdicCompletion.map_comp_map_eq_smul_id`). So if `t` becomes a unit in an
`S`-algebra `K`, then for any `K`-module `N` over `S` the completed `idealMul` becomes a
`K`-linear equivalence
`N ⊗[S] AdicCompletion J (M ⊗[R] I) ≃ₗ[K] N ⊗[S] AdicCompletion J M`
(`AdicCompletion.lTensorMapIdealMulEquivOfIsUnit`), natural in `M`
(`AdicCompletion.lTensorMapIdealMulEquivOfIsUnit_naturality`). It is the case of
`TensorProduct.AlgebraTensorModule.lTensorEquivOfCompEqSmul` for the completed maps.

## References

* [ShortProof]: `grh-lean`,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207>, file
  `grh/src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` (declaration
  `New.Variety.nonempty_completion_wittOfMaxIdeal_iso`); Apache 2.0, Copyright 2026 Anthropic, PBC.
* https://github.com/TauCetiProject/TauCeti/pull/53252 (weiwensangsang): the statements here are
  adapted from it.
-/

public section

open scoped TensorProduct
open TensorProduct AlgebraTensorModule

namespace AdicCompletion

variable (R S K : Type*) [CommSemiring R] [CommRing S] [CommSemiring K]
  [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
  (J : Ideal S) (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
  (N : Type*) [AddCommMonoid N] [Module S N] [Module K N] [IsScalarTower S K N]
  {I : Ideal R} {t : R}

/-- If `t ∈ I` maps to a unit in `K`, then `J`-adic completion followed by `N ⊗[S] -` turns
`idealMul R S M I : M ⊗[R] I →ₗ[S] M` into a `K`-linear equivalence. -/
noncomputable def lTensorMapIdealMulEquivOfIsUnit (ht : t ∈ I) (hu : IsUnit (algebraMap R K t)) :
    N ⊗[S] AdicCompletion J (M ⊗[R] I) ≃ₗ[K] N ⊗[S] AdicCompletion J M :=
  lTensorEquivOfCompEqSmul K N ((map J (idealMul R S M I)).restrictScalars S)
    ((map J (idealSection R S M ht)).restrictScalars S)
    (map_comp_map_eq_smul_id J (idealSection_comp_idealMul R S M ht))
    (map_comp_map_eq_smul_id J (idealMul_comp_idealSection R S M ht))
    (by rwa [← IsScalarTower.algebraMap_apply R S K t])

@[simp]
theorem lTensorMapIdealMulEquivOfIsUnit_toLinearMap (ht : t ∈ I)
    (hu : IsUnit (algebraMap R K t)) :
    (lTensorMapIdealMulEquivOfIsUnit R S K J M N ht hu).toLinearMap =
      lTensor K N ((map J (idealMul R S M I)).restrictScalars S) :=
  lTensorEquivOfCompEqSmul_toLinearMap ..

@[simp]
theorem lTensorMapIdealMulEquivOfIsUnit_apply (ht : t ∈ I) (hu : IsUnit (algebraMap R K t))
    (x : N ⊗[S] AdicCompletion J (M ⊗[R] I)) :
    lTensorMapIdealMulEquivOfIsUnit R S K J M N ht hu x =
      lTensor K N ((map J (idealMul R S M I)).restrictScalars S) x :=
  lTensorEquivOfCompEqSmul_apply ..

@[simp]
theorem lTensorMapIdealMulEquivOfIsUnit_symm_apply (ht : t ∈ I)
    (hu : IsUnit (algebraMap R K t)) (x : N ⊗[S] AdicCompletion J M) :
    (lTensorMapIdealMulEquivOfIsUnit R S K J M N ht hu).symm x =
      (hu.unit⁻¹ : Kˣ) • lTensor K N ((map J (idealSection R S M ht)).restrictScalars S) x := by
  rw [lTensorMapIdealMulEquivOfIsUnit, lTensorEquivOfCompEqSmul_symm_apply]
  -- The two units differ only in the proof that `algebraMap R K t` is a unit.
  congr 1
  exact congrArg Inv.inv (Units.ext (by simp [IsScalarTower.algebraMap_apply R S K t]))

/-- `lTensorMapIdealMulEquivOfIsUnit` is natural in `M`: it commutes with the maps induced by an
`S`-linear map `φ : M₁ →ₗ[S] M₂`. -/
theorem lTensorMapIdealMulEquivOfIsUnit_naturality {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    (ht : t ∈ I) (hu : IsUnit (algebraMap R K t)) (φ : M₁ →ₗ[S] M₂) :
    lTensor K N ((map J φ).restrictScalars S) ∘ₗ
        (lTensorMapIdealMulEquivOfIsUnit R S K J M₁ N ht hu).toLinearMap =
      (lTensorMapIdealMulEquivOfIsUnit R S K J M₂ N ht hu).toLinearMap ∘ₗ
        lTensor K N ((map J (AlgebraTensorModule.map φ (LinearMap.id : I →ₗ[R] I))).restrictScalars
          S) := by
  have hnat : φ ∘ₗ idealMul R S M₁ I =
      idealMul R S M₂ I ∘ₗ AlgebraTensorModule.map φ (LinearMap.id : I →ₗ[R] I) := by
    apply AlgebraTensorModule.ext
    intro m x
    simp [LinearMap.map_smul_of_tower]
  rw [lTensorMapIdealMulEquivOfIsUnit_toLinearMap, lTensorMapIdealMulEquivOfIsUnit_toLinearMap,
    ← lTensor_comp, ← lTensor_comp]
  congr 1
  exact LinearMap.ext fun x ↦ LinearMap.congr_fun (map_comp_eq_comp_map J hnat) x

end AdicCompletion
