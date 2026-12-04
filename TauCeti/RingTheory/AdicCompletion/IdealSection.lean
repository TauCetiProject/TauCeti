/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import TauCeti.LinearAlgebra.TensorProduct.IdealSection

/-!
# Adic completions of ideal-multiplication maps and scalar-unit equivalences

For a commutative ring S, an ideal J of S, and S-linear maps  : M →ₗ[S] M' and
g : M' →ₗ[S] M with g ∘ₗ f = s • id and  ∘ₗ g = s • id, the induced maps on J-adic
completions satisfy the same identities (AdicCompletion.map_comp_eq_smul_id). After tensoring
with any K-module N over S for an S-algebra K in which lgebraMap S K s is a unit,
this yields a K-linear equivalence N ⊗[S] AdicCompletion J M ≃ₗ[K] N ⊗[S] AdicCompletion J M'
(AdicCompletion.lTensorMapEquivOfCompEqSmul). Specializing to idealMul R S M I and
idealSection R S M ht for 	 ∈ I gives a natural K-linear equivalence
N ⊗[S] AdicCompletion J (M ⊗[R] I) ≃ₗ[K] N ⊗[S] AdicCompletion J M
(AdicCompletion.lTensorMapIdealMulEquivOfIsUnit).

## References

* [ShortProof]: grh-lean,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207>, file
  src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean (declaration
  New.Variety.nonempty_completion_wittOfMaxIdeal_iso); Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

open scoped TensorProduct
open TensorProduct AlgebraTensorModule

namespace AdicCompletion

section ScalarIsogeny

variable {S K : Type*} [CommRing S] [CommSemiring K] [Algebra S K] (J : Ideal S)
  {M M' : Type*} [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M']
  (N : Type*) [AddCommMonoid N] [Module S N] [Module K N] [IsScalarTower S K N]
  {f : M →ₗ[S] M'} {g : M' →ₗ[S] M} {s : S}

/-- If g ∘ₗ f = s • id on S-modules, their J-adic completions satisfy the same identity. -/
theorem map_comp_eq_smul_id (hgf : g ∘ₗ f = s • LinearMap.id) :
    (AdicCompletion.map J g).restrictScalars S ∘ₗ (AdicCompletion.map J f).restrictScalars S =
      s • LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  have hcomp : AdicCompletion.map J g ∘ₗ AdicCompletion.map J f =
      AdicCompletion.map J (s • LinearMap.id) := by rw [AdicCompletion.map_comp, hgf]
  simpa [_root_.map_smul, AdicCompletion.map_id] using LinearMap.congr_fun hcomp x

/-- If g ∘ₗ f = s • id, after J-adic completion and N ⊗[S] - the induced K-linear maps
compose to scalar multiplication by lgebraMap S K s. -/
theorem lTensor_map_comp_eq_smul_id (hgf : g ∘ₗ f = s • LinearMap.id) :
    lTensor K N ((AdicCompletion.map J g).restrictScalars S) ∘ₗ
        lTensor K N ((AdicCompletion.map J f).restrictScalars S) =
      algebraMap S K s • LinearMap.id := by
  apply AlgebraTensorModule.ext; intro n x
  have hcomp := LinearMap.congr_fun (map_comp_eq_smul_id J hgf) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hcomp ⊢
  rw [lTensor_tmul, lTensor_tmul, hcomp, TensorProduct.tmul_smul, ← algebraMap_smul K s]

/-- If g ∘ₗ f = s • id and  ∘ₗ g = s • id and lgebraMap S K s is a unit in K, then
J-adic completion followed by N ⊗[S] - turns  into a K-linear equivalence. -/
noncomputable def lTensorMapEquivOfCompEqSmul (hgf : g ∘ₗ f = s • LinearMap.id)
    (hfg : f ∘ₗ g = s • LinearMap.id) (hu : IsUnit (algebraMap S K s)) :
    N ⊗[S] AdicCompletion J M ≃ₗ[K] N ⊗[S] AdicCompletion J M' :=
  LinearEquiv.ofLinearMap (lTensor K N ((AdicCompletion.map J f).restrictScalars S))
    ((hu.unit⁻¹ : Kˣ) • lTensor K N ((AdicCompletion.map J g).restrictScalars S))
    (by rw [LinearMap.comp_smul, lTensor_map_comp_eq_smul_id J N hfg, ← smul_assoc,
          Units.smul_def, smul_eq_mul, IsUnit.val_inv_mul, one_smul])
    (by rw [LinearMap.smul_comp, lTensor_map_comp_eq_smul_id J N hgf, ← smul_assoc,
          Units.smul_def, smul_eq_mul, IsUnit.val_inv_mul, one_smul])

@[simp] theorem lTensorMapEquivOfCompEqSmul_toLinearMap (hgf : g ∘ₗ f = s • LinearMap.id)
    (hfg : f ∘ₗ g = s • LinearMap.id) (hu : IsUnit (algebraMap S K s)) :
    (lTensorMapEquivOfCompEqSmul J N hgf hfg hu).toLinearMap =
      lTensor K N ((AdicCompletion.map J f).restrictScalars S) := by
  simp [lTensorMapEquivOfCompEqSmul]

@[simp] theorem lTensorMapEquivOfCompEqSmul_apply (hgf : g ∘ₗ f = s • LinearMap.id)
    (hfg : f ∘ₗ g = s • LinearMap.id) (hu : IsUnit (algebraMap S K s))
    (x : N ⊗[S] AdicCompletion J M) :
    lTensorMapEquivOfCompEqSmul J N hgf hfg hu x =
      lTensor K N ((AdicCompletion.map J f).restrictScalars S) x := by
  simp [lTensorMapEquivOfCompEqSmul]

@[simp] theorem lTensorMapEquivOfCompEqSmul_symm_apply (hgf : g ∘ₗ f = s • LinearMap.id)
    (hfg : f ∘ₗ g = s • LinearMap.id) (hu : IsUnit (algebraMap S K s))
    (x : N ⊗[S] AdicCompletion J M') :
    (lTensorMapEquivOfCompEqSmul J N hgf hfg hu).symm x =
      (hu.unit⁻¹ : Kˣ) • lTensor K N ((AdicCompletion.map J g).restrictScalars S) x := by
  simp [lTensorMapEquivOfCompEqSmul]

end ScalarIsogeny

section IdealSection

variable (R S K : Type*) [CommSemiring R] [CommRing S] [CommSemiring K]
  [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
  (J : Ideal S) (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
  (N : Type*) [AddCommMonoid N] [Module S N] [Module K N] [IsScalarTower S K N]
  {I : Ideal R} {t : R}

/-- If 	 ∈ I maps to a unit in K, then J-adic completion followed by N ⊗[S] - turns
idealMul R S M I : M ⊗[R] I →ₗ[S] M into a K-linear equivalence. -/
noncomputable def lTensorMapIdealMulEquivOfIsUnit (ht : t ∈ I) (hu : IsUnit (algebraMap R K t)) :
    N ⊗[S] AdicCompletion J (M ⊗[R] I) ≃ₗ[K] N ⊗[S] AdicCompletion J M :=
  lTensorMapEquivOfCompEqSmul J N (idealSection_comp_idealMul R S M ht)
    (idealMul_comp_idealSection R S M ht) (by rwa [← IsScalarTower.algebraMap_apply R S K t])

@[simp] theorem lTensorMapIdealMulEquivOfIsUnit_toLinearMap (ht : t ∈ I)
    (hu : IsUnit (algebraMap R K t)) :
    (lTensorMapIdealMulEquivOfIsUnit R S K J M N ht hu).toLinearMap =
      lTensor K N ((AdicCompletion.map J (idealMul R S M I)).restrictScalars S) := by
  simp [lTensorMapIdealMulEquivOfIsUnit]

@[simp] theorem lTensorMapIdealMulEquivOfIsUnit_apply (ht : t ∈ I) (hu : IsUnit (algebraMap R K t))
    (x : N ⊗[S] AdicCompletion J (M ⊗[R] I)) :
    lTensorMapIdealMulEquivOfIsUnit R S K J M N ht hu x =
      lTensor K N ((AdicCompletion.map J (idealMul R S M I)).restrictScalars S) x := by
  simp [lTensorMapIdealMulEquivOfIsUnit]

@[simp] theorem lTensorMapIdealMulEquivOfIsUnit_symm_apply (ht : t ∈ I)
    (hu : IsUnit (algebraMap R K t)) (x : N ⊗[S] AdicCompletion J M) :
    (lTensorMapIdealMulEquivOfIsUnit R S K J M N ht hu).symm x =
      (hu.unit⁻¹ : Kˣ) •
        lTensor K N ((AdicCompletion.map J (idealSection R S M ht)).restrictScalars S) x := by
  simp [lTensorMapIdealMulEquivOfIsUnit, IsScalarTower.algebraMap_apply R S K t]

/-- Naturality of lTensorMapIdealMulEquivOfIsUnit with respect to an S-linear map φ. -/
theorem lTensorMapIdealMulEquivOfIsUnit_naturality {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    (ht : t ∈ I) (hu : IsUnit (algebraMap R K t)) (φ : M₁ →ₗ[S] M₂) :
    lTensor K N ((AdicCompletion.map J φ).restrictScalars S) ∘ₗ
        (lTensorMapIdealMulEquivOfIsUnit R S K J M₁ N ht hu).toLinearMap =
      (lTensorMapIdealMulEquivOfIsUnit R S K J M₂ N ht hu).toLinearMap ∘ₗ
        lTensor K N ((AdicCompletion.map J
          (AlgebraTensorModule.map φ (LinearMap.id : I →ₗ[R] I))).restrictScalars S) := by
  have hnat : φ ∘ₗ idealMul R S M₁ I =
      idealMul R S M₂ I ∘ₗ AlgebraTensorModule.map φ (LinearMap.id : I →ₗ[R] I) := by
    apply AlgebraTensorModule.ext; intro m x; simp [LinearMap.map_smul_of_tower]
  apply AlgebraTensorModule.ext; intro n y
  simp only [lTensorMapIdealMulEquivOfIsUnit_toLinearMap, LinearMap.comp_apply, lTensor_tmul]
  congr 1
  have hmap : AdicCompletion.map J φ ∘ₗ AdicCompletion.map J (idealMul R S M₁ I) =
      AdicCompletion.map J (idealMul R S M₂ I) ∘ₗ
        AdicCompletion.map J (AlgebraTensorModule.map φ (LinearMap.id : I →ₗ[R] I)) := by
    rw [AdicCompletion.map_comp, AdicCompletion.map_comp, hnat]
  exact LinearMap.congr_fun hmap y

end IdealSection

end AdicCompletion
