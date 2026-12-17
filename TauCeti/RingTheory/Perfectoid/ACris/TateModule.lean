/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Perfectoid.ACris.Basic
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Logarithm.TateModule
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.RingTheory.Perfectoid.AMax.CyclotomicLogarithm
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Regular

/-!
# The rational Tate line in crystalline plus periods

The rationalization of `tateLogarithm` has image the line spanned by the logarithm of
any primitive root system. This describes the periods to invert without choosing a basis.
For injectivity we detect the logarithm in the maximal period ring using
`toBMaxPlus_cyclotomicLogarithm_ne_zero`. Only this test uses the cyclotomic presentation
of the divided-power envelope. The logarithm itself works in any principal presentation.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §2.3.
-/

public noncomputable section

namespace TauCeti.Perfectoid

open scoped ACris TensorProduct
open TauCeti.PreTilt _root_.WittVector

variable (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]
  {ξ η : _root_.WittVector p (PreTilt O p)}
  (hξ : RingHom.ker (fontaineTheta O p) = Ideal.span {ξ})

local notation "T" => TateModule p (Additive Oˣ)

/-- Changing the generator of the Fontaine kernel preserves the integral Tate logarithm. -/
@[simp]
theorem ACris.map_id_tateLogarithm (hη : RingHom.ker (fontaineTheta O p) = Ideal.span {η})
    (x : T) :
    ACris.map p hξ hη (RingHom.id O) (tateLogarithm p hξ x) = tateLogarithm p hη x := by
  obtain ⟨y, rfl⟩ := (tateModuleEquiv O p).surjective x
  rw [tateLogarithm_tateModuleEquiv, tateLogarithm_tateModuleEquiv, ACris.map_def,
    map_logTeichmuller p hξ hη]
  simp only [PreTilt.map_id, RingHom.id_apply]

/-- The rational Tate logarithm into the crystalline plus ring, formed by scalar extension. -/
def rationalTateLogarithm : ℚ_[p] ⊗[ℤ_[p]] T →ₗ[ℚ_[p]] BCrisPlus p ξ :=
  ((IsScalarTower.toAlgHom ℤ_[p] (ACris p ξ) (BCrisPlus p ξ)).toLinearMap.comp
    (tateLogarithm p hξ)).liftBaseChange ℚ_[p]

@[simp]
theorem rationalTateLogarithm_tmul (a : ℚ_[p]) (x : T) :
    rationalTateLogarithm p hξ (a ⊗ₜ x) =
      a • algebraMap (ACris p ξ) (BCrisPlus p ξ) (tateLogarithm p hξ x) := by
  rw [rationalTateLogarithm, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, IsScalarTower.toAlgHom_apply]

/-- The rational logarithm is compatible with the change of principal presentation. -/
@[simp]
theorem BCrisPlus.map_id_rationalTateLogarithm
    (hη : RingHom.ker (fontaineTheta O p) = Ideal.span {η}) (x : ℚ_[p] ⊗[ℤ_[p]] T) :
    BCrisPlus.map p hξ hη (RingHom.id O) (rationalTateLogarithm p hξ x) =
      rationalTateLogarithm p hη x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp [Algebra.smul_def]
  | add x y hx hy => simp only [map_add, hx, hy]

variable [IsDomain O] {ε : PreTilt O p} (hε : PreTilt.IsPrimitiveRootSystem ε)
  (hker : RingHom.ker (fontaineTheta O p) = Ideal.span {xi p ε})

/-- The rational period line is spanned by the logarithm of any primitive system. -/
theorem range_rationalTateLogarithm :
    LinearMap.range (rationalTateLogarithm p hξ) =
      Submodule.span ℚ_[p] {(algebraMap (ACris p ξ) (BCrisPlus p ξ)
        (tateLogarithm p hξ (tateModuleEquiv O p hε.toTateSubgroup)))} := by
  let b := (Module.Basis.singleton Unit ℤ_[p]).map (padicIntEquivTateModule hε)
  rw [← Submodule.map_top, ← (b.baseChange ℚ_[p]).span_eq, Submodule.map_span,
    ← Set.range_comp, Set.range_unique, Function.comp_apply, Module.Basis.baseChange_apply]
  simp [b]

include hker in
/-- A primitive root system has nonzero logarithm even after inverting p, in every
presentation of the completed envelope. -/
theorem algebraMap_tateLogarithm_ne_zero :
    algebraMap (ACris p ξ) (BCrisPlus p ξ)
      (tateLogarithm p hξ (tateModuleEquiv O p hε.toTateSubgroup)) ≠ 0 := by
  intro h
  have hm := congrArg (BCrisPlus.map p hξ hker (RingHom.id O)) h
  rw [BCrisPlus.map_algebraMap, ACris.map_id_tateLogarithm,
    tateLogarithm_tateModuleEquiv, map_zero] at hm
  have heq : logTeichmuller p hker _ (mem_tateSubgroup.mp hε.toTateSubgroup.toMul.property) =
      cyclotomicLogarithm p ε := by
    rw [← logTeichmuller_eq_cyclotomicLogarithm p hε.untilt_eq_one hker]
    congr 1
    exact hε.coe_toTateSubgroup
  rw [heq] at hm
  have hreg := isSMulRegular_xi p ε (mem_nonZeroDivisors_of_ne_zero
    (sub_ne_zero.mpr fun he ↦ hε.untilt_frobeniusEquiv_symm_ne_one (by rw [he, map_one])))
  exact toBMaxPlus_cyclotomicLogarithm_ne_zero p ε hreg
    (ε.fontaineTheta_xi_eq_zero hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm)
    hε.untilt_frobeniusEquiv_symm_ne_one (by rw [hm, map_zero])

include hε hker in
/-- The rational Tate logarithm embeds the rational Tate twist. -/
theorem rationalTateLogarithm_injective : Function.Injective (rationalTateLogarithm p hξ) := by
  let b := (Module.Basis.singleton Unit ℤ_[p]).map (padicIntEquivTateModule hε)
  rw [rationalTateLogarithm, LinearMap.liftBaseChange_injective_iff _ b,
    linearIndependent_unique_iff]
  simpa only [b, Function.comp_apply, Module.Basis.map_apply, Module.Basis.singleton_apply,
    padicIntEquivTateModule_one, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    IsScalarTower.toAlgHom_apply] using algebraMap_tateLogarithm_ne_zero p hξ hε hker

include hε hker in
/-- The integral Tate logarithm is injective for any generator of the Fontaine kernel. -/
theorem tateLogarithm_injective : Function.Injective (tateLogarithm p hξ) := by
  intro x y h
  obtain ⟨a, rfl⟩ := (padicIntEquivTateModule hε).surjective x
  obtain ⟨b, rfl⟩ := (padicIntEquivTateModule hε).surjective y
  have hm := congrArg (IsScalarTower.toAlgHom ℤ_[p] (ACris p ξ) (BCrisPlus p ξ)) h
  simp only [padicIntEquivTateModule_apply, map_smul, IsScalarTower.toAlgHom_apply] at hm
  have := Module.IsTorsionFree.trans_faithfulSMul ℤ_[p] ℚ_[p] (BCrisPlus p ξ)
  exact congrArg (padicIntEquivTateModule hε) (smul_left_injective ℤ_[p]
    (algebraMap_tateLogarithm_ne_zero p hξ hε hker) hm)

end TauCeti.Perfectoid
