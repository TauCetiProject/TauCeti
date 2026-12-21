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
# The rational Tate logarithm in crystalline plus periods

The integral and rational logarithms commute with maps of untilts. In particular,
isomorphisms preserve the nonzero elements of the rational image, so they preserve
the generators of the denominator monoid for crystalline localization.

Over a domain, the image of the rationalization of `tateLogarithm` is the span of the
logarithm of any primitive root system `ε`. This span is one-dimensional if `xi p ε`
generates ker θ.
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

variable {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R] {ζ : _root_.WittVector p (PreTilt R p)}
  (hζ : RingHom.ker (fontaineTheta R p) = Ideal.span {ζ}) (f : O →+* R)

/-- The integral Tate logarithm is natural for maps of untilts. -/
theorem ACris.map_tateLogarithm (x : T) :
    ACris.map p hξ hζ f (tateLogarithm p hξ x) =
      tateLogarithm p hζ (TateModule.map (Units.map f.toMonoidHom).toAdditive x) := by
  obtain ⟨y, rfl⟩ := (tateModuleEquiv O p).surjective x
  rw [map_tateModuleEquiv, tateLogarithm_tateModuleEquiv, tateLogarithm_tateModuleEquiv,
    ACris.map_def, map_logTeichmuller p hξ hζ]
  simp only [toMul_ofMul, _root_.PreTilt.coe_toTateSubgroup]

/-- Changing the generator of the Fontaine kernel preserves the integral Tate logarithm. -/
@[simp]
theorem ACris.map_id_tateLogarithm (hη : RingHom.ker (fontaineTheta O p) = Ideal.span {η})
    (x : T) :
    ACris.map p hξ hη (RingHom.id O) (tateLogarithm p hξ x) = tateLogarithm p hη x := by
  rw [ACris.map_tateLogarithm]
  simp

/-- The rational Tate logarithm into the crystalline plus ring, formed by scalar extension. -/
def rationalTateLogarithm : ℚ_[p] ⊗[ℤ_[p]] T →ₗ[ℚ_[p]] BCrisPlus p ξ :=
  ((IsScalarTower.toAlgHom ℤ_[p] (ACris p ξ) (BCrisPlus p ξ)).toLinearMap.comp
    (tateLogarithm p hξ)).liftBaseChange ℚ_[p]

@[simp]
theorem rationalTateLogarithm_tmul (a : ℚ_[p]) (x : T) :
    rationalTateLogarithm p hξ (a ⊗ₜ x) =
      a • algebraMap (ACris p ξ) (BCrisPlus p ξ) (tateLogarithm p hξ x) := by
  simp [rationalTateLogarithm]

/-- On rational Tate periods the crystalline map acts by scalar extension of the
levelwise map on roots of unity. -/
theorem BCrisPlus.map_rationalTateLogarithm (x : ℚ_[p] ⊗[ℤ_[p]] T) :
    BCrisPlus.map p hξ hζ f (rationalTateLogarithm p hξ x) =
      rationalTateLogarithm p hζ
        ((TateModule.mapLinearMap (Units.map f.toMonoidHom).toAdditive).baseChange ℚ_[p] x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp [Algebra.smul_def, ACris.map_tateLogarithm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- An isomorphism of untilts preserves the nonzero rational periods used as
denominators in the crystalline localization. -/
theorem BCrisPlus.mapsTo_nonzero_rationalTateLogarithm (e : O ≃+* R) :
    Set.MapsTo (BCrisPlus.map p hξ hζ e.toRingHom)
      {x | x ∈ LinearMap.range (rationalTateLogarithm p hξ) ∧ x ≠ 0}
      {y | y ∈ LinearMap.range (rationalTateLogarithm p hζ) ∧ y ≠ 0} := by
  rintro _ ⟨⟨x, rfl⟩, hx⟩
  refine ⟨⟨_, (BCrisPlus.map_rationalTateLogarithm p hξ hζ e.toRingHom x).symm⟩, ?_⟩
  intro h
  apply hx
  have he := congrArg (BCrisPlus.map p hζ hξ e.symm.toRingHom) h
  rwa [← RingHom.comp_apply, ← BCrisPlus.map_comp, RingEquiv.symm_toRingHom_comp_toRingHom,
    BCrisPlus.map_id, RingHom.id_apply, map_zero] at he

/-- The rational logarithm is compatible with the change of principal presentation. -/
@[simp]
theorem BCrisPlus.map_id_rationalTateLogarithm
    (hη : RingHom.ker (fontaineTheta O p) = Ideal.span {η}) (x : ℚ_[p] ⊗[ℤ_[p]] T) :
    BCrisPlus.map p hξ hη (RingHom.id O) (rationalTateLogarithm p hξ x) =
      rationalTateLogarithm p hη x := by
  have hid : TateModule.mapLinearMap (p := p) (AddMonoidHom.id (Additive Oˣ)) =
      LinearMap.id := LinearMap.ext fun y ↦ by simp
  rw [BCrisPlus.map_rationalTateLogarithm]
  simp [hid]

variable [IsDomain O] {ε : PreTilt O p} (hε : PreTilt.IsPrimitiveRootSystem ε)
  (hker : RingHom.ker (fontaineTheta O p) = Ideal.span {xi p ε})

/-- The image of the rational Tate logarithm is the span of
the logarithm of any primitive system. -/
theorem range_rationalTateLogarithm :
    LinearMap.range (rationalTateLogarithm p hξ) =
      Submodule.span ℚ_[p] {(algebraMap (ACris p ξ) (BCrisPlus p ξ)
        (tateLogarithm p hξ (tateModuleEquiv O p hε.toTateSubgroup)))} := by
  rw [← Submodule.map_top, ← (hε.tateBasis.baseChange ℚ_[p]).span_eq, Submodule.map_span,
    ← Set.range_comp, Set.range_unique]
  simp [Module.Basis.baseChange_apply]

include hker in
/-- Over a domain, if `xi p ε` of a primitive root system `ε` generates ker θ, the logarithm
of `ε` stays nonzero in `BCrisPlus p ξ` for every generator `ξ` of ker θ. -/
theorem algebraMap_tateLogarithm_ne_zero :
    algebraMap (ACris p ξ) (BCrisPlus p ξ)
      (tateLogarithm p hξ (tateModuleEquiv O p hε.toTateSubgroup)) ≠ 0 := by
  intro h
  have hm := congrArg (BCrisPlus.map p hξ hker (RingHom.id O)) h
  rw [BCrisPlus.map_algebraMap, ACris.map_id_tateLogarithm, map_zero,
    hε.toTateSubgroup_def,
    tateLogarithm_eq_cyclotomicLogarithm p hε.untilt_eq_one hker] at hm
  have hreg := ε.isSMulRegular_xi_of_untilt_ne_one hε.untilt_frobeniusEquiv_symm_ne_one
  exact toBMaxPlus_cyclotomicLogarithm_ne_zero p ε hreg
    (ε.fontaineTheta_xi_eq_zero hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm)
    hε.untilt_frobeniusEquiv_symm_ne_one (by rw [hm, map_zero])

private theorem rationalTateLogarithm_injective_iff :
    Function.Injective (rationalTateLogarithm p hξ) ↔
      LinearIndependent ℚ_[p] ((IsScalarTower.toAlgHom ℤ_[p] (ACris p ξ)
        (BCrisPlus p ξ)).toLinearMap ∘ tateLogarithm p hξ ∘ hε.tateBasis) := by
  rw [rationalTateLogarithm, LinearMap.liftBaseChange_injective_iff _ hε.tateBasis,
    LinearMap.coe_comp, Function.comp_assoc]

include hε hker in
/-- Over a domain where `xi p ε` generates ker θ for some primitive root system `ε`,
the rational Tate logarithm embeds the rational Tate twist for any generator `ξ` of ker θ. -/
theorem rationalTateLogarithm_injective : Function.Injective (rationalTateLogarithm p hξ) := by
  rw [rationalTateLogarithm_injective_iff p hξ hε, linearIndependent_unique_iff]
  simpa using algebraMap_tateLogarithm_ne_zero p hξ hε hker

include hε hker in
/-- Over a domain where `xi p ε` generates ker θ for some primitive root system `ε`,
the integral Tate logarithm is injective for any generator `ξ` of ker θ. -/
theorem tateLogarithm_injective : Function.Injective (tateLogarithm p hξ) := by
  have hinj := (rationalTateLogarithm_injective_iff p hξ hε).mp
    (rationalTateLogarithm_injective p hξ hε hker)
  apply LinearMap.injective_of_linearIndependent hε.tateBasis.span_eq
  exact LinearIndependent.of_comp
    (IsScalarTower.toAlgHom ℤ_[p] (ACris p ξ) (BCrisPlus p ξ)).toLinearMap
    (hinj.restrict_scalars' ℤ_[p])

end TauCeti.Perfectoid
