/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Localization.PeriodLine
public import TauCeti.RingTheory.Perfectoid.BDeRham.Logarithm
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.TateModule
import Mathlib.LinearAlgebra.TensorProduct.Lift
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Regular
import TauCeti.RingTheory.Perfectoid.PeriodRing.BDeRhamPlus.Logarithm

/-!
# The de Rham period line

Let `O` be a `p`-adically complete ring in which `p` is not a unit, such that `B_dR⁺(O)` is complete
for the kernel of `θ`. The logarithm `ε ↦ log [ε]` is defined on the whole Tate module
`ℤ_p(1) = TauCeti.TateModule p (Additive Oˣ)`, with values in `B_dR⁺`. The `ℚ_p`-subspace of `B_dR⁺`
spanned by its values is the *de Rham period line*. Its definition chooses no compatible system of
roots of unity.

Let `O` be a domain such that the kernel of `θ : W(O♭) → O` is principal. Then the logarithm is
`ℤ_p`-linear, and the period line is the image of its extension of scalars
`ℚ_p ⊗ ℤ_p(1) → B_dR⁺`. If moreover `O` contains a primitive `p`-th root of unity with a compatible
system `ε` of `p`-power roots, then the line is one-dimensional, spanned by `t = log [ε]`, its
nonzero elements generate the kernel of `θ` on `B_dR⁺`, and Mathlib's `B_dR` is the localization of
`B_dR⁺` at the nonzero elements of the line.

## Main definitions

* `TauCeti.PreTilt.bDeRhamTateLogarithm`: the additive map `ℤ_p(1) → B_dR⁺`, `ε ↦ log [ε]`.
* `TauCeti.bDeRhamPeriodLine`: the `ℚ_p`-subspace of `B_dR⁺` spanned by its values.
* `TauCeti.PreTilt.bDeRhamRationalTateLogarithm`: the `ℚ_p`-linear map `ℚ_p ⊗ ℤ_p(1) → B_dR⁺`.

## Main results

* `TauCeti.PreTilt.range_bDeRhamRationalTateLogarithm`: the image of `ℚ_p ⊗ ℤ_p(1)` is the period
  line.
* `PreTilt.IsPrimitiveRootSystem.bDeRhamPeriodLine_eq_span`,
  `PreTilt.IsPrimitiveRootSystem.finrank_bDeRhamPeriodLine`: the period line is `ℚ_p t` and has
  dimension one.
* `PreTilt.IsPrimitiveRootSystem.isLocalization_bDeRhamPeriodLine`: `B_dR` is the localization of
  `B_dR⁺` at the nonzero elements of the period line.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §§1.5.4–1.5.5.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory*, §4.4.
-/

public noncomputable section

open Ideal WittVector TauCeti TauCeti.PreTilt PreTilt
open scoped TensorProduct

variable {O : Type*} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]

local notation "B" => BDeRhamPlus O p
local notation "J" => RingHom.ker (fontaineThetaBDeRhamPlus O p)
local notation "T" => TateModule p (Additive Oˣ)

variable [IsAdicComplete (RingHom.ker (fontaineThetaBDeRhamPlus O p)) (BDeRhamPlus O p)]

namespace TauCeti.PreTilt

/-- **The de Rham logarithm on the Tate module.** The additive map `ℤ_p(1) → B_dR⁺` that sends an
element of the Tate module of `O` to `log [x]`, where `x` is the corresponding element of the tilt,
with untilt `1`. -/
def bDeRhamTateLogarithm : T →+ B :=
  .mk' (fun x ↦ bDeRhamLogarithm ((tateModuleEquiv O p).symm x).toMul.val.val
    (mem_tateSubgroup.mp ((tateModuleEquiv O p).symm x).toMul.property)) fun x y ↦ by
      simp only [map_add, toMul_add, Subgroup.coe_mul, Units.val_mul]
      exact bDeRhamLogarithm_mul _ _ _ _

/-- The logarithm of the element of the Tate module given by a tilt unit `x` with untilt `1` is
`log [x]`. -/
@[simp]
theorem bDeRhamTateLogarithm_tateModuleEquiv (x : Additive (tateSubgroup O p)) :
    bDeRhamTateLogarithm (tateModuleEquiv O p x) =
      bDeRhamLogarithm x.toMul.val.val (mem_tateSubgroup.mp x.toMul.property) := by
  simp only [bDeRhamTateLogarithm, AddMonoidHom.mk'_apply, AddEquiv.symm_apply_apply]

/-- The de Rham logarithm on the Tate module is natural for ring homomorphisms. -/
@[simp]
theorem _root_.RingHom.bDeRhamPlusMap_bDeRhamTateLogarithm {R : Type*} [CommRing R]
    [Fact ¬IsUnit (p : R)]
    [IsAdicComplete (span {(p : R)}) R]
    [IsAdicComplete (RingHom.ker (fontaineThetaBDeRhamPlus R p)) (BDeRhamPlus R p)]
    (f : O →+* R) (x : T) :
    bDeRhamPlusMap p f (bDeRhamTateLogarithm x) =
      bDeRhamTateLogarithm (TateModule.map (Units.map f.toMonoidHom).toAdditive x) := by
  obtain ⟨y, rfl⟩ := (tateModuleEquiv O p).surjective x
  rw [f.map_tateModuleEquiv, bDeRhamTateLogarithm_tateModuleEquiv,
    bDeRhamTateLogarithm_tateModuleEquiv, bDeRhamPlusMap_bDeRhamLogarithm]
  simp only [toMul_ofMul, coe_toTateSubgroup]

end TauCeti.PreTilt

variable (O p) in
/-- The **de Rham period line**: the `ℚ_p`-subspace of `B_dR⁺` spanned by the logarithms `log [x]`
of the elements `x` of the Tate module of `O`. -/
def TauCeti.bDeRhamPeriodLine : Submodule ℚ_[p] B :=
  .span ℚ_[p] (Set.range (TauCeti.PreTilt.bDeRhamTateLogarithm (O := O) (p := p)))

variable (O p) in
/-- The de Rham period line is the span of the values of the logarithm on the Tate module. -/
theorem TauCeti.bDeRhamPeriodLine_def :
    bDeRhamPeriodLine O p =
      .span ℚ_[p] (Set.range (TauCeti.PreTilt.bDeRhamTateLogarithm (O := O) (p := p))) := (rfl)

/-- The logarithm of an element of the Tate module belongs to the de Rham period line. -/
@[simp]
theorem TauCeti.PreTilt.bDeRhamTateLogarithm_mem_bDeRhamPeriodLine (x : T) :
    bDeRhamTateLogarithm x ∈ bDeRhamPeriodLine O p :=
  Submodule.subset_span ⟨x, rfl⟩

variable [IsDomain O]

namespace TauCeti.PreTilt

/-- **The de Rham logarithm is `ℤ_p`-linear** on the Tate module of a domain `O` for which the
kernel of `θ` is principal. -/
theorem bDeRhamTateLogarithm_smul (h : (RingHom.ker (fontaineTheta O p)).IsPrincipal) (c : ℤ_[p])
    (x : T) : bDeRhamTateLogarithm (c • x) = (c : ℚ_[p]) • bDeRhamTateLogarithm x := by
  by_cases he : ∃ ε : PreTilt O p, IsPrimitiveRootSystem ε
  · obtain ⟨ε, hε⟩ := he
    obtain ⟨ξ, hξ⟩ := h.principal
    have hreg := (isRegular_natCast_xi ε
      hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm).toIsWeaklyRegular
    obtain ⟨y, rfl⟩ := (tateModuleEquiv O p).surjective x
    obtain ⟨z, hz⟩ := (tateModuleEquiv O p).surjective (c • tateModuleEquiv O p y)
    have hyz := eq_smul_iff_untilt_iterate.mp hz
    simp only [AddEquiv.symm_apply_apply] at hyz
    rw [← hz, bDeRhamTateLogarithm_tateModuleEquiv, bDeRhamTateLogarithm_tateModuleEquiv,
      Algebra.smul_def, algebraMap_bDeRhamPlus_padicInt]
    exact bDeRhamLogarithm_eq_mul p
      ⟨_, hε.ker_fontaineTheta_eq_span_xi_of_ker_eq_span hξ, hreg⟩ _ _ _ _ c hyz
  · have := subsingleton_tateModule_of_not_exists_isPrimitiveRootSystem he
    rw [Subsingleton.elim x 0, smul_zero, map_zero, smul_zero]

/-- **The rational de Rham logarithm.** For a domain `O` such that the kernel of `θ` is principal,
the `ℚ_p`-linear map `ℚ_p ⊗ ℤ_p(1) → B_dR⁺` extending the logarithm on the Tate module. -/
def bDeRhamRationalTateLogarithm (h : (RingHom.ker (fontaineTheta O p)).IsPrincipal) :
    ℚ_[p] ⊗[ℤ_[p]] T →ₗ[ℚ_[p]] B :=
  letI : Module ℤ_[p] B := Module.compHom B (algebraMap ℤ_[p] ℚ_[p])
  haveI : IsScalarTower ℤ_[p] ℚ_[p] B := .of_algebraMap_smul fun _ _ ↦ rfl
  LinearMap.liftBaseChange ℚ_[p]
    { bDeRhamTateLogarithm with map_smul' := bDeRhamTateLogarithm_smul h }

/-- The rational de Rham logarithm sends `a ⊗ x` to `a • log [x]`. -/
@[simp]
theorem bDeRhamRationalTateLogarithm_tmul (h : (RingHom.ker (fontaineTheta O p)).IsPrincipal)
    (a : ℚ_[p]) (x : T) :
    bDeRhamRationalTateLogarithm h (a ⊗ₜ x) = a • bDeRhamTateLogarithm x :=
  letI : Module ℤ_[p] B := Module.compHom B (algebraMap ℤ_[p] ℚ_[p])
  haveI : IsScalarTower ℤ_[p] ℚ_[p] B := .of_algebraMap_smul fun _ _ ↦ rfl
  LinearMap.liftBaseChange_tmul ℚ_[p] _ a x

/-- The image of the rational de Rham logarithm is the de Rham period line. -/
theorem range_bDeRhamRationalTateLogarithm
    (h : (RingHom.ker (fontaineTheta O p)).IsPrincipal) :
    LinearMap.range (bDeRhamRationalTateLogarithm h) = bDeRhamPeriodLine O p := by
  let : Module ℤ_[p] B := Module.compHom B (algebraMap ℤ_[p] ℚ_[p])
  have : IsScalarTower ℤ_[p] ℚ_[p] B := .of_algebraMap_smul fun _ _ ↦ rfl
  rw [bDeRhamRationalTateLogarithm, LinearMap.range_liftBaseChange, bDeRhamPeriodLine_def,
    LinearMap.coe_range]
  -- the `ℤ_p`-linear logarithm and the additive one are the same function by definition
  rfl

end TauCeti.PreTilt

namespace PreTilt

namespace IsPrimitiveRootSystem

variable {ε : PreTilt O p} (hε : IsPrimitiveRootSystem ε)
  (h : (RingHom.ker (fontaineTheta O p)).IsPrincipal)

local notation "t" => bDeRhamLogarithm ε (untilt_eq_one hε)

include h in
/-- The de Rham period line is spanned by `t = log [ε]`, for any primitive root system `ε`. -/
theorem bDeRhamPeriodLine_eq_span : bDeRhamPeriodLine O p = .span ℚ_[p] {t} := by
  have ht : bDeRhamTateLogarithm (tateModuleEquiv O p hε.toTateSubgroup) = t := by
    simp only [bDeRhamTateLogarithm_tateModuleEquiv, hε.coe_toTateSubgroup]
  apply le_antisymm
  · rw [bDeRhamPeriodLine_def, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    obtain ⟨c, rfl⟩ := (padicIntEquivTateModule hε).surjective x
    rw [padicIntEquivTateModule_apply, bDeRhamTateLogarithm_smul h, ht]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem, ← ht]
    exact bDeRhamTateLogarithm_mem_bDeRhamPeriodLine _

/-- For a primitive root system `ε`, the logarithm `t = log [ε]` is associated to the image of
`ξ = xi p ε` in `B_dR⁺`. -/
theorem associated_bDeRhamLogarithm_xi :
    Associated t (toBDeRhamPlus O p (Perfectoid.xi p ε)) := by
  refine (associated_bDeRhamLogarithm_mu ε _).trans ?_
  -- `φ⁻¹(μ) = [ε ^ (1 / p)] - 1` divides `ξ - p`, a unit of `B_dR⁺` as `θ(ξ) = 0`.
  have hdvd :=
    map_dvd (toBDeRhamPlus O p) (Perfectoid.frobeniusEquiv_symm_mu_dvd_xi_sub_natCast p ε)
  have hξ : toBDeRhamPlus O p (Perfectoid.xi p ε) ∈ Ring.jacobson B := by
    apply IsAdicComplete.le_jacobson J
    rw [RingHom.mem_ker, fontaineThetaBDeRhamPlus_toBDeRhamPlus,
      ε.fontaineTheta_xi_eq_zero hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm, map_zero]
  have hunit : IsUnit (toBDeRhamPlus O p (Perfectoid.xi p ε - p)) := by
    rw [map_sub, map_natCast, sub_eq_neg_add, TauCeti.Ring.isUnit_add_iff_of_mem_jacobson hξ]
    exact (isUnit_natCast_bDeRhamPlus O p).neg
  have hν := isUnit_of_dvd_unit hdvd hunit
  rw [Perfectoid.mu_eq_xi_mul_frobeniusEquiv_symm, map_mul]
  exact (associated_mul_unit_right _ _ hν).symm

include h in
/-- The logarithm `t = log [ε]` of a primitive root system generates the kernel of `θ` on
`B_dR⁺`. -/
theorem ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm : J = span {t} := by
  obtain ⟨ξ, hξ⟩ := h.principal
  rw [ker_fontaineThetaBDeRhamPlus_eq_span O p (hε.ker_fontaineTheta_eq_span_xi_of_ker_eq_span hξ)]
  exact le_antisymm (span_singleton_le_span_singleton.mpr hε.associated_bDeRhamLogarithm_xi.dvd)
    (span_singleton_le_span_singleton.mpr hε.associated_bDeRhamLogarithm_xi.symm.dvd)

include h in
/-- The logarithm `t = log [ε]` of a primitive root system is a nonzerodivisor of `B_dR⁺`. -/
theorem isRegular_bDeRhamLogarithm : IsRegular t := by
  obtain ⟨ξ, hξ⟩ := h.principal
  obtain ⟨u, hu⟩ := hε.associated_bDeRhamLogarithm_xi.symm
  rw [← hu]
  exact (isRegular_toBDeRhamPlus O p
    (isRegular_iff_mem_nonZeroDivisors.mpr (Perfectoid.xi_mem_nonZeroDivisors p hε.ne_one))
    (hε.ker_fontaineTheta_eq_span_xi_of_ker_eq_span hξ)).mul u.isUnit.isRegular

include h in
/-- The logarithm `t = log [ε]` of a primitive root system is nonzero. -/
theorem bDeRhamLogarithm_ne_zero : t ≠ 0 := by
  have : Nontrivial (Localization.Away (p : O)) :=
    (IsLocalization.injective _ (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_of_ne_zero hε.natCast_ne_zero))).nontrivial
  have : Nontrivial B := (fontaineThetaBDeRhamPlus O p).domain_nontrivial
  exact (hε.isRegular_bDeRhamLogarithm h).ne_zero

include hε h in
/-- The de Rham period line is one-dimensional when `O` has a primitive root system. -/
theorem finrank_bDeRhamPeriodLine : Module.finrank ℚ_[p] (bDeRhamPeriodLine O p) = 1 := by
  rw [hε.bDeRhamPeriodLine_eq_span h]
  exact finrank_span_singleton (hε.bDeRhamLogarithm_ne_zero h)

include h in
/-- `B_dR` is the localization of `B_dR⁺` away from `t = log [ε]`. -/
theorem isLocalization_away_bDeRhamLogarithm : IsLocalization.Away t (BDeRham O p) := by
  obtain ⟨ξ, hξ⟩ := h.principal
  have := isLocalization_away_bDeRham O p (ker_fontaineThetaInvertP_eq_span O p
    (hε.ker_fontaineTheta_eq_span_xi_of_ker_eq_span hξ))
  rw [← toBDeRhamPlus_eq_of] at this
  exact (IsLocalization.Away.iff_of_associated hε.associated_bDeRhamLogarithm_xi).mpr this

include hε h in
/-- **`B_dR` as the localization at the period line.** Let `O` be a domain such that the kernel of
`θ` is principal and which has a primitive root system. Then `B_dR` is the localization of `B_dR⁺`
at the submonoid generated by the nonzero elements of the de Rham period line. -/
theorem isLocalization_bDeRhamPeriodLine :
    IsLocalization (bDeRhamPeriodLine O p).nonzeroClosure (BDeRham O p) :=
  (IsLocalization.nonzeroClosure_iff_away (hε.finrank_bDeRhamPeriodLine h)
    (hε.bDeRhamPeriodLine_eq_span h ▸ Submodule.mem_span_singleton_self t)
    (hε.bDeRhamLogarithm_ne_zero h) _).mpr (hε.isLocalization_away_bDeRhamLogarithm h)

include hε h in
/-- The nonzero elements of the de Rham period line are nonzerodivisors of `B_dR⁺`. -/
theorem nonzeroClosure_bDeRhamPeriodLine_le_nonZeroDivisors :
    (bDeRhamPeriodLine O p).nonzeroClosure ≤ nonZeroDivisors B :=
  (Submodule.nonzeroClosure_le_nonZeroDivisors_iff (hε.finrank_bDeRhamPeriodLine h)
    (hε.bDeRhamPeriodLine_eq_span h ▸ Submodule.mem_span_singleton_self t)
    (hε.bDeRhamLogarithm_ne_zero h)).mpr (hε.isRegular_bDeRhamLogarithm h).mem_nonZeroDivisors

end IsPrimitiveRootSystem

end PreTilt
