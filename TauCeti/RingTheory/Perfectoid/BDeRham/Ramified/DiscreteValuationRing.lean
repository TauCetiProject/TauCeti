/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Ramified.Basic

import TauCeti.RingTheory.AdicCompletion.DiscreteValuationRing
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.Ideal.Quotient.KerEquiv
import TauCeti.RingTheory.Perfectoid.Integral.Localization

/-!
# The completed local period ring at an untilt which is a field

Let `R` be an integral perfectoid algebra over `O` such that `R[1/π]` is a field `C`, for example
the ring of integers of a perfectoid field `C` over `E = Frac O`. The untilt is then a closed point
of `Spec W_π(R^(♭,Q))[1/π]`, cut out by a nonzerodivisor `ξ`. So its completed local ring `B_dR⁺` is
a discrete valuation ring with uniformizer `ξ` and residue field `C`, and `B_dR` is its fraction
field. This is the ring that controls modifications of vector bundles on the Fargues–Fontaine curve
at the point defined by `C`.

The theorems hold for every model `C` of the field `R[1/π]`. If `R` is a valuation ring in which `π`
is not zero, then `R[1/π]` is the fraction field of `R`, and the structure on `B_dR⁺` and `B_dR` is
available as instances.

The descriptions of the maximal ideal and of the units of `B_dR⁺` only need that `θ_Q` is surjective
and that the ideal of the untilt is finitely generated, and the one of the residue field only needs
the first of these. They apply for example to `R = O = ℤ_p`, where `B_dR⁺` is the field `ℚ_p`.

## Main definitions

* `TauCeti.RamifiedWittVector.residueFieldBDeRhamPlusEquiv`: the residue field of `B_dR⁺` is `C`.

## Main results

* `TauCeti.RamifiedWittVector.isDiscreteValuationRing_bDeRhamPlus`: `B_dR⁺` is a discrete valuation
  ring.
* `TauCeti.RamifiedWittVector.maximalIdeal_bDeRhamPlus`: its maximal ideal is the ideal of the
  untilt.
* `TauCeti.RamifiedWittVector.isUnit_iff_fontaineThetaBDeRhamPlus_ne_zero`: its units are the
  elements that Fontaine's map does not kill.
* `TauCeti.RamifiedWittVector.maximalIdeal_bDeRhamPlus_of_surjective_of_fg` and
  `TauCeti.RamifiedWittVector.isUnit_iff_fontaineThetaBDeRhamPlus_ne_zero_of_surjective_of_fg`: the
  last two statements if `θ_Q` is surjective and the ideal of the untilt is finitely generated.
* `TauCeti.RamifiedWittVector.isFractionRing_bDeRham`: `B_dR` is its fraction field.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge `p`-adique*,
  Astérisque 406 (2018), §2.
* J.-M. Fontaine, *Le corps des périodes `p`-adiques*, Astérisque 223 (1994), §1.5.
* The discrete valuation ring, its residue field and its fraction field generalize the `p`-typical
  formalization in `TauCeti.RingTheory.Perfectoid.BDeRham.Valuation`.
-/

public section

namespace TauCeti.RamifiedWittVector

open _root_.IsLocalRing Polynomial Perfectoid

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] (π : O)
  [Fact (maximalIdeal O = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors O)]
  (R : Type*) [CommRing R] [Algebra O R] (p f : ℕ) [Fact p.Prime]
  [Fact (Nat.card (ResidueField O) = p ^ f)] [Fact (f ≠ 0)]
  [CharP (R ⧸ Ideal.span {algebraMap O R π}) p] [IsAdicComplete (Ideal.span {algebraMap O R π}) R]
  (Q : O[X]) [Fact (Q.map (Ideal.Quotient.mk (Ideal.span {π})) = X ^ Nat.card (ResidueField O))]

local notation "W" => RamifiedWittVector π
  (TwistedPreTilt (Ideal.span {algebraMap O R π}) p f (Q.map (algebraMap O R)))
local notation "θ" => fontaineTheta (π := π) (R := R) (p := p) (f := f) (Q := Q)
local notation "kerθ" => RingHom.ker (fontaineTheta (π := π) (R := R) (p := p) (f := f) (Q := Q) :
  RamifiedWittVector π (TwistedPreTilt (Ideal.span {algebraMap O R π}) p f
    (Q.map (algebraMap O R))) →+* R)
local notation "L" => Localization.Away (algebraMap O W π)
local notation "B⁺" => BDeRhamPlus π R p f Q

section Field

variable (C : Type*) [Field C] [Algebra O C] [Algebra R C] [IsScalarTower O R C]
  [IsLocalization.Away (algebraMap O R π) C]

include C in
/-- If `R[1/π]` is a field and `θ_Q` is surjective, the ideal of the untilt is maximal in
`W_π(R^(♭,Q))[1/π]`. -/
theorem isMaximal_untiltIdeal_of_surjective (h : Function.Surjective θ) :
    (untiltIdeal π R p f Q).IsMaximal :=
  ker_fontaineThetaAway π R p f Q C ▸ RingHom.ker_isMaximal_of_surjective _
    (surjective_fontaineThetaAway π R p f Q C h)

include C in
/-- If `R[1/π]` is a field, `θ_Q` is surjective and `untiltIdeal` is finitely generated, the ideal
of the untilt is maximal in `B_dR⁺`. -/
theorem isMaximal_bDeRhamPlusIdeal_of_surjective_of_fg (h : Function.Surjective θ)
    (hfg : (untiltIdeal π R p f Q).FG) : (bDeRhamPlusIdeal π R p f Q).IsMaximal :=
  ker_fontaineThetaBDeRhamPlus_of_fg π R p f Q C hfg ▸ RingHom.ker_isMaximal_of_surjective _
    (surjective_fontaineThetaBDeRhamPlus π R p f Q C h)

include C in
/-- If `R[1/π]` is a field, `θ_Q` is surjective and `untiltIdeal` is finitely generated, the maximal
ideal of `B_dR⁺` is the ideal of the untilt. -/
theorem maximalIdeal_bDeRhamPlus_of_surjective_of_fg [IsLocalRing B⁺] (h : Function.Surjective θ)
    (hfg : (untiltIdeal π R p f Q).FG) : maximalIdeal B⁺ = bDeRhamPlusIdeal π R p f Q :=
  (IsLocalRing.eq_maximalIdeal
    (isMaximal_bDeRhamPlusIdeal_of_surjective_of_fg π R p f Q C h hfg)).symm

/-- If `R[1/π]` is a field, `θ_Q` is surjective and `untiltIdeal` is finitely generated, an element
of `B_dR⁺` is a unit exactly when its image under Fontaine's map is not zero. -/
theorem isUnit_iff_fontaineThetaBDeRhamPlus_ne_zero_of_surjective_of_fg
    (h : Function.Surjective θ) (hfg : (untiltIdeal π R p f Q).FG) (x : B⁺) :
    IsUnit x ↔ fontaineThetaBDeRhamPlus π R p f Q C x ≠ 0 := by
  have := isMaximal_bDeRhamPlusIdeal_of_surjective_of_fg π R p f Q C h hfg
  have := isAdicComplete_bDeRhamPlus_of_fg hfg
  have := isLocalRing_of_isAdicComplete_maximal (bDeRhamPlusIdeal π R p f Q)
  rw [← IsLocalRing.notMem_maximalIdeal,
    maximalIdeal_bDeRhamPlus_of_surjective_of_fg π R p f Q C h hfg,
    mem_bDeRhamPlusIdeal_iff_of_fg π R p f Q C hfg]

/-- **The residue field of `B_dR⁺`** is `R[1/π]`, through Fontaine's map, if `R[1/π]` is a field and
`θ_Q` is surjective. For `R` integral perfectoid, `θ_Q` is surjective by
`surjective_fontaineTheta_of_isIntegralPerfectoid`. -/
noncomputable def residueFieldBDeRhamPlusEquiv [IsLocalRing B⁺] (h : Function.Surjective θ) :
    ResidueField B⁺ ≃ₐ[O] C :=
  TauCeti.Ideal.quotientAlgEquivOfKerEq (f := fontaineThetaBDeRhamPlus π R p f Q C)
    (surjective_fontaineThetaBDeRhamPlus π R p f Q C h)
    (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _
      (surjective_fontaineThetaBDeRhamPlus π R p f Q C h)))

/-- `residueFieldBDeRhamPlusEquiv` sends the residue class of `x` to its image under Fontaine's
map. -/
@[simp]
theorem residueFieldBDeRhamPlusEquiv_residue [IsLocalRing B⁺] (h : Function.Surjective θ)
    (x : B⁺) :
    residueFieldBDeRhamPlusEquiv π R p f Q C h (residue B⁺ x) =
      fontaineThetaBDeRhamPlus π R p f Q C x :=
  TauCeti.Ideal.quotientAlgEquivOfKerEq_mk ..

/-- The inverse of `residueFieldBDeRhamPlusEquiv` sends the image of `x` under Fontaine's map to the
residue class of `x`. -/
@[simp]
theorem residueFieldBDeRhamPlusEquiv_symm_apply [IsLocalRing B⁺] (h : Function.Surjective θ)
    (x : B⁺) :
    (residueFieldBDeRhamPlusEquiv π R p f Q C h).symm (fontaineThetaBDeRhamPlus π R p f Q C x) =
      residue B⁺ x :=
  TauCeti.Ideal.quotientAlgEquivOfKerEq_symm_apply ..

variable [IsIntegralPerfectoid p R]

include C in
/-- If `R[1/π]` is a field, the ideal of the untilt is maximal in `W_π(R^(♭,Q))[1/π]`. -/
theorem isMaximal_untiltIdeal : (untiltIdeal π R p f Q).IsMaximal :=
  isMaximal_untiltIdeal_of_surjective π R p f Q C surjective_fontaineTheta_of_isIntegralPerfectoid

include C in
/-- If `R[1/π]` is a field, the ideal of the untilt is maximal in `B_dR⁺`. -/
theorem isMaximal_bDeRhamPlusIdeal : (bDeRhamPlusIdeal π R p f Q).IsMaximal :=
  isMaximal_bDeRhamPlusIdeal_of_surjective_of_fg π R p f Q C
    surjective_fontaineTheta_of_isIntegralPerfectoid (fg_untiltIdeal π R p f Q)

include C in
private theorem exists_isDomain_isDiscreteValuationRing :
    ∃ _ : IsDomain B⁺, IsDiscreteValuationRing B⁺ := by
  obtain ⟨ξ, -, hξ⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (O := O) (π := π) (R := R)
    (p := p) (f := f) (Q := Q)
  have hreg : IsRegular (algebraMap W L ξ) :=
    isRegular_iff_mem_nonZeroDivisors.2 (algebraMap_mem_nonZeroDivisors_away hξ)
  -- The type `B⁺` depends on the ideal, so `untiltIdeal_eq_span` cannot be rewritten in the goal.
  -- We prove the statement for every ideal equal to `(ξ)` instead.
  have key (I : Ideal L) (hI : I = Ideal.span {algebraMap W L ξ}) (hm : I.IsMaximal) :
      ∃ _ : IsDomain (AdicCompletion I L), IsDiscreteValuationRing (AdicCompletion I L) := by
    subst hI
    exact ⟨AdicCompletion.isDomain_of_isMaximal_span hreg,
      AdicCompletion.isDiscreteValuationRing_of_isMaximal_span hreg⟩
  exact key _ (untiltIdeal_eq_span π R p f Q hξ) (isMaximal_untiltIdeal π R p f Q C)

include C in
/-- If `R[1/π]` is a field, `B_dR⁺` is a domain. -/
theorem isDomain_bDeRhamPlus : IsDomain B⁺ :=
  (exists_isDomain_isDiscreteValuationRing π R p f Q C).1

include C in
/-- **`B_dR⁺` is a discrete valuation ring** if `R[1/π]` is a field. -/
theorem isDiscreteValuationRing_bDeRhamPlus [IsDomain B⁺] : IsDiscreteValuationRing B⁺ :=
  (exists_isDomain_isDiscreteValuationRing π R p f Q C).2

include C in
/-- If `R[1/π]` is a field, the maximal ideal of `B_dR⁺` is the ideal of the untilt. So its powers
are the filtration of `B_dR⁺`, and its generators, in particular the generators of `ker θ_Q`, are
the uniformizers. -/
theorem maximalIdeal_bDeRhamPlus [IsLocalRing B⁺] :
    maximalIdeal B⁺ = bDeRhamPlusIdeal π R p f Q :=
  maximalIdeal_bDeRhamPlus_of_surjective_of_fg π R p f Q C
    surjective_fontaineTheta_of_isIntegralPerfectoid (fg_untiltIdeal π R p f Q)

/-- If `R[1/π]` is a field, an element of `B_dR⁺` is a unit exactly when its image under Fontaine's
map is not zero. -/
theorem isUnit_iff_fontaineThetaBDeRhamPlus_ne_zero (x : B⁺) :
    IsUnit x ↔ fontaineThetaBDeRhamPlus π R p f Q C x ≠ 0 :=
  isUnit_iff_fontaineThetaBDeRhamPlus_ne_zero_of_surjective_of_fg π R p f Q C
    surjective_fontaineTheta_of_isIntegralPerfectoid (fg_untiltIdeal π R p f Q) x

include C in
/-- **`B_dR` is a field**, the fraction field of `B_dR⁺`, if `R[1/π]` is a field. -/
theorem isFractionRing_bDeRham : IsFractionRing B⁺ (BDeRham π R p f Q) := by
  have := isDomain_bDeRhamPlus π R p f Q C
  have := isDiscreteValuationRing_bDeRhamPlus π R p f Q C
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible B⁺
  exact ht.isLocalizationAway_iff_isFractionRing.1 (isLocalization_away_bDeRham
    ((maximalIdeal_bDeRhamPlus π R p f Q C).symm.trans ht.maximalIdeal_eq))

end Field

section PreValuationRing

variable [IsIntegralPerfectoid p R] [PreValuationRing R] [NeZero (algebraMap O R π)]

/-- `B_dR⁺` is a domain if `R` is a valuation ring in which `π` is not zero. -/
instance isDomain_bDeRhamPlus_of_preValuationRing : IsDomain B⁺ :=
  have ⟨_, _⟩ := IsIntegralPerfectoid.exists_isDomain_isLocalization_away_fractionRing p
    (NeZero.ne (algebraMap O R π))
  isDomain_bDeRhamPlus π R p f Q (FractionRing R)

/-- **`B_dR⁺` is a discrete valuation ring** if `R` is a valuation ring in which `π` is not zero,
such as the ring of integers of a perfectoid field over `O[1/π]`. -/
instance isDiscreteValuationRing_bDeRhamPlus_of_preValuationRing :
    IsDiscreteValuationRing B⁺ :=
  have ⟨_, _⟩ := IsIntegralPerfectoid.exists_isDomain_isLocalization_away_fractionRing p
    (NeZero.ne (algebraMap O R π))
  isDiscreteValuationRing_bDeRhamPlus π R p f Q (FractionRing R)

/-- `B_dR` is the fraction field of `B_dR⁺` if `R` is a valuation ring in which `π` is not zero. -/
instance isFractionRing_bDeRham_of_preValuationRing :
    IsFractionRing B⁺ (BDeRham π R p f Q) :=
  have ⟨_, _⟩ := IsIntegralPerfectoid.exists_isDomain_isLocalization_away_fractionRing p
    (NeZero.ne (algebraMap O R π))
  isFractionRing_bDeRham π R p f Q (FractionRing R)

end PreValuationRing

end TauCeti.RamifiedWittVector
