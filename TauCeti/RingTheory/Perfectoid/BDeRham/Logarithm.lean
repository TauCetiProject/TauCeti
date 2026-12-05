/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Valuation
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period
public import TauCeti.RingTheory.Ideal.AdicLogarithm
public import TauCeti.RingTheory.WittVector.PadicInt
public import TauCeti.RingTheory.Huber.ValuedField
public import TauCeti.NumberTheory.Padics.FractionField

/-!
# The logarithmic uniformizer in the native de Rham ring

For a primitive compatible system of roots of unity `ε` in the tilt of a complete perfectoid
field, this file constructs `t = log[ε]` in Mathlib's `BDeRhamPlus` by evaluating the formal
logarithm at `[ε] - 1`. Over an algebraically closed field of characteristic zero,
it proves that `t` is associated to the image of the cyclotomic kernel generator `ξ`,
that it generates the Fontaine kernel, and that it is nonzero and becomes a unit in
`BDeRham`. These statements supply the de Rham logarithmic period with which crystalline
logarithmic periods can be compared.

Evaluation uses the algebraic completeness of the defining Fontaine-kernel filtration.
No topology on either native period carrier is selected here.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994),
  §1.5.4 and §§2.3.3–2.3.4.
-/

public noncomputable section

open Ideal WittVector TauCeti.Perfectoid
open scoped NormedField Valued

namespace TauCeti

section General

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

/-- The native de Rham plus ring is a rational algebra: all nonzero `p`-adic integers
become units after inverting `p`. -/
instance bDeRhamPlusRatAlgebra : Algebra ℚ (BDeRhamPlus R p) := by
  let f := (toBDeRhamPlus R p).comp (TauCeti.WittVector.padicIntHom p (PreTilt R p))
  have hp : IsUnit (p : BDeRhamPlus R p) := by
    have h := (IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (p : WittVector p (PreTilt R p)))
        (p : WittVector p (PreTilt R p))).map
          (algebraMap (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p))
    simpa only [map_natCast] using h
  let g : ℚ_[p] →+* BDeRhamPlus R p := IsLocalization.lift
    (M := nonZeroDivisors ℤ_[p]) (g := f)
      (fun y ↦ PadicInt.isUnit_map_of_ne_zero f hp (nonZeroDivisors.coe_ne_zero y))
  exact (g.comp (algebraMap ℚ ℚ_[p])).toAlgebra

/-- The native plus carrier is complete and separated for its extended Fontaine kernel
when the localized Fontaine kernel is finitely generated. -/
theorem bDeRhamPlus_isAdicComplete
    (hfg : (RingHom.ker (fontaineThetaInvertP R p)).FG) :
    IsAdicComplete (RingHom.ker (fontaineThetaBDeRhamPlus R p)) (BDeRhamPlus R p) := by
  have h := AdicCompletion.isAdicComplete_self (RingHom.ker (fontaineThetaInvertP R p)) hfg
  rw [← AdicCompletion.ker_evalOneₐ_eq_map _ hfg, ← ker_fontaineThetaBDeRhamPlus R p] at h
  exact h

end General

section PerfectoidField

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C]
  [IsUltrametricDist C] [CompleteSpace C] [IsPerfectoidTateRing p C]
  [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (span {(p : 𝒪[C])}) (𝒪[C])]

local notation "B" => BDeRhamPlus (𝒪[C]) p
local notation "J" => RingHom.ker (fontaineThetaBDeRhamPlus (𝒪[C]) p)

/-- The native plus carrier over a complete perfectoid field is complete for its
Fontaine kernel. -/
instance bDeRhamPlusIsAdicComplete : IsAdicComplete J B := by
  obtain ⟨a, -, -, ha⟩ :=
    Huber.IsRingOfIntegralElements.exists_isDistinguished_mem_nonZeroDivisors_ker_fontaineTheta
      (p := p) (Huber.isRingOfIntegralElements_integer C)
  apply bDeRhamPlus_isAdicComplete
  rw [ker_fontaineThetaInvertP_eq_span _ _ ha]
  exact Submodule.fg_span_singleton _

end PerfectoidField

end TauCeti

namespace PreTilt

open TauCeti

section PerfectoidField

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C]
  [IsUltrametricDist C] [CompleteSpace C] [IsPerfectoidTateRing p C]
  [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (span {(p : 𝒪[C])}) (𝒪[C])]
  (ε : PreTilt (𝒪[C]) p)
  (hε : IsPrimitiveRoot
    (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)

local notation "B" => BDeRhamPlus (𝒪[C]) p
local notation "J" => RingHom.ker (fontaineThetaBDeRhamPlus (𝒪[C]) p)
local notation "μ" => Perfectoid.mu p ε
local notation "ξ" => Perfectoid.xi p ε

/-- The de Rham logarithmic period `t = log[ε]`, in the native `BDeRhamPlus` carrier. -/
def bDeRhamLogarithm : B :=
  (J).adicLogOneAdd ⟨toBDeRhamPlus (𝒪[C]) p μ, by
    simp only [RingHom.mem_ker, fontaineThetaBDeRhamPlus_toBDeRhamPlus,
      PreTilt.fontaineTheta_mu_eq_zero ε (PreTilt.untilt_eq_one_of_isPrimitiveRoot ε hε), map_zero]⟩

/-- The de Rham logarithm is evaluation of the formal series `log(1 + X)` at `[ε] - 1`. -/
theorem bDeRhamLogarithm_def (hμ : toBDeRhamPlus (𝒪[C]) p μ ∈ J) :
    bDeRhamLogarithm ε hε =
      PowerSeries.adicEval₂Hom (algebraMap ℚ B) J hμ (PowerSeries.log ℚ) := by
  exact Ideal.adicLogOneAdd_def _ _

/-- The de Rham logarithm differs from the image of `[ε] - 1` by a unit factor. -/
theorem associated_bDeRhamLogarithm_mu :
    Associated (bDeRhamLogarithm ε hε) (toBDeRhamPlus (𝒪[C]) p μ) :=
  (J).associated_adicLogOneAdd _

/-- The de Rham logarithm lies in Fontaine's kernel. -/
@[simp]
theorem fontaineThetaBDeRhamPlus_bDeRhamLogarithm :
    fontaineThetaBDeRhamPlus (𝒪[C]) p (bDeRhamLogarithm ε hε) = 0 :=
  (J).adicLogOneAdd_mem _

/-- To first order in the Fontaine kernel, the logarithmic period is `[ε] - 1`. -/
theorem bDeRhamLogarithm_sub_mu_mem_sq :
    bDeRhamLogarithm ε hε - toBDeRhamPlus (𝒪[C]) p μ ∈ J ^ 2 :=
  (J).adicLogOneAdd_sub_mem_sq _

variable [CharZero C] [IsAlgClosed C]

omit [CompleteSpace C] [IsPerfectoidTateRing p C] in
include hε in
/-- The image of `φ⁻¹([ε] - 1)` is a unit of the native de Rham plus ring. -/
theorem isUnit_toBDeRhamPlus_frobeniusEquiv_symm_mu :
    IsUnit (toBDeRhamPlus (𝒪[C]) p
      ((_root_.WittVector.frobeniusEquiv p (PreTilt (𝒪[C]) p)).symm μ)) := by
  obtain ⟨hD, hV⟩ :=
    bDeRhamPlus_isDiscreteValuationRing p C (NormedField.valuation (K := C)).valuationSubring
  have : IsDomain B := hD
  have : IsDiscreteValuationRing B := hV
  have hm : IsLocalRing.maximalIdeal B = J :=
    maximalIdeal_bDeRhamPlus p C (NormedField.valuation (K := C)).valuationSubring
  rw [← IsLocalRing.notMem_maximalIdeal, hm,
    RingHom.mem_ker, fontaineThetaBDeRhamPlus_toBDeRhamPlus]
  have hp0 : (p : 𝒪[C]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hinj := IsLocalization.injective (Localization.Away (p : 𝒪[C]))
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hp0))
  exact fun h ↦ PreTilt.fontaineTheta_frobeniusEquiv_symm_mu_ne_zero ε
    (hε.ne_one (Fact.out : p.Prime).one_lt)
      (hinj (by simpa only [map_zero] using h))

/-- The logarithmic period is associated to the cyclotomic Fontaine-kernel generator. -/
theorem associated_bDeRhamLogarithm_xi :
    Associated (bDeRhamLogarithm ε hε) (toBDeRhamPlus (𝒪[C]) p ξ) := by
  apply (associated_bDeRhamLogarithm_mu ε hε).trans
  rw [mu_eq_xi_mul_frobeniusEquiv_symm, map_mul]
  exact (associated_mul_unit_right _ _
    (isUnit_toBDeRhamPlus_frobeniusEquiv_symm_mu ε hε)).symm

/-- The logarithmic period generates Fontaine's kernel on the native plus ring. -/
theorem ker_fontaineThetaBDeRhamPlus_eq_span_logarithm :
    J = span {bDeRhamLogarithm ε hε} := by
  obtain ⟨hD, -⟩ :=
    bDeRhamPlus_isDiscreteValuationRing p C (NormedField.valuation (K := C)).valuationSubring
  have : IsDomain B := hD
  rw [ker_fontaineThetaBDeRhamPlus_eq_span _ _ (PreTilt.ker_fontaineTheta_eq_span_xi ε hε)]
  exact span_singleton_eq_span_singleton.mpr (associated_bDeRhamLogarithm_xi ε hε).symm

/-- The logarithmic period is a uniformizer of the native de Rham plus ring. -/
theorem irreducible_bDeRhamLogarithm : Irreducible (bDeRhamLogarithm ε hε) := by
  obtain ⟨hD, hV⟩ :=
    bDeRhamPlus_isDiscreteValuationRing p C (NormedField.valuation (K := C)).valuationSubring
  have : IsDomain B := hD
  have : IsDiscreteValuationRing B := hV
  have hm : IsLocalRing.maximalIdeal B = J :=
    maximalIdeal_bDeRhamPlus p C (NormedField.valuation (K := C)).valuationSubring
  have heq : IsLocalRing.maximalIdeal B = span {bDeRhamLogarithm ε hε} := by
    rw [hm,
      ker_fontaineThetaBDeRhamPlus_eq_span_logarithm ε hε]
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr heq

/-- The de Rham logarithmic period is nonzero. -/
theorem bDeRhamLogarithm_ne_zero : bDeRhamLogarithm ε hε ≠ 0 :=
  (irreducible_bDeRhamLogarithm ε hε).ne_zero

/-- The logarithmic period becomes invertible in the native de Rham localization. -/
theorem isUnit_algebraMap_bDeRhamLogarithm :
    IsUnit (algebraMap B (BDeRham (𝒪[C]) p) (bDeRhamLogarithm ε hε)) := by
  have h := (associated_bDeRhamLogarithm_xi ε hε).map (algebraMap B (BDeRham (𝒪[C]) p))
  exact h.isUnit_iff.mpr (isUnit_algebraMap_toBDeRhamPlus _ _
    (PreTilt.ker_fontaineTheta_eq_span_xi ε hε))

end PerfectoidField

end PreTilt
