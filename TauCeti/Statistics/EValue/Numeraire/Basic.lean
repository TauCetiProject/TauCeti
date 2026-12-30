/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Rémy Degenne
-/
module

public import TauCeti.MeasureTheory.Integral.EReal.Basic
public import TauCeti.Statistics.EValue.Class
public import TauCeti.Statistics.EValue.Utility.Log
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Data.EReal.Operations

/-!
# Numeraires

Let `𝓔` be a set of functions with values in `[0, ∞]`, for example the e-variables for a set of
measures, let `P` be a measure, the alternative, and let `U` be a utility of an e-value. A
*numeraire* for `U`, `𝓔` and `P` is an element `X` of `𝓔` which satisfies the first-order condition
for the maximality of the expected utility `∫ U(X) dP` in `𝓔`: for every `Y ∈ 𝓔`, the extended
integral `∫ U'(X) (Y - X) dP` is at most `0`, and is not `-∞`. The value `-∞` is excluded because
the extended integral `MeasureTheory.erealIntegral` takes it as soon as the integral of the negative
part is infinite, whatever that of the positive part is.

The condition is linear in `Y`, and it implies that `X` has the greatest expected utility in `𝓔`,
also if this greatest value is infinite. For the logarithm and a finite measure `P`, it says that
the integral of `Y / X` is at most `P {X ≠ 0 ∧ X ≠ ∞}` for every `Y ∈ 𝓔`. For a probability measure
`P` and the e-variables for a set of measures of mass at most `1`, this is the numeraire e-variable
of Larsson, Ramdas and Ruf.

## Main definitions

* `TauCeti.IsNumeraireFor U X 𝓔 P`: `X` is a numeraire for the utility `U`, the set `𝓔` of functions
  and the measure `P`.
* `TauCeti.IsNumeraire X S P`: `X` is a numeraire for the logarithm and the e-variables for `S`.

## Main statements

* `TauCeti.IsNumeraireFor.erealIntegral_le`, `TauCeti.IsNumeraireFor.iSup_erealIntegral_eq`: a
  numeraire has the greatest expected utility.
* `TauCeti.IsNumeraireFor.ae_unique`: if the derivative of `U` is strictly antitone, two numeraires
  are equal almost everywhere.
* `TauCeti.IsNumeraireFor.ae_eq_zero_of_eq_zero`, `TauCeti.IsNumeraireFor.ae_ne_zero`,
  `TauCeti.IsNumeraireFor.ae_eq_top_of_eq_top`: the zeros and the infinite values of a numeraire.
* `TauCeti.isNumeraireFor_iff_of_one_mem`: if `1 ∈ 𝓔` and `P` is finite, the first-order condition
  in terms of the integrals of `U'(X) Y` and `U'(X) X`, which are in `[0, ∞]`.
* `TauCeti.isNumeraireFor_log_iff`, `TauCeti.isNumeraireFor_log_iff_lintegral_div_self`,
  `TauCeti.isNumeraire_iff`: the numeraires for the logarithm, by the integrals of ratios.
* `TauCeti.isNumeraireFor_one_iff`: when the constant `1` is a numeraire.
* `TauCeti.isNumeraire_rnDeriv`: for one law `Q` and a probability measure `P ≪ Q`, the likelihood
  ratio `dP/dQ` is a numeraire.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2025 Rémy Degenne:
file `Statlib/EValues/Numeraire.lean` by Rémy Degenne, declarations `IsNumeraireFor`,
`IsNumeraireFor.congr`, `IsNumeraireFor.subset`, `IsNumeraireFor.eintegral_utility_le`,
`IsNumeraireFor.ae_eq_top_of_eq_top`, `IsNumeraireFor.ae_ne_zero`, `IsNumeraireFor.ae_ne_top`,
`IsNumeraireFor.ae_unique`, `isNumeraireFor_iff`, `isNumeraireFor_of_ae_eq_top`,
`isNumeraireFor_one_iff_isEVar`, `isLogNumeraireFor_iff`, `IsNumeraire`, `isNumeraire_iff`,
`isNumeraire_one` and `IsNumeraire.eintegral_log_div_nonpos`. The integrability of `U'(X) X`, the
characterization `isNumeraireFor_iff_of_one_mem` and the numeraire of a single law are new.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {P Q : Measure 𝓧} {S : Set (Measure 𝓧)}
  {𝓔 𝓕 : Set (𝓧 → ℝ≥0∞)} {U : EVarUtility} {X Y : 𝓧 → ℝ≥0∞}

/-- A numeraire of a set `𝓔` of functions, for the utility `U` and the measure `P`: an element `X`
of `𝓔` which satisfies the first-order condition of optimality, `∫ U'(X) (Y - X) dP ≤ 0` for every
`Y ∈ 𝓔`. The integral must not be `-∞`, which is also the value of the extended integral of a
function whose positive and negative parts both have infinite integrals. -/
structure IsNumeraireFor (U : EVarUtility) (X : 𝓧 → ℝ≥0∞) (𝓔 : Set (𝓧 → ℝ≥0∞)) (P : Measure 𝓧) :
    Prop where
  /-- A numeraire is in the set of functions. -/
  mem : X ∈ 𝓔
  /-- The first-order condition has a meaning: the integral is not `-∞`. -/
  erealIntegral_ne_bot ⦃Y : 𝓧 → ℝ≥0∞⦄ (hY : Y ∈ 𝓔) :
    erealIntegral P (fun ω ↦ U.deriv (X ω) * ((Y ω : EReal) - X ω)) ≠ ⊥
  /-- The first-order condition of optimality. -/
  erealIntegral_nonpos ⦃Y : 𝓧 → ℝ≥0∞⦄ (hY : Y ∈ 𝓔) :
    erealIntegral P (fun ω ↦ U.deriv (X ω) * ((Y ω : EReal) - X ω)) ≤ 0

/-- A numeraire e-variable: a numeraire of the e-variables for `S`, for the logarithm. For a finite
measure `P`, it is characterized by integrals of ratios in `TauCeti.isNumeraire_iff`. -/
abbrev IsNumeraire (X : 𝓧 → ℝ≥0∞) (S : Set (Measure 𝓧)) (P : Measure 𝓧) : Prop :=
  IsNumeraireFor .log X {Y | IsEVar Y S} P

/-! ### The first-order term -/

/-- The first-order term `U'(X) (Y - X)` is almost everywhere measurable. -/
private theorem aemeasurable_deriv_mul_sub (U : EVarUtility) (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) :
    AEMeasurable (fun ω ↦ U.deriv (X ω) * ((Y ω : EReal) - X ω)) P := by
  simp_rw [sub_eq_add_neg]
  exact (U.continuous_deriv.measurable.comp_aemeasurable hX).mul
    (hY.coe_ereal_ennreal.add hX.coe_ereal_ennreal.neg)

/-- `U'(X)`, as a function with values in `[0, ∞]`, is almost everywhere measurable. -/
private theorem aemeasurable_toENNReal_deriv (U : EVarUtility) (hX : AEMeasurable X P) :
    AEMeasurable (fun ω ↦ (U.deriv (X ω)).toENNReal) P :=
  (U.continuous_deriv.measurable.comp_aemeasurable hX).ereal_toENNReal

/-- The positive part of the first-order term, computed in `[0, ∞]`. -/
private theorem toENNReal_deriv_mul_sub (U : EVarUtility) (x y : ℝ≥0∞) :
    (U.deriv x * ((y : EReal) - x)).toENNReal =
      (U.deriv x).toENNReal * y - (U.deriv x).toENNReal * x := by
  rw [U.deriv_mul_sub_eq, EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _), EReal.toENNReal_coe,
    EReal.toENNReal_coe]

/-- The negative part of the first-order term, computed in `[0, ∞]`. -/
private theorem toENNReal_neg_deriv_mul_sub (U : EVarUtility) {x : ℝ≥0∞}
    (hx : (U.deriv x).toENNReal * x ≠ ∞) (y : ℝ≥0∞) :
    (-(U.deriv x * ((y : EReal) - x))).toENNReal =
      (U.deriv x).toENNReal * x - (U.deriv x).toENNReal * y := by
  rw [U.deriv_mul_sub_eq, EReal.neg_sub (.inl (EReal.coe_ennreal_ne_bot _))
    (.inr (EReal.coe_ennreal_eq_top_iff.not.2 hx)), add_comm, ← sub_eq_add_neg,
    EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _), EReal.toENNReal_coe, EReal.toENNReal_coe]

/-- The product `U'(x) x` is at most the absolute value of the first-order term `U'(x) (1 - x)`, up
to a constant: this is a bound by the positive part for `x ≤ 1 / 2`, and by the negative part and
`U'(1 / 2)` for `x ≥ 1 / 2`. -/
private theorem deriv_mul_self_le (U : EVarUtility) (x : ℝ≥0∞) :
    (U.deriv x).toENNReal * x ≤ (U.deriv x * (((1 : ℝ≥0∞) : EReal) - x)).toENNReal +
      (-(U.deriv x * (((1 : ℝ≥0∞) : EReal) - x))).toENNReal + (U.deriv 2⁻¹).toENNReal := by
  rcases le_total x 2⁻¹ with hx | hx
  · rcases eq_or_ne x 0 with rfl | hx0
    · simp
    have hu : (U.deriv x).toENNReal ≠ ∞ := by simpa using U.deriv_ne_top hx0
    rw [add_assoc, toENNReal_deriv_mul_sub]
    refine le_add_right (ENNReal.le_sub_of_add_le_right
      (ENNReal.mul_ne_top hu (ne_top_of_le_ne_top (by simp) hx)) ?_)
    rw [← mul_add, ← ENNReal.inv_two_add_inv_two]
    gcongr
  · by_cases h : (U.deriv x).toENNReal * x = ∞
    · rw [U.deriv_mul_sub_eq, h]
      simp
    rw [toENNReal_neg_deriv_mul_sub U h, mul_one, add_assoc]
    refine le_add_left ((le_tsub_add (a := (U.deriv x).toENNReal)).trans ?_)
    gcongr
    exact EReal.toENNReal_le_toENNReal (U.antitone_deriv hx)

/-- The integral of the negative part of the first-order term. -/
private theorem lintegral_toENNReal_neg_deriv_mul_sub (hX : AEMeasurable X P)
    (h : ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P ≠ ∞) (Y : 𝓧 → ℝ≥0∞) :
    ∫⁻ ω, (-(U.deriv (X ω) * ((Y ω : EReal) - X ω))).toENNReal ∂P =
      ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω - (U.deriv (X ω)).toENNReal * Y ω ∂P :=
  lintegral_congr_ae <| (ae_lt_top' ((aemeasurable_toENNReal_deriv U hX).mul hX) h).mono
    fun ω hω ↦ toENNReal_neg_deriv_mul_sub U hω.ne (Y ω)

/-- The integral of the first-order term is not `-∞` if `U'(X) X` has a finite integral. -/
private theorem erealIntegral_deriv_mul_sub_ne_bot (hX : AEMeasurable X P)
    (h : ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P ≠ ∞) (Y : 𝓧 → ℝ≥0∞) :
    erealIntegral P (fun ω ↦ U.deriv (X ω) * ((Y ω : EReal) - X ω)) ≠ ⊥ := by
  rw [Ne, erealIntegral_eq_bot_iff, lintegral_toENNReal_neg_deriv_mul_sub hX h]
  exact ne_top_of_le_ne_top h (lintegral_mono fun _ ↦ tsub_le_self)

/-- The sign of the integral of the first-order term, if `U'(X) X` has a finite integral. -/
private theorem erealIntegral_deriv_mul_sub_nonpos_iff (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (h : ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P ≠ ∞) :
    erealIntegral P (fun ω ↦ U.deriv (X ω) * ((Y ω : EReal) - X ω)) ≤ 0 ↔
      ∫⁻ ω, (U.deriv (X ω)).toENNReal * Y ω ∂P ≤ ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P := by
  have hU := aemeasurable_toENNReal_deriv U hX
  rw [erealIntegral_def, EReal.sub_nonpos, EReal.coe_ennreal_le_coe_ennreal_iff,
    lintegral_toENNReal_neg_deriv_mul_sub hX h]
  simp_rw [toENNReal_deriv_mul_sub]
  set a : 𝓧 → ℝ≥0∞ := fun ω ↦ (U.deriv (X ω)).toENNReal * Y ω
  set b : 𝓧 → ℝ≥0∞ := fun ω ↦ (U.deriv (X ω)).toENNReal * X ω
  have hsum : ∫⁻ ω, a ω - b ω ∂P + ∫⁻ ω, b ω ∂P = ∫⁻ ω, b ω - a ω ∂P + ∫⁻ ω, a ω ∂P := by
    have ha : AEMeasurable a P := hU.mul hY
    have hb : AEMeasurable b P := hU.mul hX
    rw [← lintegral_add_right' _ hb, ← lintegral_add_right' _ ha]
    simp_rw [tsub_add_eq_max, max_comm]
  have hfin : ∫⁻ ω, b ω - a ω ∂P ≠ ∞ := ne_top_of_le_ne_top h (lintegral_mono fun _ ↦ tsub_le_self)
  constructor <;> intro hle
  · rw [← ENNReal.add_le_add_iff_left hfin, ← hsum]
    gcongr
  · rw [← ENNReal.add_le_add_iff_right h, hsum]
    gcongr

namespace IsNumeraireFor

/-! ### First properties -/

/-- An element of `𝓔` which is almost everywhere equal to a numeraire is a numeraire. -/
theorem congr_ae (hX : IsNumeraireFor U X 𝓔 P) (hY : Y ∈ 𝓔) (hYX : Y =ᵐ[P] X) :
    IsNumeraireFor U Y 𝓔 P := by
  have h (Z : 𝓧 → ℝ≥0∞) : erealIntegral P (fun ω ↦ U.deriv (Y ω) * ((Z ω : EReal) - Y ω)) =
      erealIntegral P (fun ω ↦ U.deriv (X ω) * ((Z ω : EReal) - X ω)) :=
    erealIntegral_congr_ae (hYX.mono fun ω hω ↦ by simp only [hω])
  exact ⟨hY, fun Z hZ ↦ h Z ▸ hX.erealIntegral_ne_bot hZ, fun Z hZ ↦
    h Z ▸ hX.erealIntegral_nonpos hZ⟩

/-- A numeraire of a set of functions is a numeraire of every smaller set which contains it. -/
theorem anti (hX : IsNumeraireFor U X 𝓔 P) (h𝓕 : 𝓕 ⊆ 𝓔) (hX𝓕 : X ∈ 𝓕) : IsNumeraireFor U X 𝓕 P :=
  ⟨hX𝓕, fun _ hY ↦ hX.erealIntegral_ne_bot (h𝓕 hY), fun _ hY ↦ hX.erealIntegral_nonpos (h𝓕 hY)⟩

/-- The first-order condition in terms of the positive and negative parts. -/
private theorem lintegral_toENNReal_le (hX : IsNumeraireFor U X 𝓔 P) (hY : Y ∈ 𝓔) :
    ∫⁻ ω, (U.deriv (X ω) * ((Y ω : EReal) - X ω)).toENNReal ∂P ≤
      ∫⁻ ω, (-(U.deriv (X ω) * ((Y ω : EReal) - X ω))).toENNReal ∂P := by
  simpa [erealIntegral_def, EReal.sub_nonpos] using hX.erealIntegral_nonpos hY

/-- The first-order term is almost everywhere not `-∞`. -/
theorem ae_deriv_mul_sub_ne_bot (hX : IsNumeraireFor U X 𝓔 P) (hY : Y ∈ 𝓔)
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P) :
    ∀ᵐ ω ∂P, U.deriv (X ω) * ((Y ω : EReal) - X ω) ≠ ⊥ :=
  ae_ne_bot_of_erealIntegral_ne_bot (aemeasurable_deriv_mul_sub U hX_meas hY_meas)
    (hX.erealIntegral_ne_bot hY)

/-- The first-order term is almost everywhere not `∞`. -/
theorem ae_deriv_mul_sub_ne_top (hX : IsNumeraireFor U X 𝓔 P) (hY : Y ∈ 𝓔)
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P) :
    ∀ᵐ ω ∂P, U.deriv (X ω) * ((Y ω : EReal) - X ω) ≠ ⊤ := by
  have h := ne_top_of_le_ne_top (erealIntegral_eq_bot_iff.not.1 (hX.erealIntegral_ne_bot hY))
    (hX.lintegral_toENNReal_le hY)
  filter_upwards [ae_lt_top' (aemeasurable_deriv_mul_sub U hX_meas hY_meas).ereal_toENNReal h]
    with ω hω htop
  simp [htop] at hω

/-! ### Optimality -/

/-- **Optimality of a numeraire**: its expected utility is the greatest one in `𝓔`. -/
theorem erealIntegral_le (hX : IsNumeraireFor U X 𝓔 P) (hY : Y ∈ 𝓔) (hX_meas : AEMeasurable X P)
    (hY_meas : AEMeasurable Y P) :
    erealIntegral P (fun ω ↦ U (Y ω)) ≤ erealIntegral P (fun ω ↦ U (X ω)) := by
  by_cases hbot : erealIntegral P (fun ω ↦ U (Y ω)) = ⊥
  · exact hbot ▸ bot_le
  have hd := aemeasurable_deriv_mul_sub U hX_meas hY_meas
  have hUX : AEMeasurable (fun ω ↦ U (X ω)) P :=
    (map_continuous U).measurable.comp_aemeasurable hX_meas
  have hUY : AEMeasurable (fun ω ↦ U (Y ω)) P :=
    (map_continuous U).measurable.comp_aemeasurable hY_meas
  have hd' : AEMeasurable
      (fun ω ↦ (-(U.deriv (X ω) * ((Y ω : EReal) - X ω))).toENNReal) P := hd.neg.ereal_toENNReal
  have hUY' : AEMeasurable (fun ω ↦ (-U (Y ω)).toENNReal) P := hUY.neg.ereal_toENNReal
  have hd_bot := hX.ae_deriv_mul_sub_ne_bot hY hX_meas hY_meas
  have hd_top := hX.ae_deriv_mul_sub_ne_top hY hX_meas hY_meas
  have hd_neg := erealIntegral_eq_bot_iff.not.1 (hX.erealIntegral_ne_bot hY)
  -- Integrate the tangent inequality at `X`, in terms of positive and negative parts.
  have h : ∫⁻ ω, (U (Y ω)).toENNReal ∂P + ∫⁻ ω, (-U (X ω)).toENNReal ∂P +
        ∫⁻ ω, (-(U.deriv (X ω) * ((Y ω : EReal) - X ω))).toENNReal ∂P ≤
      ∫⁻ ω, (U (X ω)).toENNReal ∂P + ∫⁻ ω, (U.deriv (X ω) * ((Y ω : EReal) - X ω)).toENNReal ∂P +
        ∫⁻ ω, (-U (Y ω)).toENNReal ∂P := by
    rw [← lintegral_add_left' hUY.ereal_toENNReal, ← lintegral_add_right' _ hd',
      ← lintegral_add_left' hUX.ereal_toENNReal, ← lintegral_add_right' _ hUY']
    refine lintegral_mono_ae ?_
    filter_upwards [hd_bot, hd_top] with ω h₁ h₂
    exact EReal.toENNReal_add_toENNReal_neg_le_of_le_add
      (U.le_add_deriv_mul_sub (.inr h₂) (.inr h₁))
  have hd_le := hX.lintegral_toENNReal_le hY
  have hUX_neg : ∫⁻ ω, (-U (X ω)).toENNReal ∂P ≠ ∞ := by
    have hUY_neg := erealIntegral_eq_bot_iff.not.1 hbot
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hUY_neg, ne_top_of_le_ne_top hd_neg hd_le⟩)
      ((lintegral_mono_ae ?_).trans_eq (lintegral_add_left' hUY' _))
    filter_upwards [hd_bot, hd_top] with ω h₁ h₂
    refine (EReal.toENNReal_le_toENNReal ?_).trans EReal.toENNReal_add_le
    rw [← EReal.neg_sub (.inr h₁) (.inr h₂), EReal.neg_le_neg_iff]
    exact EReal.sub_le_of_le_add (U.le_add_deriv_mul_sub (.inr h₂) (.inr h₁))
  rw [erealIntegral_def, erealIntegral_def,
    EReal.coe_ennreal_sub_le_coe_ennreal_sub_iff (.inl hUX_neg)]
  refine (ENNReal.add_le_add_iff_right hd_neg).1 (h.trans ?_)
  rw [add_right_comm]
  gcongr

/-- The expected utility of a numeraire is the supremum of the expected utilities in `𝓔`. -/
theorem iSup_erealIntegral_eq (hX : IsNumeraireFor U X 𝓔 P)
    (h𝓔 : ∀ ⦃Y⦄, Y ∈ 𝓔 → AEMeasurable Y P) :
    ⨆ Y ∈ 𝓔, erealIntegral P (fun ω ↦ U (Y ω)) = erealIntegral P (fun ω ↦ U (X ω)) :=
  le_antisymm (iSup₂_le fun _ hY ↦ hX.erealIntegral_le hY (h𝓔 hX.mem) (h𝓔 hY))
    (le_iSup₂ (f := fun Y _ ↦ erealIntegral P (fun ω ↦ U (Y ω))) X hX.mem)

/-! ### Uniqueness -/

/-- **Uniqueness of the numeraire**: if the derivative of the utility is strictly antitone on
`[0, ∞)`, two numeraires are equal almost everywhere. -/
theorem ae_unique (hX : IsNumeraireFor U X 𝓔 P) (hY : IsNumeraireFor U Y 𝓔 P)
    (hU : StrictAntiOn U.deriv (Iio ∞)) (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P) :
    X =ᵐ[P] Y := by
  have hU' : StrictAnti U.deriv :=
    U.strictAnti_deriv_of_strictAntiOn (hU.mono Ioo_subset_Iio_self)
  -- The sum of the two first-order terms is nonnegative, and has a nonpositive integral.
  have hf := aemeasurable_deriv_mul_sub U hX_meas hY_meas
  have hg := aemeasurable_deriv_mul_sub U hY_meas hX_meas
  have hf_bot := hX.erealIntegral_ne_bot hY.mem
  have hg_bot := hY.erealIntegral_ne_bot hX.mem
  have hf_top := ne_top_of_le_ne_top EReal.zero_ne_top (hX.erealIntegral_nonpos hY.mem)
  have hg_top := ne_top_of_le_ne_top EReal.zero_ne_top (hY.erealIntegral_nonpos hX.mem)
  have hf_le := hX.erealIntegral_nonpos hY.mem
  have hg_le := hY.erealIntegral_nonpos hX.mem
  rw [erealIntegral_eq_integral_toReal hf hf_bot hf_top, EReal.coe_nonpos] at hf_le
  rw [erealIntegral_eq_integral_toReal hg hg_bot hg_top, EReal.coe_nonpos] at hg_le
  have hf_int := integrable_toReal_of_erealIntegral_ne_bot_of_ne_top hf hf_bot hf_top
  have hg_int := integrable_toReal_of_erealIntegral_ne_bot_of_ne_top hg hg_bot hg_top
  have hbot := hX.ae_deriv_mul_sub_ne_bot hY.mem hX_meas hY_meas
  have hbot' := hY.ae_deriv_mul_sub_ne_bot hX.mem hY_meas hX_meas
  have hreal : ∀ᵐ ω ∂P, (((U.deriv (X ω) * ((Y ω : EReal) - X ω)).toReal +
      (U.deriv (Y ω) * ((X ω : EReal) - Y ω)).toReal : ℝ) : EReal) =
      U.deriv (X ω) * ((Y ω : EReal) - X ω) + U.deriv (Y ω) * ((X ω : EReal) - Y ω) := by
    filter_upwards [hbot, hbot', hX.ae_deriv_mul_sub_ne_top hY.mem hX_meas hY_meas,
      hY.ae_deriv_mul_sub_ne_top hX.mem hY_meas hX_meas] with ω h₁ h₂ h₃ h₄
    rw [EReal.coe_add, EReal.coe_toReal h₃ h₁, EReal.coe_toReal h₄ h₂]
  have hnonneg : 0 ≤ᵐ[P] fun ω ↦ (U.deriv (X ω) * ((Y ω : EReal) - X ω)).toReal +
      (U.deriv (Y ω) * ((X ω : EReal) - Y ω)).toReal := by
    filter_upwards [hbot, hbot', hreal] with ω h₁ h₂ h₃
    exact EReal.coe_nonneg.1 (h₃ ▸ U.deriv_mul_sub_add_deriv_mul_sub_nonneg h₁ h₂)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hnonneg (hf_int.add hg_int)).1
    (le_antisymm (by rw [integral_add hf_int hg_int]; linarith) (integral_nonneg_of_ae hnonneg))
  filter_upwards [hbot, hbot', hreal, hzero] with ω h₁ h₂ h₃ h₄
  by_contra hne
  have hpos := U.deriv_mul_sub_add_deriv_mul_sub_pos (hU'.injective.ne hne) h₁ h₂
  rw [← h₃, h₄] at hpos
  simp at hpos

/-! ### Zeros and infinite values -/

/-- If `U'(0) = ∞`, every element of `𝓔` vanishes almost everywhere where a numeraire does. -/
theorem ae_eq_zero_of_eq_zero (hX : IsNumeraireFor U X 𝓔 P) (hU : U.deriv 0 = ⊤) (hY : Y ∈ 𝓔)
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P) :
    ∀ᵐ ω ∂P, X ω = 0 → Y ω = 0 := by
  filter_upwards [hX.ae_deriv_mul_sub_ne_top hY hX_meas hY_meas] with ω hω hX0
  by_contra hY0
  rw [hX0, hU, EReal.coe_ennreal_zero, sub_zero,
    EReal.top_mul_of_pos (EReal.coe_ennreal_pos.2 (pos_iff_ne_zero.2 hY0))] at hω
  exact hω rfl

/-- If `U'(0) = ∞` and `1 ∈ 𝓔`, a numeraire is almost everywhere positive. -/
theorem ae_ne_zero (hX : IsNumeraireFor U X 𝓔 P) (hU : U.deriv 0 = ⊤) (h𝓔 : 1 ∈ 𝓔)
    (hX_meas : AEMeasurable X P) : ∀ᵐ ω ∂P, X ω ≠ 0 :=
  (hX.ae_eq_zero_of_eq_zero hU h𝓔 hX_meas aemeasurable_const).mono fun _ h h0 ↦
    one_ne_zero (h h0)

/-- If `U' > 0` on `[0, ∞)`, a numeraire is infinite almost everywhere where another element of `𝓔`
is. -/
theorem ae_eq_top_of_eq_top (hX : IsNumeraireFor U X 𝓔 P) (hU : ∀ x ≠ ∞, 0 < U.deriv x)
    (hY : Y ∈ 𝓔) (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P) :
    ∀ᵐ ω ∂P, Y ω = ∞ → X ω = ∞ := by
  filter_upwards [hX.ae_deriv_mul_sub_ne_top hY hX_meas hY_meas] with ω hω hY_top
  by_contra hX_top
  rw [hY_top, EReal.coe_ennreal_top, EReal.top_sub (by simpa using hX_top),
    EReal.mul_top_of_pos (hU _ hX_top)] at hω
  exact hω rfl

/-- If `U'(∞) ≠ 0`, a numeraire is almost everywhere finite. -/
theorem ae_ne_top (hX : IsNumeraireFor U X 𝓔 P) (hU : U.deriv ∞ ≠ 0) (hX_meas : AEMeasurable X P) :
    ∀ᵐ ω ∂P, X ω ≠ ∞ := by
  filter_upwards [hX.ae_deriv_mul_sub_ne_bot hX.mem hX_meas hX_meas] with ω hω hX_top
  rw [hX_top] at hω
  exact hU (U.deriv_top_mul_sub_top_ne_bot_iff.1 hω)

/-! ### The first-order condition in terms of integrals in `[0, ∞]` -/

/-- If `1 ∈ 𝓔` and `P` is a finite measure, `U'(X) X` has a finite integral for a numeraire `X`. -/
theorem lintegral_deriv_mul_self_ne_top [IsFiniteMeasure P] (hX : IsNumeraireFor U X 𝓔 P)
    (h𝓔 : 1 ∈ 𝓔) (hX_meas : AEMeasurable X P) :
    ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P ≠ ∞ := by
  have hd := aemeasurable_deriv_mul_sub U hX_meas (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have hneg := erealIntegral_eq_bot_iff.not.1 (hX.erealIntegral_ne_bot h𝓔)
  have hpos := ne_top_of_le_ne_top hneg (hX.lintegral_toENNReal_le h𝓔)
  have hc : (U.deriv 2⁻¹).toENNReal ≠ ∞ := by
    simpa [EReal.toENNReal_eq_top_iff] using U.deriv_ne_top (x := 2⁻¹) (by simp)
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ω ↦ deriv_mul_self_le U (X ω))
  rw [lintegral_add_right' _ aemeasurable_const, lintegral_add_left' hd.ereal_toENNReal]
  simpa [hc, ENNReal.mul_eq_top] using ⟨hpos, hneg⟩

/-- A numeraire `X` satisfies `∫ U'(X) Y dP ≤ ∫ U'(X) X dP` for every `Y ∈ 𝓔`, for the integrals in
`[0, ∞]`. The right side may be infinite. For the converse see `TauCeti.isNumeraireFor_iff`. -/
theorem lintegral_deriv_mul_le (hX : IsNumeraireFor U X 𝓔 P) (hY : Y ∈ 𝓔)
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P) :
    ∫⁻ ω, (U.deriv (X ω)).toENNReal * Y ω ∂P ≤ ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P := by
  by_cases h : ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P = ∞
  · exact h ▸ le_top
  · exact (erealIntegral_deriv_mul_sub_nonpos_iff hX_meas hY_meas h).1 (hX.erealIntegral_nonpos hY)

end IsNumeraireFor

/-- If `U'(X) X` has a finite integral, `X ∈ 𝓔` is a numeraire if and only if
`∫ U'(X) Y dP ≤ ∫ U'(X) X dP` for every `Y ∈ 𝓔`. -/
theorem isNumeraireFor_iff (h𝓔 : ∀ ⦃Y⦄, Y ∈ 𝓔 → AEMeasurable Y P)
    (h : ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P ≠ ∞) :
    IsNumeraireFor U X 𝓔 P ↔ X ∈ 𝓔 ∧ ∀ ⦃Y⦄, Y ∈ 𝓔 →
      ∫⁻ ω, (U.deriv (X ω)).toENNReal * Y ω ∂P ≤ ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P :=
  ⟨fun hX ↦ ⟨hX.mem, fun _ hY ↦ hX.lintegral_deriv_mul_le hY (h𝓔 hX.mem) (h𝓔 hY)⟩,
    fun ⟨hX, hle⟩ ↦ ⟨hX, fun Y _ ↦ erealIntegral_deriv_mul_sub_ne_bot (h𝓔 hX) h Y, fun _ hY ↦
      (erealIntegral_deriv_mul_sub_nonpos_iff (h𝓔 hX) (h𝓔 hY) h).2 (hle hY)⟩⟩

/-- If `1 ∈ 𝓔` and `P` is a finite measure, `X ∈ 𝓔` is a numeraire if and only if `U'(X) X` has a
finite integral and `∫ U'(X) Y dP ≤ ∫ U'(X) X dP` for every `Y ∈ 𝓔`. -/
theorem isNumeraireFor_iff_of_one_mem [IsFiniteMeasure P]
    (h𝓔 : ∀ ⦃Y⦄, Y ∈ 𝓔 → AEMeasurable Y P) (h_one : 1 ∈ 𝓔) :
    IsNumeraireFor U X 𝓔 P ↔ X ∈ 𝓔 ∧ ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P ≠ ∞ ∧
      ∀ ⦃Y⦄, Y ∈ 𝓔 →
        ∫⁻ ω, (U.deriv (X ω)).toENNReal * Y ω ∂P ≤ ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P := by
  refine ⟨fun hX ↦ ?_, fun ⟨hX, h, hle⟩ ↦ (isNumeraireFor_iff h𝓔 h).2 ⟨hX, hle⟩⟩
  have h := hX.lintegral_deriv_mul_self_ne_top h_one (h𝓔 hX.mem)
  exact ⟨hX.mem, h, ((isNumeraireFor_iff h𝓔 h).1 hX).2⟩

/-- If `U'(∞) = 0`, an element of `𝓔` which is almost everywhere infinite is a numeraire. -/
theorem isNumeraireFor_of_ae_eq_top (hU : U.deriv ∞ = 0) (hX : X ∈ 𝓔) (hX_top : ∀ᵐ ω ∂P, X ω = ∞) :
    IsNumeraireFor U X 𝓔 P := by
  have h (Y : 𝓧 → ℝ≥0∞) : erealIntegral P (fun ω ↦ U.deriv (X ω) * ((Y ω : EReal) - X ω)) = 0 := by
    rw [erealIntegral_congr_ae (g := fun _ ↦ 0) (hX_top.mono fun ω hω ↦ by simp [hω, hU])]
    simp [erealIntegral_def]
  exact ⟨hX, fun Y _ ↦ by simp [h Y], fun Y _ ↦ (h Y).le⟩

/-! ### The constant `1` -/

/-- For a finite measure `P`, the constant `1` is a numeraire of a set `𝓔` which contains it if and
only if `U'(1) = 0` or the integral of every element of `𝓔` is at most the mass of `P`. -/
theorem isNumeraireFor_one_iff [IsFiniteMeasure P] (h𝓔 : ∀ ⦃Y⦄, Y ∈ 𝓔 → AEMeasurable Y P)
    (h_one : 1 ∈ 𝓔) :
    IsNumeraireFor U 1 𝓔 P ↔ U.deriv 1 = 0 ∨ ∀ Y ∈ 𝓔, ∫⁻ ω, Y ω ∂P ≤ P univ := by
  have htop : (U.deriv 1).toENNReal ≠ ∞ := by
    simpa [EReal.toENNReal_eq_top_iff] using U.deriv_ne_top one_ne_zero
  rw [isNumeraireFor_iff h𝓔 (by simp [ENNReal.mul_eq_top, htop]), and_iff_right h_one]
  rcases eq_or_ne (U.deriv 1) 0 with h0 | h0
  · simp [h0]
  have h0' : (U.deriv 1).toENNReal ≠ 0 := by
    simpa [EReal.toENNReal_eq_zero_iff] using (U.deriv_nonneg 1).lt_of_ne' h0
  simp only [h0, false_or, Pi.one_apply, lintegral_const_mul' _ _ htop, lintegral_one]
  exact forall₂_congr fun Y _ ↦ ENNReal.mul_le_mul_iff_right h0' htop

/-- For a probability measure `P`, the constant `1` is a numeraire of a class `𝓔` if and only if
`U'(1) = 0` or every element of `𝓔` is an e-variable for `P`. -/
theorem IsEVarClass.isNumeraireFor_one_iff [IsProbabilityMeasure P] (h𝓔 : IsEVarClass 𝓔) :
    IsNumeraireFor U 1 𝓔 P ↔ U.deriv 1 = 0 ∨ ∀ Y ∈ 𝓔, IsEVar Y {P} := by
  rw [TauCeti.isNumeraireFor_one_iff (fun _ hY ↦ (h𝓔.measurable hY).aemeasurable) h𝓔.one_mem,
    measure_univ]
  exact or_congr_right (forall₂_congr fun Y hY ↦ by simp [h𝓔.measurable hY])

/-! ### Numeraires for the logarithm -/

/-- For a finite measure `P`, `X ∈ 𝓔` is a numeraire for the logarithm if and only if
`∫ Y / X dP ≤ ∫ X / X dP` for every `Y ∈ 𝓔`. -/
theorem isNumeraireFor_log_iff_lintegral_div_self [IsFiniteMeasure P]
    (h𝓔 : ∀ ⦃Y⦄, Y ∈ 𝓔 → AEMeasurable Y P) :
    IsNumeraireFor .log X 𝓔 P ↔
      X ∈ 𝓔 ∧ ∀ ⦃Y⦄, Y ∈ 𝓔 → ∫⁻ ω, Y ω / X ω ∂P ≤ ∫⁻ ω, X ω / X ω ∂P := by
  have h (Y : 𝓧 → ℝ≥0∞) : ∫⁻ ω, (EVarUtility.log.deriv (X ω)).toENNReal * Y ω ∂P =
      ∫⁻ ω, Y ω / X ω ∂P := by
    simp [ENNReal.div_eq_inv_mul]
  have hfin : ∫⁻ ω, X ω / X ω ∂P ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top P univ)
      ((lintegral_mono fun _ ↦ ENNReal.div_self_le_one).trans_eq lintegral_one)
  rw [isNumeraireFor_iff h𝓔 (by rwa [h X])]
  simp_rw [h]

/-- For a finite measure `P`, `X ∈ 𝓔` is a numeraire for the logarithm if and only if
`∫ Y / X dP ≤ P {X ≠ 0 ∧ X ≠ ∞}` for every `Y ∈ 𝓔`. The quotients are in `[0, ∞]`, with
`0 / 0 = ∞ / ∞ = 0`. -/
theorem isNumeraireFor_log_iff [IsFiniteMeasure P] (h𝓔 : ∀ ⦃Y⦄, Y ∈ 𝓔 → AEMeasurable Y P) :
    IsNumeraireFor .log X 𝓔 P ↔
      X ∈ 𝓔 ∧ ∀ ⦃Y⦄, Y ∈ 𝓔 → ∫⁻ ω, Y ω / X ω ∂P ≤ P {ω | X ω ≠ 0 ∧ X ω ≠ ∞} := by
  rw [isNumeraireFor_log_iff_lintegral_div_self h𝓔]
  refine and_congr_right fun hX ↦ ?_
  have hmeas : NullMeasurableSet {ω | X ω ≠ 0 ∧ X ω ≠ ∞} P :=
    (h𝓔 hX).nullMeasurable (measurableSet_singleton 0).compl |>.inter
      ((h𝓔 hX).nullMeasurable (measurableSet_singleton ∞).compl)
  have h : ∫⁻ ω, X ω / X ω ∂P = P {ω | X ω ≠ 0 ∧ X ω ≠ ∞} := by
    rw [← lintegral_indicator_one₀ hmeas]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : X ω ≠ 0 ∧ X ω ≠ ∞
    · simp [hω, ENNReal.div_self hω.1 hω.2]
    · rcases not_and_or.1 hω with h | h <;> simp [not_not.1 h]
  rw [h]

/-- The ratio of an element of `𝓔` to a numeraire for the logarithm has a nonpositive expected
logarithm: `∫ log (Y / X) dP ≤ 0`. -/
theorem IsNumeraireFor.erealIntegral_log_div_nonpos [IsFiniteMeasure P]
    (hX : IsNumeraireFor .log X 𝓔 P) (h𝓔 : ∀ ⦃Y⦄, Y ∈ 𝓔 → AEMeasurable Y P) (hY : Y ∈ 𝓔) :
    erealIntegral P (fun ω ↦ ENNReal.log (Y ω / X ω)) ≤ 0 := by
  -- `1` is a numeraire of the functions of integral at most `P univ`, and `Y / X` is one of them.
  have h_one : IsNumeraireFor .log 1 {Z | AEMeasurable Z P ∧ ∫⁻ ω, Z ω ∂P ≤ P univ} P := by
    refine (isNumeraireFor_one_iff ?_ ?_).2 (.inr ?_)
    · exact fun _ hZ ↦ hZ.1
    · exact ⟨aemeasurable_const, by simp⟩
    · exact fun _ hZ ↦ hZ.2
  have hYX : AEMeasurable (fun ω ↦ Y ω / X ω) P ∧ ∫⁻ ω, Y ω / X ω ∂P ≤ P univ :=
    ⟨(h𝓔 hY).div (h𝓔 hX.mem), (((isNumeraireFor_log_iff h𝓔).1 hX).2 hY).trans
      (measure_mono (subset_univ _))⟩
  simpa using h_one.erealIntegral_le hYX aemeasurable_const hYX.1

/-! ### Numeraire e-variables -/

/-- **Characterization of numeraire e-variables** by the integrals of ratios, for a finite measure
`P`. -/
theorem isNumeraire_iff [IsFiniteMeasure P] :
    IsNumeraire X S P ↔
      IsEVar X S ∧ ∀ ⦃Y⦄, IsEVar Y S → ∫⁻ ω, Y ω / X ω ∂P ≤ P {ω | X ω ≠ 0 ∧ X ω ≠ ∞} :=
  isNumeraireFor_log_iff fun _ hY ↦ hY.measurable.aemeasurable

/-- Two numeraire e-variables are equal almost everywhere. The measure `P` is arbitrary. -/
theorem IsNumeraire.ae_unique (hX : IsNumeraire X S P) (hY : IsNumeraire Y S P) : X =ᵐ[P] Y :=
  IsNumeraireFor.ae_unique hX hY (EVarUtility.strictAnti_deriv_log.strictAntiOn _)
    hX.mem.measurable.aemeasurable hY.mem.measurable.aemeasurable

/-- If the measures of `S` have mass at most `1`, a numeraire e-variable is almost everywhere
positive. -/
theorem IsNumeraire.ae_ne_zero (hX : IsNumeraire X S P) (hS : ∀ μ ∈ S, μ univ ≤ 1) :
    ∀ᵐ ω ∂P, X ω ≠ 0 :=
  IsNumeraireFor.ae_ne_zero hX (by simp) (isEVar_one_iff.2 hS) hX.mem.measurable.aemeasurable

/-- If the alternative `P` is a probability measure of the null `S`, and the measures of `S` have
mass at most `1`, then `1` is a numeraire e-variable. -/
theorem isNumeraire_one [IsProbabilityMeasure P] (hS : ∀ μ ∈ S, μ univ ≤ 1) (hP : P ∈ S) :
    IsNumeraire 1 S P :=
  (isEVarClass_isEVar S hS).isNumeraireFor_one_iff.2 <|
    .inr fun _ hY ↦ hY.anti (singleton_subset_iff.2 hP)

/-- If the alternative `P` is a probability measure of the null `S`, and the measures of `S` have
mass at most `1`, the greatest expected logarithm of an e-variable for `S` is `0`. -/
theorem iSup_erealIntegral_log_eq_zero [IsProbabilityMeasure P] (hS : ∀ μ ∈ S, μ univ ≤ 1)
    (hP : P ∈ S) :
    ⨆ (Y : 𝓧 → ℝ≥0∞) (_ : IsEVar Y S), erealIntegral P (fun ω ↦ ENNReal.log (Y ω)) = 0 := by
  simpa using (isNumeraire_one hS hP).iSup_erealIntegral_eq fun _ hY ↦ hY.measurable.aemeasurable

/-- **The numeraire for one law**: if the probability measure `P` is absolutely continuous with
respect to `Q`, the likelihood ratio `dP/dQ` is a numeraire e-variable for `{Q}`. -/
theorem isNumeraire_rnDeriv [IsProbabilityMeasure P] [SigmaFinite Q] (hPQ : P ≪ Q) :
    IsNumeraire (P.rnDeriv Q) {Q} P := by
  have hmeas := Measure.measurable_rnDeriv P Q
  refine isNumeraire_iff.2 ⟨isEVar_singleton_iff.2 ⟨hmeas, ?_⟩, fun Y hY ↦ ?_⟩
  · rw [Measure.lintegral_rnDeriv hPQ, measure_univ]
  have h_one : P {ω | P.rnDeriv Q ω ≠ 0 ∧ P.rnDeriv Q ω ≠ ∞} = 1 := by
    refine (measure_congr (Filter.eventuallyEqSet_univ.2 ?_)).trans measure_univ
    filter_upwards [Measure.rnDeriv_pos hPQ, hPQ.ae_le (Measure.rnDeriv_ne_top P Q)] with ω h₁ h₂
    exact ⟨h₁.ne', h₂⟩
  calc ∫⁻ ω, Y ω / P.rnDeriv Q ω ∂P
      = ∫⁻ ω, P.rnDeriv Q ω * (Y ω / P.rnDeriv Q ω) ∂Q :=
        (lintegral_rnDeriv_mul hPQ (hY.measurable.div hmeas).aemeasurable).symm
    _ ≤ ∫⁻ ω, Y ω ∂Q := lintegral_mono fun _ ↦ ENNReal.mul_div_le
    _ ≤ P {ω | P.rnDeriv Q ω ≠ 0 ∧ P.rnDeriv Q ω ≠ ∞} := h_one ▸ hY.lintegral_le_one rfl

end TauCeti
