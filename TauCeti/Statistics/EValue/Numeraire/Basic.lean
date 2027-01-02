/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Rémy Degenne
-/
module

public import TauCeti.MeasureTheory.Integral.EReal.Basic
public import TauCeti.Statistics.EValue.Class
public import TauCeti.Statistics.EValue.Utility.Log
public import TauCeti.Statistics.EValue.Utility.Maximal
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Integral.EReal.Linear
import TauCeti.MeasureTheory.Integral.EReal.Order
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Numeraires

Let `𝓔` be a set of functions with values in `[0, ∞]`, for example the e-variables for a set of
measures, let `P` be a measure, the alternative, and let `U` be a utility of an e-value. A
*numeraire* for `U`, `𝓔` and `P` is an element `X` of `𝓔` which satisfies the first-order condition
for the maximality of the expected utility `∫ U(X) dP` in `𝓔`: for every `Y ∈ 𝓔`, the extended
integral `∫ U'(X) (Y - X) dP` is at most `0`, and is not `-∞`. The value `-∞` is excluded because
the extended integral `MeasureTheory.erealIntegral` takes it as soon as the integral of the negative
part is infinite, whatever that of the positive part is.

The definition does not ask that the functions be measurable, but most results do: they assume that
the functions of `𝓔` which they compare, or all functions of `𝓔`, are `P`-almost everywhere
measurable. The e-variables are measurable by definition.

If the functions of `𝓔` are almost everywhere measurable and `U'(X) X` has a finite integral, the
condition says that `∫ U'(X) Y dP ≤ ∫ U'(X) X dP` for every `Y ∈ 𝓔`, for integrals in `[0, ∞]`. For
almost everywhere measurable functions, the condition implies that `X` has the greatest expected
utility in `𝓔`, also if this greatest value is infinite. For the logarithm, a finite measure `P` and
a set `𝓔` of almost everywhere measurable functions, it says that the integral of `Y / X` is at most
`P {X ≠ 0 ∧ X ≠ ∞}` for every `Y ∈ 𝓔`. For a probability measure `P` and the e-variables for a set
of measures of mass at most `1`, this is the numeraire e-variable of Larsson, Ramdas and Ruf.

## Main definitions

* `TauCeti.IsNumeraireFor U X 𝓔 P`: `X` is a numeraire for the utility `U`, the set `𝓔` of functions
  and the measure `P`.
* `TauCeti.IsNumeraire X S P`: `X` is a numeraire for the logarithm and the e-variables for `S`.

## Main statements

* `TauCeti.IsNumeraireFor.erealIntegral_le`, `TauCeti.IsNumeraireFor.iSup_erealIntegral_eq`: an
  almost everywhere measurable numeraire has at least the expected utility of every almost
  everywhere measurable element of `𝓔`; if all functions of `𝓔` are almost everywhere measurable,
  its expected utility is the supremum over `𝓔`.
* `TauCeti.IsNumeraireFor.maxEVarUtility_eq`: the expected utility of a numeraire of the e-variables
  for `S` is the maximal expected utility `MeasureTheory.Measure.maxEVarUtility P S U`.
* `TauCeti.IsNumeraireFor.ae_unique`: if the derivative of `U` is strictly antitone on `(0, ∞)`,
  two almost everywhere measurable numeraires are equal almost everywhere.
* `TauCeti.IsNumeraireFor.ae_eq_zero_of_eq_zero`, `TauCeti.IsNumeraireFor.ae_ne_zero`,
  `TauCeti.IsNumeraireFor.ae_ne_zero_of_measure_univ_le`,
  `TauCeti.IsNumeraireFor.ae_eq_top_of_eq_top`: the zeros and the infinite values of an almost
  everywhere measurable numeraire.
* `TauCeti.EVarUtility.lintegral_deriv_mul_self_ne_top`: if `P` is finite, `X` is almost everywhere
  measurable and `U'(X) (1 - X)` has a finite integral, then `U'(X) X` has a finite integral.
* `TauCeti.isNumeraireFor_iff_of_one_mem`: if the functions of `𝓔` are almost everywhere measurable,
  `1 ∈ 𝓔` and `P` is finite, the first-order condition in terms of the integrals of `U'(X) Y` and
  `U'(X) X`, which are in `[0, ∞]`.
* `TauCeti.isNumeraireFor_log_iff`, `TauCeti.isNumeraireFor_log_iff_lintegral_div_self`,
  `TauCeti.isNumeraire_iff`: for a finite measure and almost everywhere measurable functions, the
  numeraires for the logarithm, by the integrals of ratios.
* `TauCeti.IsNumeraireFor.erealIntegral_log_div_nonpos`: the expected logarithm of the ratio of an
  element of `𝓔` to a numeraire for the logarithm is nonpositive.
* `TauCeti.isNumeraireFor_one_iff`: when the constant `1` is a numeraire.
* `TauCeti.isNumeraireFor_one_of_mem_effectiveSet`: `1` is a numeraire of the e-variables for `S`,
  for every utility, if the alternative is a probability measure or zero, is in the effective null
  of `S`, and the measures of `S` have mass at most `1`.
* `MeasureTheory.Measure.AbsolutelyContinuous.isNumeraire_rnDeriv_of_mem_effectiveSet`: for a
  probability measure or zero measure `P ≪ Q` with a Lebesgue decomposition with respect to `Q`, the
  likelihood ratio `dP/dQ` is a numeraire e-variable for `S` if it is an e-variable for `S` and `Q`
  is in the effective null of `S`.
* `MeasureTheory.Measure.AbsolutelyContinuous.isNumeraire_rnDeriv`: the case of one law, `S = {Q}`.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2025 Rémy Degenne:
file `Statlib/EValues/Numeraire.lean` by Rémy Degenne, declarations `IsNumeraireFor`,
`IsNumeraireFor.congr`, `IsNumeraireFor.subset`, `IsNumeraireFor.eintegral_utility_le`,
`IsNumeraireFor.lintegral_deriv_mul_le`, `IsNumeraireFor.ae_deriv_mul_sub_ne_bot`,
`IsNumeraireFor.ae_deriv_mul_sub_ne_top`, `IsNumeraireFor.maxUtility_eq_eintegral`,
`lintegral_div_self_le_iff_isLogNumeraireFor`,
`IsNumeraireFor.ae_eq_top_of_eq_top`, `IsNumeraireFor.ae_ne_zero`, `IsNumeraireFor.ae_ne_top`,
`IsNumeraireFor.ae_unique`, `isNumeraireFor_iff`, `isNumeraireFor_of_ae_eq_top`,
`isNumeraireFor_one_iff_isEVar`, `isLogNumeraireFor_iff`, `IsNumeraire`, `isNumeraire_iff`,
`isNumeraire_one` (here as `isNumeraireFor_one_of_mem_effectiveSet`) and
`IsNumeraire.eintegral_log_div_nonpos`. The integrability of `U'(X) X`, the
characterization `isNumeraireFor_iff_of_one_mem` and the likelihood ratio as a numeraire are new.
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

/-- If `X` and `Y` are almost everywhere measurable, the first-order term `U'(X) (Y - X)` is almost
everywhere measurable. -/
private theorem aemeasurable_deriv_mul_sub (U : EVarUtility) (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) :
    AEMeasurable (fun ω ↦ U.deriv (X ω) * ((Y ω : EReal) - X ω)) P := by
  simp_rw [sub_eq_add_neg]
  exact (U.continuous_deriv.measurable.comp_aemeasurable hX).mul
    (hY.coe_ereal_ennreal.add hX.coe_ereal_ennreal.neg)

/-- If `X` is almost everywhere measurable, `U'(X)`, as a function with values in `[0, ∞]`, is
almost everywhere measurable. -/
private theorem aemeasurable_toENNReal_deriv (U : EVarUtility) (hX : AEMeasurable X P) :
    AEMeasurable (fun ω ↦ (U.deriv (X ω)).toENNReal) P :=
  (U.continuous_deriv.measurable.comp_aemeasurable hX).ereal_toENNReal

/-- The integral of the first-order term `U'(X) (Y - X)`, if `X` and `Y` are almost everywhere
measurable and `U'(X) X` has a finite integral. -/
private theorem erealIntegral_deriv_mul_sub (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (h : ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P ≠ ∞) :
    erealIntegral P (fun ω ↦ U.deriv (X ω) * ((Y ω : EReal) - X ω)) =
      ((∫⁻ ω, (U.deriv (X ω)).toENNReal * Y ω ∂P : ℝ≥0∞) : EReal) -
        (∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P : ℝ≥0∞) := by
  have hU := aemeasurable_toENNReal_deriv U hX
  simp_rw [U.deriv_mul_sub_eq]
  exact erealIntegral_coe_sub_coe (hU.mul hY) (hU.mul hX) (.inr h)

/-- If `P` is a finite measure, `X` is almost everywhere measurable and the integral of the
first-order term `U'(X) (1 - X)` is finite, then `U'(X) X` has a finite integral. This is the case
if `X` is a numeraire of a set which contains `1`, see
`TauCeti.IsNumeraireFor.lintegral_deriv_mul_self_ne_top`. -/
theorem EVarUtility.lintegral_deriv_mul_self_ne_top [IsFiniteMeasure P] (U : EVarUtility)
    (hX : AEMeasurable X P)
    (hbot : erealIntegral P (fun ω ↦ U.deriv (X ω) * (((1 : ℝ≥0∞) : EReal) - X ω)) ≠ ⊥)
    (htop : erealIntegral P (fun ω ↦ U.deriv (X ω) * (((1 : ℝ≥0∞) : EReal) - X ω)) ≠ ⊤) :
    ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P ≠ ∞ := by
  have hd := aemeasurable_deriv_mul_sub U hX (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have hneg := erealIntegral_eq_bot_iff.not.1 hbot
  have hpos := fun h ↦ htop (erealIntegral_eq_top_iff.2 ⟨h, hneg⟩)
  have hc : (U.deriv 2⁻¹).toENNReal ≠ ∞ := by
    simpa [EReal.toENNReal_eq_top_iff] using U.deriv_ne_top (x := 2⁻¹) (by simp)
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ω ↦ U.deriv_mul_self_le (X ω))
  rw [lintegral_add_right' _ aemeasurable_const, lintegral_add_left' hd.ereal_toENNReal]
  simpa [hc, ENNReal.mul_eq_top] using ⟨hpos, hneg⟩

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

/-- If `X` is a numeraire of `𝓔` and `Y ∈ 𝓔`, the integral of the first-order term is not `∞`, since
it is nonpositive. -/
private theorem erealIntegral_ne_top (hX : IsNumeraireFor U X 𝓔 P) (hY : Y ∈ 𝓔) :
    erealIntegral P (fun ω ↦ U.deriv (X ω) * ((Y ω : EReal) - X ω)) ≠ ⊤ :=
  ne_top_of_le_ne_top EReal.zero_ne_top (hX.erealIntegral_nonpos hY)

/-- If `X` is an almost everywhere measurable numeraire, the first-order term `U'(X) (Y - X)` is
almost everywhere not `-∞`, for every function `Y`. -/
theorem ae_deriv_mul_sub_ne_bot (hX : IsNumeraireFor U X 𝓔 P) (hX_meas : AEMeasurable X P)
    (Y : 𝓧 → ℝ≥0∞) : ∀ᵐ ω ∂P, U.deriv (X ω) * ((Y ω : EReal) - X ω) ≠ ⊥ := by
  -- The term is `-∞` only if `U'(X) X = ∞`, which the case `Y = X` excludes.
  filter_upwards [ae_ne_bot_of_erealIntegral_ne_bot (aemeasurable_deriv_mul_sub U hX_meas hX_meas)
    (hX.erealIntegral_ne_bot hX.mem)] with ω hω
  rw [U.deriv_mul_sub_eq, sub_eq_add_neg, EReal.add_ne_bot_iff] at hω ⊢
  exact ⟨EReal.coe_ennreal_ne_bot _, hω.2⟩

/-- If `X` is a numeraire of `𝓔`, `Y ∈ 𝓔` and both are almost everywhere measurable, the first-order
term `U'(X) (Y - X)` is almost everywhere not `∞`. -/
theorem ae_deriv_mul_sub_ne_top (hX : IsNumeraireFor U X 𝓔 P) (hY : Y ∈ 𝓔)
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P) :
    ∀ᵐ ω ∂P, U.deriv (X ω) * ((Y ω : EReal) - X ω) ≠ ⊤ := by
  have h := fun h ↦ hX.erealIntegral_ne_top hY
    (erealIntegral_eq_top_iff.2 ⟨h, erealIntegral_eq_bot_iff.not.1 (hX.erealIntegral_ne_bot hY)⟩)
  filter_upwards [ae_lt_top' (aemeasurable_deriv_mul_sub U hX_meas hY_meas).ereal_toENNReal h]
    with ω hω htop
  simp [htop] at hω

/-! ### Optimality -/

/-- **Optimality of a numeraire**: the expected utility of an almost everywhere measurable numeraire
is at least that of every almost everywhere measurable element of `𝓔`. -/
theorem erealIntegral_le (hX : IsNumeraireFor U X 𝓔 P) (hY : Y ∈ 𝓔) (hX_meas : AEMeasurable X P)
    (hY_meas : AEMeasurable Y P) :
    erealIntegral P (fun ω ↦ U (Y ω)) ≤ erealIntegral P (fun ω ↦ U (X ω)) := by
  have hUX : AEMeasurable (fun ω ↦ U (X ω)) P :=
    (map_continuous U).measurable.comp_aemeasurable hX_meas
  -- Integrate the tangent inequality at `X`.
  calc erealIntegral P (fun ω ↦ U (Y ω))
      ≤ erealIntegral P (fun ω ↦ U (X ω) + U.deriv (X ω) * ((Y ω : EReal) - X ω)) := by
        refine erealIntegral_mono_ae ?_
        filter_upwards [hX.ae_deriv_mul_sub_ne_bot hX_meas Y,
          hX.ae_deriv_mul_sub_ne_top hY hX_meas hY_meas] with ω h₁ h₂
        exact U.le_add_deriv_mul_sub (.inr h₂) (.inr h₁)
    _ = erealIntegral P (fun ω ↦ U (X ω)) +
          erealIntegral P (fun ω ↦ U.deriv (X ω) * ((Y ω : EReal) - X ω)) :=
        erealIntegral_add_of_ne_bot_of_ne_top hUX (aemeasurable_deriv_mul_sub U hX_meas hY_meas)
          (hX.erealIntegral_ne_bot hY) (hX.erealIntegral_ne_top hY)
    _ ≤ erealIntegral P (fun ω ↦ U (X ω)) :=
        add_le_of_nonpos_right (hX.erealIntegral_nonpos hY)

/-- If the functions of `𝓔` are almost everywhere measurable, the expected utility of a numeraire is
the supremum of the expected utilities in `𝓔`. -/
theorem iSup_erealIntegral_eq (hX : IsNumeraireFor U X 𝓔 P)
    (h𝓔 : ∀ ⦃Y⦄, Y ∈ 𝓔 → AEMeasurable Y P) :
    ⨆ Y ∈ 𝓔, erealIntegral P (fun ω ↦ U (Y ω)) = erealIntegral P (fun ω ↦ U (X ω)) :=
  le_antisymm (iSup₂_le fun _ hY ↦ hX.erealIntegral_le hY (h𝓔 hX.mem) (h𝓔 hY))
    (le_iSup₂ (f := fun Y _ ↦ erealIntegral P (fun ω ↦ U (Y ω))) X hX.mem)

/-- The expected utility of a numeraire of the e-variables for `S` is the maximal expected utility
of an e-variable for `S`. -/
theorem maxEVarUtility_eq (hX : IsNumeraireFor U X {Y | IsEVar Y S} P) :
    P.maxEVarUtility S U = erealIntegral P (fun ω ↦ U (X ω)) :=
  (P.maxEVarUtility_def S U).trans <|
    hX.iSup_erealIntegral_eq fun _ hY ↦ hY.measurable.aemeasurable

/-! ### Uniqueness -/

/-- **Uniqueness of the numeraire**: if the derivative of the utility is strictly antitone on
`(0, ∞)`, two almost everywhere measurable numeraires are equal almost everywhere. -/
theorem ae_unique (hX : IsNumeraireFor U X 𝓔 P) (hY : IsNumeraireFor U Y 𝓔 P)
    (hU : StrictAntiOn U.deriv (Ioo 0 ∞)) (hX_meas : AEMeasurable X P)
    (hY_meas : AEMeasurable Y P) : X =ᵐ[P] Y := by
  have hU' : StrictAnti U.deriv := U.strictAnti_deriv_of_strictAntiOn hU
  have hd := aemeasurable_deriv_mul_sub U hX_meas hY_meas
  have hd' := aemeasurable_deriv_mul_sub U hY_meas hX_meas
  have hbot := hX.ae_deriv_mul_sub_ne_bot hX_meas Y
  have hbot' := hY.ae_deriv_mul_sub_ne_bot hY_meas X
  -- The sum of the two first-order terms is nonnegative, and has a nonpositive integral.
  have hnonneg : ∀ᵐ ω ∂P, 0 ≤ U.deriv (X ω) * ((Y ω : EReal) - X ω) +
      U.deriv (Y ω) * ((X ω : EReal) - Y ω) := by
    filter_upwards [hbot, hbot'] with ω h₁ h₂ using U.deriv_mul_sub_add_deriv_mul_sub_nonneg h₁ h₂
  have hle : erealIntegral P (fun ω ↦ U.deriv (X ω) * ((Y ω : EReal) - X ω) +
      U.deriv (Y ω) * ((X ω : EReal) - Y ω)) ≤ erealIntegral P fun _ ↦ 0 := by
    rw [erealIntegral_add_of_ne_bot hd hd' (hX.erealIntegral_ne_bot hY.mem)
      (hY.erealIntegral_ne_bot hX.mem)]
    exact (add_nonpos (hX.erealIntegral_nonpos hY.mem) (hY.erealIntegral_nonpos hX.mem)).trans_eq
      (by simp [erealIntegral_def])
  have hzero := ae_eq_of_ae_le_of_erealIntegral_le aemeasurable_const (hd.add hd') hnonneg
    (by simp [erealIntegral_def]) (ne_top_of_le_ne_top (by simp [erealIntegral_def]) hle) hle
  filter_upwards [hbot, hbot', hzero] with ω h₁ h₂ h₃
  by_contra hne
  exact (U.deriv_mul_sub_add_deriv_mul_sub_pos (hU'.injective.ne hne) h₁ h₂).ne h₃

/-! ### Zeros and infinite values -/

/-- If `U'(0) = ∞`, every almost everywhere measurable element of `𝓔` vanishes almost everywhere
where an almost everywhere measurable numeraire does. -/
theorem ae_eq_zero_of_eq_zero (hX : IsNumeraireFor U X 𝓔 P) (hU : U.deriv 0 = ⊤) (hY : Y ∈ 𝓔)
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P) :
    ∀ᵐ ω ∂P, X ω = 0 → Y ω = 0 := by
  filter_upwards [hX.ae_deriv_mul_sub_ne_top hY hX_meas hY_meas] with ω hω hX0
  by_contra hY0
  rw [hX0, hU, EReal.coe_ennreal_zero, sub_zero,
    EReal.top_mul_of_pos (EReal.coe_ennreal_pos.2 (pos_iff_ne_zero.2 hY0))] at hω
  exact hω rfl

/-- If `U'(0) = ∞` and `1 ∈ 𝓔`, an almost everywhere measurable numeraire is almost everywhere
positive. -/
theorem ae_ne_zero (hX : IsNumeraireFor U X 𝓔 P) (hU : U.deriv 0 = ⊤) (h𝓔 : 1 ∈ 𝓔)
    (hX_meas : AEMeasurable X P) : ∀ᵐ ω ∂P, X ω ≠ 0 :=
  (hX.ae_eq_zero_of_eq_zero hU h𝓔 hX_meas aemeasurable_const).mono fun _ h h0 ↦
    one_ne_zero (h h0)

/-- If `U'(0) = ∞` and the masses of the measures of `S` are bounded by a finite constant, a
numeraire of the e-variables for `S` is almost everywhere positive. -/
theorem ae_ne_zero_of_measure_univ_le (hX : IsNumeraireFor U X {Y | IsEVar Y S} P)
    (hU : U.deriv 0 = ⊤) {C : ℝ≥0∞} (hC : C ≠ ∞) (hS : ∀ μ ∈ S, μ univ ≤ C) :
    ∀ᵐ ω ∂P, X ω ≠ 0 := by
  -- The constant `C⁻¹` is a positive e-variable.
  have h : IsEVar (fun _ ↦ C⁻¹) S := ⟨measurable_const, fun μ hμ ↦ by
    rw [lintegral_const]
    exact (mul_le_mul_right (hS μ hμ) _).trans (ENNReal.inv_mul_le_one C)⟩
  exact (hX.ae_eq_zero_of_eq_zero hU h hX.mem.measurable.aemeasurable aemeasurable_const).mono
    fun _ hω h0 ↦ ENNReal.inv_ne_zero.2 hC (hω h0)

/-- If `U' > 0` on `[0, ∞)`, an almost everywhere measurable numeraire is infinite almost everywhere
where another almost everywhere measurable element of `𝓔` is. -/
theorem ae_eq_top_of_eq_top (hX : IsNumeraireFor U X 𝓔 P) (hU : ∀ x ≠ ∞, 0 < U.deriv x)
    (hY : Y ∈ 𝓔) (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P) :
    ∀ᵐ ω ∂P, Y ω = ∞ → X ω = ∞ := by
  filter_upwards [hX.ae_deriv_mul_sub_ne_top hY hX_meas hY_meas] with ω hω hY_top
  by_contra hX_top
  rw [hY_top, EReal.coe_ennreal_top, EReal.top_sub (by simpa using hX_top),
    EReal.mul_top_of_pos (hU _ hX_top)] at hω
  exact hω rfl

/-- If `U'(∞) ≠ 0`, an almost everywhere measurable numeraire is almost everywhere finite. -/
theorem ae_ne_top (hX : IsNumeraireFor U X 𝓔 P) (hU : U.deriv ∞ ≠ 0) (hX_meas : AEMeasurable X P) :
    ∀ᵐ ω ∂P, X ω ≠ ∞ := by
  filter_upwards [hX.ae_deriv_mul_sub_ne_bot hX_meas X] with ω hω hX_top
  rw [hX_top] at hω
  exact hU (U.deriv_top_mul_sub_top_ne_bot_iff.1 hω)

/-! ### The first-order condition in terms of integrals in `[0, ∞]` -/

/-- If `1 ∈ 𝓔` and `P` is a finite measure, `U'(X) X` has a finite integral for an almost everywhere
measurable numeraire `X`. -/
theorem lintegral_deriv_mul_self_ne_top [IsFiniteMeasure P] (hX : IsNumeraireFor U X 𝓔 P)
    (h𝓔 : 1 ∈ 𝓔) (hX_meas : AEMeasurable X P) :
    ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P ≠ ∞ :=
  U.lintegral_deriv_mul_self_ne_top hX_meas (hX.erealIntegral_ne_bot h𝓔)
    (hX.erealIntegral_ne_top h𝓔)

/-- An almost everywhere measurable numeraire `X` satisfies `∫ U'(X) Y dP ≤ ∫ U'(X) X dP` for every
`Y ∈ 𝓔`, for the lower integrals in `[0, ∞]`. The functions `Y` need not be measurable, and the
right side may be infinite. For the converse see `TauCeti.isNumeraireFor_iff`. -/
theorem lintegral_deriv_mul_le (hX : IsNumeraireFor U X 𝓔 P) (hY : Y ∈ 𝓔)
    (hX_meas : AEMeasurable X P) :
    ∫⁻ ω, (U.deriv (X ω)).toENNReal * Y ω ∂P ≤ ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P := by
  by_cases h : ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P = ∞
  · exact h ▸ le_top
  -- Replace `U'(X) Y` by a measurable minorant with the same lower integral.
  obtain ⟨g, hg, hgY, heq⟩ :=
    exists_measurable_le_lintegral_eq P fun ω ↦ (U.deriv (X ω)).toENNReal * Y ω
  have hle : erealIntegral P
      (fun ω ↦ (g ω : EReal) - ((U.deriv (X ω)).toENNReal * X ω : ℝ≥0∞)) ≤ 0 := by
    refine (erealIntegral_mono fun ω ↦ ?_).trans (hX.erealIntegral_nonpos hY)
    rw [U.deriv_mul_sub_eq]
    exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.2 (hgY ω)) le_rfl
  have hXX : AEMeasurable (fun ω ↦ (U.deriv (X ω)).toENNReal * X ω) P :=
    (aemeasurable_toENNReal_deriv U hX_meas).mul hX_meas
  rw [erealIntegral_coe_sub_coe hg.aemeasurable hXX (.inr h), EReal.sub_nonpos] at hle
  rw [heq]
  exact_mod_cast hle

end IsNumeraireFor

/-- If the functions of `𝓔` are almost everywhere measurable and `U'(X) X` has a finite integral,
`X ∈ 𝓔` is a numeraire if and only if `∫ U'(X) Y dP ≤ ∫ U'(X) X dP` for every `Y ∈ 𝓔`. -/
theorem isNumeraireFor_iff (h𝓔 : ∀ ⦃Y⦄, Y ∈ 𝓔 → AEMeasurable Y P)
    (h : ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P ≠ ∞) :
    IsNumeraireFor U X 𝓔 P ↔ X ∈ 𝓔 ∧ ∀ ⦃Y⦄, Y ∈ 𝓔 →
      ∫⁻ ω, (U.deriv (X ω)).toENNReal * Y ω ∂P ≤ ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P := by
  refine ⟨fun hX ↦ ⟨hX.mem, fun _ hY ↦ hX.lintegral_deriv_mul_le hY (h𝓔 hX.mem)⟩,
    fun ⟨hX, hle⟩ ↦ ⟨hX, fun Y hY ↦ ?_, fun Y hY ↦ ?_⟩⟩ <;>
    rw [erealIntegral_deriv_mul_sub (h𝓔 hX) (h𝓔 hY) h]
  · simp [sub_eq_add_neg, EReal.add_eq_bot_iff, h]
  · simpa [EReal.sub_nonpos] using hle hY

/-- If the functions of `𝓔` are almost everywhere measurable, `1 ∈ 𝓔` and `P` is a finite measure,
`X ∈ 𝓔` is a numeraire if and only if `U'(X) X` has a finite integral and
`∫ U'(X) Y dP ≤ ∫ U'(X) X dP` for every `Y ∈ 𝓔`. -/
theorem isNumeraireFor_iff_of_one_mem [IsFiniteMeasure P]
    (h𝓔 : ∀ ⦃Y⦄, Y ∈ 𝓔 → AEMeasurable Y P) (h_one : 1 ∈ 𝓔) :
    IsNumeraireFor U X 𝓔 P ↔ X ∈ 𝓔 ∧ ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P ≠ ∞ ∧
      ∀ ⦃Y⦄, Y ∈ 𝓔 →
        ∫⁻ ω, (U.deriv (X ω)).toENNReal * Y ω ∂P ≤ ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P := by
  refine ⟨fun hX ↦ ?_, fun ⟨hX, h, hle⟩ ↦ (isNumeraireFor_iff h𝓔 h).2 ⟨hX, hle⟩⟩
  have h := hX.lintegral_deriv_mul_self_ne_top h_one (h𝓔 hX.mem)
  exact ⟨hX.mem, h, ((isNumeraireFor_iff h𝓔 h).1 hX).2⟩

/-- An element `X` of `𝓔` such that `U'(X) = 0` almost everywhere is a numeraire. -/
theorem isNumeraireFor_of_ae_deriv_eq_zero (hX : X ∈ 𝓔) (hU : ∀ᵐ ω ∂P, U.deriv (X ω) = 0) :
    IsNumeraireFor U X 𝓔 P := by
  have h (Y : 𝓧 → ℝ≥0∞) : erealIntegral P (fun ω ↦ U.deriv (X ω) * ((Y ω : EReal) - X ω)) = 0 := by
    rw [erealIntegral_congr_ae (g := fun _ ↦ 0) (hU.mono fun ω hω ↦ by simp [hω])]
    simp [erealIntegral_def]
  exact ⟨hX, fun Y _ ↦ by simp [h Y], fun Y _ ↦ (h Y).le⟩

/-- If `U'(∞) = 0`, an element of `𝓔` which is almost everywhere infinite is a numeraire. -/
theorem isNumeraireFor_of_ae_eq_top (hU : U.deriv ∞ = 0) (hX : X ∈ 𝓔) (hX_top : ∀ᵐ ω ∂P, X ω = ∞) :
    IsNumeraireFor U X 𝓔 P :=
  isNumeraireFor_of_ae_deriv_eq_zero hX (hX_top.mono fun _ hω ↦ hω ▸ hU)

/-! ### The constant `1` -/

/-- For a finite measure `P`, the constant `1` is a numeraire of a set `𝓔` of almost everywhere
measurable functions which contains it if and only if `U'(1) = 0` or the integral of every
element of `𝓔` is at most the mass of `P`. -/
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

/-- For a probability measure or the zero measure `P`, the constant `1` is a numeraire of a class
`𝓔` if and only if `U'(1) = 0` or every element of `𝓔` is an e-variable for `P`. -/
theorem IsEVarClass.isNumeraireFor_one_iff [IsZeroOrProbabilityMeasure P] (h𝓔 : IsEVarClass 𝓔) :
    IsNumeraireFor U 1 𝓔 P ↔ U.deriv 1 = 0 ∨ ∀ Y ∈ 𝓔, IsEVar Y {P} := by
  rw [TauCeti.isNumeraireFor_one_iff (fun _ hY ↦ (h𝓔.measurable hY).aemeasurable) h𝓔.one_mem]
  refine or_congr_right (forall₂_congr fun Y hY ↦ ?_)
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure P <;> simp [h𝓔.measurable hY]

/-! ### Numeraires for the logarithm -/

/-- For a finite measure `P` and a set `𝓔` of almost everywhere measurable functions, `X ∈ 𝓔` is a
numeraire for the logarithm if and only if `∫ Y / X dP ≤ ∫ X / X dP` for every `Y ∈ 𝓔`. -/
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

/-- For a finite measure `P` and a set `𝓔` of almost everywhere measurable functions, `X ∈ 𝓔` is a
numeraire for the logarithm if and only if `∫ Y / X dP ≤ P {X ≠ 0 ∧ X ≠ ∞}` for every `Y ∈ 𝓔`.
The quotients are in `[0, ∞]`, with `0 / 0 = ∞ / ∞ = 0`. -/
theorem isNumeraireFor_log_iff [IsFiniteMeasure P] (h𝓔 : ∀ ⦃Y⦄, Y ∈ 𝓔 → AEMeasurable Y P) :
    IsNumeraireFor .log X 𝓔 P ↔
      X ∈ 𝓔 ∧ ∀ ⦃Y⦄, Y ∈ 𝓔 → ∫⁻ ω, Y ω / X ω ∂P ≤ P {ω | X ω ≠ 0 ∧ X ω ≠ ∞} := by
  rw [isNumeraireFor_log_iff_lintegral_div_self h𝓔]
  exact and_congr_right fun hX ↦ by rw [(h𝓔 hX).lintegral_div_self]

/-- The ratio of an element of `𝓔` to a numeraire for the logarithm has a nonpositive expected
logarithm: `∫ log (Y / X) dP ≤ 0`. The measure `P` is arbitrary, and the functions need not be
measurable. -/
theorem IsNumeraireFor.erealIntegral_log_div_nonpos (hX : IsNumeraireFor .log X 𝓔 P)
    (hY : Y ∈ 𝓔) : erealIntegral P (fun ω ↦ ENNReal.log (Y ω / X ω)) ≤ 0 := by
  -- The tangent inequality at `1` gives `log (Y / X) ≤ Y / X - 1 ≤ Y / X - X / X`.
  refine (erealIntegral_mono fun ω ↦ ?_).trans (hX.erealIntegral_nonpos hY)
  have h := EVarUtility.log.le_add_deriv_mul_sub (x := Y ω / X ω) (y := 1) (by simp) (by simp)
  simp only [EVarUtility.log_apply, ENNReal.log_one, zero_add, EVarUtility.deriv_log, inv_one,
    EReal.coe_ennreal_one, one_mul] at h
  rw [EVarUtility.deriv_mul_sub_eq]
  simp only [EVarUtility.deriv_log, EReal.toENNReal_coe, ← ENNReal.div_eq_inv_mul]
  refine h.trans (EReal.sub_le_sub le_rfl ?_)
  exact_mod_cast ENNReal.div_self_le_one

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

/-- If the masses of the measures of `S` are bounded by a finite constant, a numeraire e-variable is
almost everywhere positive. -/
theorem IsNumeraire.ae_ne_zero (hX : IsNumeraire X S P) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hS : ∀ μ ∈ S, μ univ ≤ C) : ∀ᵐ ω ∂P, X ω ≠ 0 :=
  IsNumeraireFor.ae_ne_zero_of_measure_univ_le hX (by simp) hC hS

/-- If the alternative `P`, a probability measure or zero, is in the effective null of `S`, and the
measures of `S` have mass at most `1`, then `1` is a numeraire of the e-variables for `S`, for
every utility. -/
theorem isNumeraireFor_one_of_mem_effectiveSet [IsZeroOrProbabilityMeasure P] (U : EVarUtility)
    (hS : ∀ μ ∈ S, μ univ ≤ 1) (hP : P ∈ effectiveSet S) :
    IsNumeraireFor U 1 {Y | IsEVar Y S} P :=
  (isEVarClass_isEVar S hS).isNumeraireFor_one_iff.2 <|
    .inr fun Y hY ↦ isEVar_singleton_iff.2 ⟨hY.measurable, mem_effectiveSet_iff.1 hP Y hY⟩

/-- **The likelihood ratio as a numeraire**: let `P`, a probability measure or zero, be absolutely
continuous with respect to `Q` and have a Lebesgue decomposition with respect to it, for example if
`Q` is σ-finite. If `dP/dQ` is an e-variable for `S` and `Q` is in the effective null of `S`, then
`dP/dQ` is a numeraire e-variable for `S`. -/
theorem _root_.MeasureTheory.Measure.AbsolutelyContinuous.isNumeraire_rnDeriv_of_mem_effectiveSet
    [IsZeroOrProbabilityMeasure P] [P.HaveLebesgueDecomposition Q] (hPQ : P ≪ Q)
    (hX : IsEVar (P.rnDeriv Q) S) (hQ : Q ∈ effectiveSet S) :
    IsNumeraire (P.rnDeriv Q) S P := by
  have hmeas := Measure.measurable_rnDeriv P Q
  refine isNumeraire_iff.2 ⟨hX, fun Y hY ↦ ?_⟩
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure P
  · simp
  have h_one : P {ω | P.rnDeriv Q ω ≠ 0 ∧ P.rnDeriv Q ω ≠ ∞} = 1 := by
    refine (measure_congr (Filter.eventuallyEqSet_univ.2 ?_)).trans measure_univ
    filter_upwards [Measure.rnDeriv_pos hPQ, hPQ.ae_le (Measure.rnDeriv_ne_top P Q)] with ω h₁ h₂
    exact ⟨h₁.ne', h₂⟩
  calc ∫⁻ ω, Y ω / P.rnDeriv Q ω ∂P
      = ∫⁻ ω, P.rnDeriv Q ω * (Y ω / P.rnDeriv Q ω) ∂Q :=
        (lintegral_rnDeriv_mul hPQ (hY.measurable.div hmeas).aemeasurable).symm
    _ ≤ ∫⁻ ω, Y ω ∂Q := lintegral_mono fun _ ↦ ENNReal.mul_div_le
    _ ≤ P {ω | P.rnDeriv Q ω ≠ 0 ∧ P.rnDeriv Q ω ≠ ∞} :=
        h_one ▸ mem_effectiveSet_iff.1 hQ Y hY

/-- **The numeraire for one law**: if `P`, a probability measure or zero, is absolutely continuous
with respect to `Q` and has a Lebesgue decomposition with respect to it, for example if `Q` is
σ-finite, the likelihood ratio `dP/dQ` is a numeraire e-variable for `{Q}`. -/
theorem _root_.MeasureTheory.Measure.AbsolutelyContinuous.isNumeraire_rnDeriv
    [IsZeroOrProbabilityMeasure P] [P.HaveLebesgueDecomposition Q] (hPQ : P ≪ Q) :
    IsNumeraire (P.rnDeriv Q) {Q} P :=
  hPQ.isNumeraire_rnDeriv_of_mem_effectiveSet
    (isEVar_singleton_iff.2 ⟨Measure.measurable_rnDeriv P Q,
      (Measure.lintegral_rnDeriv hPQ).trans_le prob_le_one⟩)
    (subset_effectiveSet rfl)

end TauCeti
