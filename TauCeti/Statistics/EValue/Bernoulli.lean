/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.InformationTheory.KullbackLeibler.Bernoulli
public import TauCeti.MeasureTheory.Integral.EReal.Basic
public import TauCeti.Statistics.EValue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.MeasureTheory.Integral.EReal.Jensen
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Topology.UnitInterval.NNReal

/-!
# E-variables for Bernoulli laws

This file computes the e-variables for the Bernoulli laws `Ber(true, false, q)` on `Bool` whose
parameter `q` is at most `δ`, or at least `η`, and the best one among them against a Bernoulli law
of parameter `p`. These one-sided hypotheses on the parameter of a coin are the simplest composite
null hypotheses.

The integral of a function against `Ber(true, false, q)` is affine in `q`. So a function is an
e-variable for all the parameters `q ≤ δ` if and only if it is one for the two parameters `0` and
`δ`. If `0 < δ < 1` and `δ ≤ p`, the best e-variable `X` against `Ber(true, false, p)` is the
likelihood ratio of `Ber(true, false, p)` and `Ber(true, false, δ)`: it is an e-variable for all the
parameters `q ≤ δ`, and for the law `Ber(true, false, p)` it is positive almost everywhere and
`∫ Y / X ≤ 1` for every e-variable `Y`. These are the conditions which define the numeraire
e-variable of Larsson, Ramdas and Ruf. The greatest expected logarithm of an e-variable is
the binary relative entropy `klBin p δ`, the same value as for the null with the single law
`Ber(true, false, δ)`. If `p ≤ δ`, the alternative is in the null, and the greatest expected
logarithm is `0`, for the e-variable `1`.

## Main definitions

* `TauCeti.bernoulliRatio p q`: the likelihood ratio of the Bernoulli laws of parameters `p` and
  `q`, with value `p / q` at `true` and `(1 - p) / (1 - q)` at `false`.

## Main statements

* `TauCeti.isEVar_bernoulliMeasure_iff`, `TauCeti.isEVar_bernoulliMeasure_Iic_iff`,
  `TauCeti.isEVar_bernoulliMeasure_Ici_iff`: the e-variables for one Bernoulli law, and for those of
  parameter at most `δ` or at least `η`.
* `TauCeti.isEVar_bernoulliRatio_Iic`, `TauCeti.isEVar_bernoulliRatio_Ici`: the likelihood ratio is
  an e-variable for the one-sided nulls.
* `TauCeti.ae_bernoulliRatio_ne_zero`, `TauCeti.lintegral_div_bernoulliRatio_le`: the positivity and
  the first-order condition for the likelihood ratio.
* `TauCeti.isGreatest_erealIntegral_log_bernoulliMeasure`,
  `TauCeti.isGreatest_erealIntegral_log_bernoulliMeasure_Iic`,
  `TauCeti.isGreatest_erealIntegral_log_bernoulliMeasure_Ici`: the greatest expected logarithm of
  an e-variable is `klBin p δ`.
* `TauCeti.isGreatest_erealIntegral_log_bernoulliMeasure_of_mem`: it is `0` if the alternative is in
  the null.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2025 Rémy Degenne:
file `Statlib/EValues/Bernoulli.lean` by Rémy Degenne and Gaëtan Serré, declarations
`isEVar_bernoulli_iff`, `isNumeraire_bernoulli`, `maxUtility_bernoulli`,
`maxUtility_bernoulli_singleton`, `image_map_not_bernoulli` and `maxUtility_bernoulli_ge`. The
upper bound on the expected logarithms is proved here directly from the inequality `log x ≤ x - 1`.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal

namespace TauCeti

variable {p q δ η : I} {X Y : Bool → ℝ≥0∞}

/-- The integral of a function with values in `[0, ∞]` against a Bernoulli law on `Bool`. -/
private theorem lintegral_bernoulliMeasure_bool (q : I) (X : Bool → ℝ≥0∞) :
    ∫⁻ b, X b ∂Ber(true, false, q) =
      ENNReal.ofReal q * X true + ENNReal.ofReal (1 - q) * X false := by
  rw [Probability.lintegral_bernoulliMeasure, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul,
    smul_eq_mul, coe_toNNReal_symm, ← ENNReal.ofReal_coe_nnreal, coe_toNNReal]

/-! ### The e-variables -/

/-- The e-variables for one Bernoulli law. -/
theorem isEVar_bernoulliMeasure_iff :
    IsEVar X {Ber(true, false, q)} ↔
      ENNReal.ofReal q * X true + ENNReal.ofReal (1 - q) * X false ≤ 1 := by
  simp [measurable_of_finite, lintegral_bernoulliMeasure_bool]

/-- The e-variables for the Bernoulli laws of parameter at most `δ`: the integral is affine in the
parameter, so it is enough to bound it for the parameters `0` and `δ`. -/
theorem isEVar_bernoulliMeasure_Iic_iff :
    IsEVar X (bernoulliMeasure true false '' Iic δ) ↔
      X false ≤ 1 ∧ ENNReal.ofReal δ * X true + ENNReal.ofReal (1 - δ) * X false ≤ 1 := by
  refine ⟨fun hX ↦ ⟨?_, ?_⟩, fun ⟨h0, hδ⟩ ↦ ⟨measurable_of_finite X, ?_⟩⟩
  · simpa using hX.lintegral_le_one (mem_image_of_mem _ (mem_Iic.2 nonneg'))
  · rw [← lintegral_bernoulliMeasure_bool]
    exact hX.lintegral_le_one (mem_image_of_mem _ self_mem_Iic)
  rintro _ ⟨q, hq : q ≤ δ, rfl⟩
  -- the law of parameter `q` is a mixture of those of parameters `δ` and `0`
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (q : ℝ) = t * δ :=
    ⟨q / δ, div_nonneg (nonneg q) (nonneg δ), div_le_one_of_le₀ hq (nonneg δ),
      (div_mul_cancel_of_imp fun h ↦ le_antisymm (h ▸ hq) (nonneg q)).symm⟩
  have hδ1 : (0 : ℝ) ≤ 1 - δ := unitInterval.one_sub_nonneg δ
  calc ∫⁻ b, X b ∂Ber(true, false, q)
    _ = ENNReal.ofReal t * (ENNReal.ofReal δ * X true + ENNReal.ofReal (1 - δ) * X false) +
        ENNReal.ofReal (1 - t) * X false := by
      rw [lintegral_bernoulliMeasure_bool, ht, show 1 - t * (δ : ℝ) = t * (1 - δ) + (1 - t) by ring,
        ENNReal.ofReal_mul ht0, ENNReal.ofReal_add (by positivity) (sub_nonneg.2 ht1),
        ENNReal.ofReal_mul ht0]
      ring
    _ ≤ ENNReal.ofReal t * 1 + ENNReal.ofReal (1 - t) * 1 := by gcongr
    _ = 1 := by
      rw [mul_one, mul_one, ← ENNReal.ofReal_add ht0 (sub_nonneg.2 ht1), add_sub_cancel,
        ENNReal.ofReal_one]

/-- The negation exchanges the parameters at most `σ η` and those at least `η`. -/
private theorem image_map_not_bernoulliMeasure_Iic (η : I) :
    Measure.map not '' (bernoulliMeasure true false '' Iic (σ η)) =
      bernoulliMeasure true false '' Ici η := by
  have h (q : I) : Ber(true, false, q).map not = Ber(true, false, σ q) := by
    rw [map_bernoulliMeasure, Bool.not_true, Bool.not_false, bernoulliMeasure_def,
      bernoulliMeasure_def, symm_symm, add_comm]
  have hσ : σ '' Iic (σ η) = Ici η := by
    rw [← Icc_bot, ← Icc_top, symm_image_Icc, symm_symm]
    exact congrArg (Icc η) symm_zero
  rw [image_image, ← hσ, image_image]
  simp_rw [h]

/-- The e-variables for the Bernoulli laws of parameter at least `η`. -/
theorem isEVar_bernoulliMeasure_Ici_iff :
    IsEVar X (bernoulliMeasure true false '' Ici η) ↔
      X true ≤ 1 ∧ ENNReal.ofReal η * X true + ENNReal.ofReal (1 - η) * X false ≤ 1 := by
  rw [← image_map_not_bernoulliMeasure_Iic,
    isEVar_image_map_iff (measurable_of_finite X) (measurable_of_finite _),
    isEVar_bernoulliMeasure_Iic_iff]
  simp [add_comm]

/-! ### The likelihood ratio -/

/-- The likelihood ratio of the Bernoulli laws of parameters `p` and `q`: its value is `p / q` at
`true` and `(1 - p) / (1 - q)` at `false`. The quotients are those of real numbers, with value `0`
if the denominator is `0`. -/
noncomputable def bernoulliRatio (p q : I) (b : Bool) : ℝ≥0∞ :=
  cond b (ENNReal.ofReal (p / q)) (ENNReal.ofReal ((1 - p) / (1 - q)))

/-- The likelihood ratio at `true`. -/
@[simp]
theorem bernoulliRatio_true (p q : I) : bernoulliRatio p q true = ENNReal.ofReal (p / q) := (rfl)

/-- The likelihood ratio at `false`. -/
@[simp]
theorem bernoulliRatio_false (p q : I) :
    bernoulliRatio p q false = ENNReal.ofReal ((1 - p) / (1 - q)) := (rfl)

/-- The likelihood ratio is finite. -/
@[simp]
theorem bernoulliRatio_ne_top (p q : I) (b : Bool) : bernoulliRatio p q b ≠ ∞ := by
  cases b <;> simp

/-- The likelihood ratio is an e-variable for the law in the denominator. -/
theorem isEVar_bernoulliRatio (p q : I) : IsEVar (bernoulliRatio p q) {Ber(true, false, q)} := by
  have h {a : ℝ} (ha : 0 ≤ a) (c : ℝ) : c * (a / c) ≤ a := by
    rw [mul_div_left_comm]
    exact mul_le_of_le_one_right ha (div_self_le_one c)
  have hq := unitInterval.one_sub_nonneg q
  have hp := unitInterval.one_sub_nonneg p
  rw [isEVar_bernoulliMeasure_iff, bernoulliRatio_true, bernoulliRatio_false,
    ← ENNReal.ofReal_mul (nonneg q), ← ENNReal.ofReal_mul hq,
    ← ENNReal.ofReal_add (mul_nonneg (nonneg q) (div_nonneg (nonneg p) (nonneg q)))
      (mul_nonneg hq (div_nonneg hp hq)), ENNReal.ofReal_le_one]
  linarith [h (nonneg p) q, h hp (1 - q)]

/-- For `δ ≤ p`, the likelihood ratio of the Bernoulli laws of parameters `p` and `δ` is an
e-variable for the Bernoulli laws of parameter at most `δ`. -/
theorem isEVar_bernoulliRatio_Iic (hδp : δ ≤ p) :
    IsEVar (bernoulliRatio p δ) (bernoulliMeasure true false '' Iic δ) := by
  refine isEVar_bernoulliMeasure_Iic_iff.2
    ⟨?_, isEVar_bernoulliMeasure_iff.1 (isEVar_bernoulliRatio p δ)⟩
  rw [bernoulliRatio_false, ENNReal.ofReal_le_one]
  exact div_le_one_of_le₀ (sub_le_sub_left (Subtype.coe_le_coe.2 hδp) 1)
    (unitInterval.one_sub_nonneg δ)

/-- For `p ≤ η`, the likelihood ratio of the Bernoulli laws of parameters `p` and `η` is an
e-variable for the Bernoulli laws of parameter at least `η`. -/
theorem isEVar_bernoulliRatio_Ici (hpη : p ≤ η) :
    IsEVar (bernoulliRatio p η) (bernoulliMeasure true false '' Ici η) := by
  refine isEVar_bernoulliMeasure_Ici_iff.2
    ⟨?_, isEVar_bernoulliMeasure_iff.1 (isEVar_bernoulliRatio p η)⟩
  rw [bernoulliRatio_true, ENNReal.ofReal_le_one]
  exact div_le_one_of_le₀ hpη (nonneg η)

/-- For `0 < q < 1`, the likelihood ratio is positive almost everywhere for the law in the
numerator. -/
theorem ae_bernoulliRatio_ne_zero (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ᵐ b ∂Ber(true, false, p), bernoulliRatio p q b ≠ 0 := by
  have hq0' : (0 : ℝ) < q := hq0
  have hq1' : (0 : ℝ) < 1 - q := sub_pos.2 hq1
  rw [bernoulliMeasure_def, ae_add_measure_iff]
  constructor
  · rcases (nonneg p).eq_or_lt with hp | hp
    · simp [show p = 0 from Subtype.ext hp.symm]
    · refine Measure.ae_smul_measure ?_ _
      simp [ae_dirac_eq, div_pos hp hq0']
  · rcases (unitInterval.one_sub_nonneg p).eq_or_lt with hp | hp
    · simp [show p = 1 from Subtype.ext (sub_eq_zero.1 hp.symm).symm]
    · refine Measure.ae_smul_measure ?_ _
      simp [ae_dirac_eq, div_pos hp hq1']

/-- **The first-order condition for the likelihood ratio.** For `0 < q < 1`, the integral of the
ratio of `Y` and the likelihood ratio, against the law in the numerator, is at most the integral of
`Y` against the law in the denominator. In particular it is at most `1` for an e-variable `Y`. -/
theorem lintegral_div_bernoulliRatio_le (hq0 : 0 < q) (hq1 : q < 1) (Y : Bool → ℝ≥0∞) :
    ∫⁻ b, Y b / bernoulliRatio p q b ∂Ber(true, false, p) ≤ ∫⁻ b, Y b ∂Ber(true, false, q) := by
  have h {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (y : ℝ≥0∞) :
      ENNReal.ofReal a * (y / ENNReal.ofReal (a / c)) ≤ ENNReal.ofReal c * y := by
    rcases ha.eq_or_lt with rfl | ha
    · simp
    refine le_of_eq ?_
    rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div, mul_comm y,
      ← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_div_cancel₀ c ha.ne']
  rw [lintegral_bernoulliMeasure_bool, lintegral_bernoulliMeasure_bool]
  exact add_le_add (h (nonneg p) hq0 _) (h (unitInterval.one_sub_nonneg p) (sub_pos.2 hq1) _)

/-! ### Expected logarithms -/

/-- For `0 < q < 1`, the expected logarithm of the likelihood ratio is the binary relative
entropy. -/
theorem erealIntegral_log_bernoulliRatio (hq0 : 0 < q) (hq1 : q < 1) :
    erealIntegral Ber(true, false, p) (fun b ↦ ENNReal.log (bernoulliRatio p q b)) =
      (klBin p q : ℝ) := by
  have h {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
      (a : EReal) * ENNReal.log (ENNReal.ofReal (a / c)) = (a * Real.log (a / c) : ℝ) := by
    rcases ha.eq_or_lt with rfl | ha
    · simp
    · rw [ENNReal.log_ofReal_of_pos (by positivity), EReal.coe_mul]
  have hq1' : (0 : ℝ) < 1 - q := sub_pos.2 hq1
  rw [Probability.erealIntegral_bernoulliMeasure, bernoulliRatio_true, bernoulliRatio_false,
    h (nonneg p) hq0, h (unitInterval.one_sub_nonneg p) hq1', ← EReal.coe_add, klBin_def]

/-- The inequality `log x ≤ x - 1` for `x = c y / a`, multiplied by `a ≥ 0`. -/
private theorem coe_mul_log_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) {y : ℝ≥0∞} (hy : y ≠ ∞) :
    (a : EReal) * ENNReal.log y ≤ (a * Real.log (a / c) + c * y.toReal - a : ℝ) := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa [← EReal.coe_mul] using mul_nonneg hc.le y.toReal_nonneg
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [EReal.coe_mul_bot_of_pos ha]
  have hy' := ENNReal.toReal_pos hy0 hy
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < c * y.toReal / a by positivity)) ha.le
  rw [Real.log_div (by positivity) ha.ne', Real.log_mul hc.ne' hy'.ne', mul_sub, mul_sub, mul_add,
    mul_div_cancel₀ _ ha.ne'] at h
  rw [← ENNReal.ofReal_toReal hy, ENNReal.log_ofReal_of_pos hy', ← EReal.coe_mul,
    EReal.coe_le_coe_iff, ENNReal.toReal_ofReal hy'.le, Real.log_div ha.ne' hc.ne']
  linarith

/-- For `0 < q < 1`, the expected logarithm under the Bernoulli law of parameter `p` of an
e-variable for the Bernoulli law of parameter `q` is at most the binary relative entropy. -/
theorem IsEVar.erealIntegral_log_le_klBin (hY : IsEVar Y {Ber(true, false, q)}) (hq0 : 0 < q)
    (hq1 : q < 1) :
    erealIntegral Ber(true, false, p) (fun b ↦ ENNReal.log (Y b)) ≤ (klBin p q : ℝ) := by
  have hq0' : (0 : ℝ) < q := hq0
  have hq1' : (0 : ℝ) < 1 - q := sub_pos.2 hq1
  have h := isEVar_bernoulliMeasure_iff.1 hY
  have hfin := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top ENNReal.one_ne_top h)
  have htrue : Y true ≠ ∞ := fun h ↦ by simp [h, ENNReal.mul_top, hq0'] at hfin
  have hfalse : Y false ≠ ∞ := fun h ↦ by simp [h, ENNReal.mul_top, hq1] at hfin
  have hreal : q * (Y true).toReal + (1 - q) * (Y false).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top h
    rwa [ENNReal.toReal_add hfin.1 hfin.2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hq0'.le, ENNReal.toReal_ofReal hq1'.le, ENNReal.toReal_one] at this
  rw [Probability.erealIntegral_bernoulliMeasure]
  refine (add_le_add (coe_mul_log_le (nonneg p) hq0' htrue)
    (coe_mul_log_le (unitInterval.one_sub_nonneg p) hq1' hfalse)).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, klBin_def]
  linarith

/-- For `0 < q < 1`, the greatest expected logarithm under the Bernoulli law of parameter `p` of an
e-variable for the Bernoulli law of parameter `q` is the binary relative entropy `klBin p q`. -/
theorem isGreatest_erealIntegral_log_bernoulliMeasure (hq0 : 0 < q) (hq1 : q < 1) :
    IsGreatest ((fun X ↦ erealIntegral Ber(true, false, p) fun b ↦ ENNReal.log (X b)) ''
      {X | IsEVar X {Ber(true, false, q)}}) (klBin p q : ℝ) :=
  ⟨⟨_, isEVar_bernoulliRatio p q, erealIntegral_log_bernoulliRatio hq0 hq1⟩,
    forall_mem_image.2 fun _ hX ↦ IsEVar.erealIntegral_log_le_klBin hX hq0 hq1⟩

/-- For `0 < δ < 1` and `δ ≤ p`, the greatest expected logarithm under the Bernoulli law of
parameter `p` of an e-variable for the Bernoulli laws of parameter at most `δ` is the binary
relative entropy `klBin p δ`. -/
theorem isGreatest_erealIntegral_log_bernoulliMeasure_Iic (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδp : δ ≤ p) :
    IsGreatest ((fun X ↦ erealIntegral Ber(true, false, p) fun b ↦ ENNReal.log (X b)) ''
      {X | IsEVar X (bernoulliMeasure true false '' Iic δ)}) (klBin p δ : ℝ) :=
  ⟨⟨_, isEVar_bernoulliRatio_Iic hδp, erealIntegral_log_bernoulliRatio hδ0 hδ1⟩,
    forall_mem_image.2 fun _ hX ↦ (hX.anti (singleton_subset_iff.2
      (mem_image_of_mem _ self_mem_Iic))).erealIntegral_log_le_klBin hδ0 hδ1⟩

/-- For `0 < η < 1` and `p ≤ η`, the greatest expected logarithm under the Bernoulli law of
parameter `p` of an e-variable for the Bernoulli laws of parameter at least `η` is the binary
relative entropy `klBin p η`. -/
theorem isGreatest_erealIntegral_log_bernoulliMeasure_Ici (hη0 : 0 < η) (hη1 : η < 1)
    (hpη : p ≤ η) :
    IsGreatest ((fun X ↦ erealIntegral Ber(true, false, p) fun b ↦ ENNReal.log (X b)) ''
      {X | IsEVar X (bernoulliMeasure true false '' Ici η)}) (klBin p η : ℝ) :=
  ⟨⟨_, isEVar_bernoulliRatio_Ici hpη, erealIntegral_log_bernoulliRatio hη0 hη1⟩,
    forall_mem_image.2 fun _ hX ↦ (hX.anti (singleton_subset_iff.2
      (mem_image_of_mem _ self_mem_Ici))).erealIntegral_log_le_klBin hη0 hη1⟩

/-- If the parameter `p` of the alternative is in the set `s` of the parameters of the null, the
greatest expected logarithm of an e-variable is `0`. For the parameters at most `δ` this is the case
`p ≤ δ`, and for those at least `η` the case `η ≤ p`. -/
theorem isGreatest_erealIntegral_log_bernoulliMeasure_of_mem {s : Set I} (hp : p ∈ s) :
    IsGreatest ((fun X ↦ erealIntegral Ber(true, false, p) fun b ↦ ENNReal.log (X b)) ''
      {X | IsEVar X (bernoulliMeasure true false '' s)}) 0 := by
  refine ⟨⟨1, isEVar_one_iff.2 (forall_mem_image.2 fun q _ ↦ by simp), by simp⟩,
    forall_mem_image.2 fun X hX ↦ ?_⟩
  -- Jensen's inequality for the logarithm
  refine (strictConcaveOn_log_Ioi.concaveOn.erealIntegral_le_map_lintegral
    ENNReal.continuous_log.lowerSemicontinuous ENNReal.continuous_log.continuousAt
    (fun _ ↦ ENNReal.log_ofReal_of_pos) hX.measurable.aemeasurable).trans ?_
  simpa using hX.lintegral_le_one (mem_image_of_mem _ hp)

end TauCeti
