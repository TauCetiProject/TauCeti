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

* `TauCeti.bernoulliLikelihoodRatio p q`: the likelihood ratio of the Bernoulli laws of parameters
  `p` and `q`, with value `p / q` at `true` and `(1 - p) / (1 - q)` at `false`.

## Main statements

* `TauCeti.isEVar_bernoulliMeasure_iff`, `TauCeti.isEVar_bernoulliMeasure_Iic_iff`,
  `TauCeti.isEVar_bernoulliMeasure_Ici_iff`: the e-variables for one Bernoulli law, and for those of
  parameter at most `δ` or at least `η`.
* `TauCeti.withDensity_bernoulliLikelihoodRatio`: the likelihood ratio is the density of one law
  with respect to the other.
* `TauCeti.isEVar_bernoulliLikelihoodRatio_Iic`, `TauCeti.isEVar_bernoulliLikelihoodRatio_Ici`: the
  likelihood ratio is an e-variable for the one-sided nulls.
* `TauCeti.ae_bernoulliLikelihoodRatio_ne_zero`,
  `TauCeti.lintegral_div_bernoulliLikelihoodRatio_le`: the positivity and the first-order condition
  for the likelihood ratio.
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
open scoped ENNReal NNReal

namespace TauCeti

variable {p q δ η : I} {X Y : Bool → ℝ≥0∞}

/-! ### The e-variables -/

/-- The e-variables for one Bernoulli law. -/
theorem isEVar_bernoulliMeasure_iff :
    IsEVar X {Ber(true, false, q)} ↔
      ENNReal.ofReal q * X true + ENNReal.ofReal (1 - q) * X false ≤ 1 := by
  simp [measurable_of_finite, Probability.lintegral_bernoulliMeasure_eq_ofReal]

/-- The e-variables for the Bernoulli laws of parameter at most `δ`: the integral is affine in the
parameter, so it is enough to bound it for the parameters `0` and `δ`. -/
theorem isEVar_bernoulliMeasure_Iic_iff :
    IsEVar X (bernoulliMeasure true false '' Iic δ) ↔
      X false ≤ 1 ∧ ENNReal.ofReal δ * X true + ENNReal.ofReal (1 - δ) * X false ≤ 1 := by
  refine ⟨fun hX ↦ ⟨?_, ?_⟩, fun ⟨h0, hδ⟩ ↦ ⟨measurable_of_finite X, ?_⟩⟩
  · simpa using hX.lintegral_le_one (mem_image_of_mem _ (mem_Iic.2 nonneg'))
  · rw [← Probability.lintegral_bernoulliMeasure_eq_ofReal]
    exact hX.lintegral_le_one (mem_image_of_mem _ self_mem_Iic)
  rintro _ ⟨q, hq : q ≤ δ, rfl⟩
  -- the law of parameter `q` is a mixture of those of parameters `δ` and `0`
  obtain ⟨t, ht1, ht⟩ : ∃ t : ℝ≥0, t ≤ 1 ∧ (q : ℝ) = t * δ := by
    refine ⟨toNNReal q / toNNReal δ, div_le_one_of_le₀ (toNNReal_le_toNNReal.2 hq) zero_le, ?_⟩
    rw [NNReal.coe_div, coe_toNNReal, coe_toNNReal, div_mul_cancel_of_imp fun h ↦ ?_]
    exact le_antisymm (h ▸ Subtype.coe_le_coe.2 hq) (nonneg q)
  have ht' : t + (1 - t) = 1 := add_tsub_cancel_of_le ht1
  rw [Probability.bernoulliMeasure_eq_smul_add_smul true false (p := δ) (q := 0) ht' (by simp [ht]),
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    Probability.lintegral_bernoulliMeasure_eq_ofReal, bernoulliMeasure_zero, lintegral_dirac]
  calc t • (ENNReal.ofReal δ * X true + ENNReal.ofReal (1 - δ) * X false) + (1 - t) • X false
    _ ≤ t • (1 : ℝ≥0∞) + (1 - t) • (1 : ℝ≥0∞) := by gcongr
    _ = 1 := by rw [← add_smul, ht', one_smul]

/-- The negation exchanges the parameters at most `σ η` and those at least `η`. -/
private theorem image_map_not_bernoulliMeasure_Iic (η : I) :
    Measure.map not '' (bernoulliMeasure true false '' Iic (σ η)) =
      bernoulliMeasure true false '' Ici η := by
  have h (q : I) : Ber(true, false, q).map not = Ber(true, false, σ q) := by
    rw [map_bernoulliMeasure, Bool.not_true, Bool.not_false, Probability.bernoulliMeasure_symm]
  have hσ : σ '' Iic (σ η) = Ici η := by
    ext
    simp [symm_involutive.image_eq_preimage_symm]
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
`true` and `(1 - p) / (1 - q)` at `false`. The quotients are those of `[0, ∞]`: if the denominator
is `0`, the value is `∞` for a positive numerator, and `0` for the numerator `0`. -/
noncomputable def bernoulliLikelihoodRatio (p q : I) (b : Bool) : ℝ≥0∞ :=
  cond b (ENNReal.ofReal p / ENNReal.ofReal q) (ENNReal.ofReal (1 - p) / ENNReal.ofReal (1 - q))

/-- The likelihood ratio at `true`. -/
@[simp]
theorem bernoulliLikelihoodRatio_true (p q : I) :
    bernoulliLikelihoodRatio p q true = ENNReal.ofReal p / ENNReal.ofReal q := (rfl)

/-- The likelihood ratio at `false`. -/
@[simp]
theorem bernoulliLikelihoodRatio_false (p q : I) :
    bernoulliLikelihoodRatio p q false = ENNReal.ofReal (1 - p) / ENNReal.ofReal (1 - q) := (rfl)

/-- For `0 < q < 1`, the likelihood ratio is finite. -/
theorem bernoulliLikelihoodRatio_ne_top (hq0 : 0 < q) (hq1 : q < 1) (b : Bool) :
    bernoulliLikelihoodRatio p q b ≠ ∞ := by
  cases b
  · rw [bernoulliLikelihoodRatio_false]
    exact ENNReal.div_ne_top ENNReal.ofReal_ne_top (by simpa using hq1)
  · rw [bernoulliLikelihoodRatio_true]
    exact ENNReal.div_ne_top ENNReal.ofReal_ne_top (by simpa using hq0)

/-- The likelihood ratio is the density of the Bernoulli law of parameter `p` with respect to that
of parameter `q`. The hypotheses say that the first law is absolutely continuous with respect to the
second one; they hold if `0 < q < 1`. -/
theorem withDensity_bernoulliLikelihoodRatio (h0 : q = 0 → p = 0) (h1 : q = 1 → p = 1) :
    Ber(true, false, q).withDensity (bernoulliLikelihoodRatio p q) = Ber(true, false, p) := by
  have hq0 : ENNReal.ofReal q = 0 → ENNReal.ofReal p = 0 := fun h ↦ by
    have hq : q = 0 := Set.Icc.coe_eq_zero.1 ((ENNReal.ofReal_eq_zero.1 h).antisymm (nonneg q))
    simp [h0 hq]
  have hq1 : ENNReal.ofReal (1 - q) = 0 → ENNReal.ofReal (1 - p) = 0 := fun h ↦ by
    have hq : q = 1 :=
      Set.Icc.coe_eq_one.1 ((le_one q).antisymm (sub_nonpos.1 (ENNReal.ofReal_eq_zero.1 h)))
    simp [h1 hq]
  refine Measure.ext fun s hs ↦ ?_
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, ← lintegral_indicator_one hs,
    Probability.lintegral_bernoulliMeasure_eq_ofReal,
    Probability.lintegral_bernoulliMeasure_eq_ofReal]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
    simp [ht, hf, ENNReal.mul_div_cancel' hq0, ENNReal.mul_div_cancel' hq1]

/-- The likelihood ratio is an e-variable for the law in the denominator. -/
theorem isEVar_bernoulliLikelihoodRatio (p q : I) :
    IsEVar (bernoulliLikelihoodRatio p q) {Ber(true, false, q)} := by
  rw [isEVar_bernoulliMeasure_iff, bernoulliLikelihoodRatio_true, bernoulliLikelihoodRatio_false]
  refine (add_le_add ENNReal.mul_div_le ENNReal.mul_div_le).trans_eq ?_
  rw [← ENNReal.ofReal_add (nonneg p) (unitInterval.one_sub_nonneg p), add_sub_cancel,
    ENNReal.ofReal_one]

/-- For `δ ≤ p`, the likelihood ratio of the Bernoulli laws of parameters `p` and `δ` is an
e-variable for the Bernoulli laws of parameter at most `δ`. -/
theorem isEVar_bernoulliLikelihoodRatio_Iic (hδp : δ ≤ p) :
    IsEVar (bernoulliLikelihoodRatio p δ) (bernoulliMeasure true false '' Iic δ) := by
  refine isEVar_bernoulliMeasure_Iic_iff.2
    ⟨?_, isEVar_bernoulliMeasure_iff.1 (isEVar_bernoulliLikelihoodRatio p δ)⟩
  rw [bernoulliLikelihoodRatio_false]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (Subtype.coe_le_coe.2 hδp) 1)

/-- For `p ≤ η`, the likelihood ratio of the Bernoulli laws of parameters `p` and `η` is an
e-variable for the Bernoulli laws of parameter at least `η`. -/
theorem isEVar_bernoulliLikelihoodRatio_Ici (hpη : p ≤ η) :
    IsEVar (bernoulliLikelihoodRatio p η) (bernoulliMeasure true false '' Ici η) := by
  refine isEVar_bernoulliMeasure_Ici_iff.2
    ⟨?_, isEVar_bernoulliMeasure_iff.1 (isEVar_bernoulliLikelihoodRatio p η)⟩
  rw [bernoulliLikelihoodRatio_true]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  exact ENNReal.ofReal_le_ofReal (Subtype.coe_le_coe.2 hpη)

/-- The likelihood ratio is positive almost everywhere for the law in the numerator. -/
theorem ae_bernoulliLikelihoodRatio_ne_zero (p q : I) :
    ∀ᵐ b ∂Ber(true, false, p), bernoulliLikelihoodRatio p q b ≠ 0 := by
  rw [bernoulliMeasure_def, ae_add_measure_iff]
  constructor
  · rcases (nonneg p).eq_or_lt with hp | hp
    · simp [Set.Icc.coe_eq_zero.1 hp.symm]
    · refine Measure.ae_smul_measure ?_ _
      simpa [ae_dirac_eq] using hp
  · rcases (unitInterval.one_sub_nonneg p).eq_or_lt with hp | hp
    · simp [Set.Icc.coe_eq_one.1 (sub_eq_zero.1 hp.symm).symm]
    · refine Measure.ae_smul_measure ?_ _
      simpa [ae_dirac_eq] using hp

/-- **The first-order condition for the likelihood ratio.** The integral of the ratio of `Y` and the
likelihood ratio, against the law in the numerator, is at most the integral of `Y` against the law
in the denominator. In particular it is at most `1` for an e-variable `Y`. -/
theorem lintegral_div_bernoulliLikelihoodRatio_le (p q : I) (Y : Bool → ℝ≥0∞) :
    ∫⁻ b, Y b / bernoulliLikelihoodRatio p q b ∂Ber(true, false, p) ≤
      ∫⁻ b, Y b ∂Ber(true, false, q) := by
  have h {a c : ℝ≥0∞} (ha : a ≠ ∞) (hc : c ≠ ∞) (y : ℝ≥0∞) : a * (y / (a / c)) ≤ c * y := by
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    rw [div_eq_mul_inv, ENNReal.inv_div (.inl hc) (.inr ha0), mul_left_comm, mul_comm c]
    gcongr
    exact ENNReal.mul_div_le
  rw [Probability.lintegral_bernoulliMeasure_eq_ofReal,
    Probability.lintegral_bernoulliMeasure_eq_ofReal, bernoulliLikelihoodRatio_true,
    bernoulliLikelihoodRatio_false]
  exact add_le_add (h ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top _)
    (h ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top _)

/-! ### Expected logarithms -/

/-- For `0 < q < 1`, the expected logarithm of the likelihood ratio is the binary relative
entropy. -/
theorem erealIntegral_log_bernoulliLikelihoodRatio (hq0 : 0 < q) (hq1 : q < 1) :
    erealIntegral Ber(true, false, p) (fun b ↦ ENNReal.log (bernoulliLikelihoodRatio p q b)) =
      (klBin p q : ℝ) := by
  have h {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
      (a : EReal) * ENNReal.log (ENNReal.ofReal a / ENNReal.ofReal c) =
        (a * Real.log (a / c) : ℝ) := by
    rw [← ENNReal.ofReal_div_of_pos hc]
    rcases ha.eq_or_lt with rfl | ha
    · simp
    · rw [ENNReal.log_ofReal_of_pos (by positivity), EReal.coe_mul]
  have hq1' : (0 : ℝ) < 1 - q := sub_pos.2 (coe_lt_one.2 hq1)
  rw [Probability.erealIntegral_bernoulliMeasure, bernoulliLikelihoodRatio_true,
    bernoulliLikelihoodRatio_false, h (nonneg p) (coe_pos.2 hq0),
    h (unitInterval.one_sub_nonneg p) hq1', ← EReal.coe_add, klBin_def]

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
  have hq0' : (0 : ℝ) < q := coe_pos.2 hq0
  have hq1' : (0 : ℝ) < 1 - q := sub_pos.2 (coe_lt_one.2 hq1)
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
  ⟨⟨_, isEVar_bernoulliLikelihoodRatio p q, erealIntegral_log_bernoulliLikelihoodRatio hq0 hq1⟩,
    forall_mem_image.2 fun _ hX ↦ IsEVar.erealIntegral_log_le_klBin hX hq0 hq1⟩

/-- For `0 < δ < 1` and `δ ≤ p`, the greatest expected logarithm under the Bernoulli law of
parameter `p` of an e-variable for the Bernoulli laws of parameter at most `δ` is the binary
relative entropy `klBin p δ`. -/
theorem isGreatest_erealIntegral_log_bernoulliMeasure_Iic (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδp : δ ≤ p) :
    IsGreatest ((fun X ↦ erealIntegral Ber(true, false, p) fun b ↦ ENNReal.log (X b)) ''
      {X | IsEVar X (bernoulliMeasure true false '' Iic δ)}) (klBin p δ : ℝ) :=
  ⟨⟨_, isEVar_bernoulliLikelihoodRatio_Iic hδp, erealIntegral_log_bernoulliLikelihoodRatio hδ0 hδ1⟩,
    forall_mem_image.2 fun _ hX ↦ (hX.anti (singleton_subset_iff.2
      (mem_image_of_mem _ self_mem_Iic))).erealIntegral_log_le_klBin hδ0 hδ1⟩

/-- For `0 < η < 1` and `p ≤ η`, the greatest expected logarithm under the Bernoulli law of
parameter `p` of an e-variable for the Bernoulli laws of parameter at least `η` is the binary
relative entropy `klBin p η`. -/
theorem isGreatest_erealIntegral_log_bernoulliMeasure_Ici (hη0 : 0 < η) (hη1 : η < 1)
    (hpη : p ≤ η) :
    IsGreatest ((fun X ↦ erealIntegral Ber(true, false, p) fun b ↦ ENNReal.log (X b)) ''
      {X | IsEVar X (bernoulliMeasure true false '' Ici η)}) (klBin p η : ℝ) :=
  ⟨⟨_, isEVar_bernoulliLikelihoodRatio_Ici hpη, erealIntegral_log_bernoulliLikelihoodRatio hη0 hη1⟩,
    forall_mem_image.2 fun _ hX ↦ (hX.anti (singleton_subset_iff.2
      (mem_image_of_mem _ self_mem_Ici))).erealIntegral_log_le_klBin hη0 hη1⟩

/-- If the parameter `p` of the alternative is in the set `s` of the parameters of the null, the
greatest expected logarithm of an e-variable is `0`. For the parameters at most `δ` this is the case
`p ≤ δ`, and for those at least `η` the case `η ≤ p`. -/
theorem isGreatest_erealIntegral_log_bernoulliMeasure_of_mem {s : Set I} (hp : p ∈ s) :
    IsGreatest ((fun X ↦ erealIntegral Ber(true, false, p) fun b ↦ ENNReal.log (X b)) ''
      {X | IsEVar X (bernoulliMeasure true false '' s)}) 0 :=
  isGreatest_erealIntegral_log_of_mem (forall_mem_image.2 fun _ _ ↦ by simp)
    (mem_image_of_mem _ hp)

end TauCeti
