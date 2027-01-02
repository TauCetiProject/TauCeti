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
public import TauCeti.Probability.Distributions.Bernoulli.LikelihoodRatio
public import TauCeti.Statistics.EValue.Basic
public import TauCeti.Statistics.EValue.EffectiveNull
public import TauCeti.Statistics.EValue.Utility.Maximal
import TauCeti.InformationTheory.KullbackLeibler.Integral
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
`δ`. If `0 < δ ≤ p`, the best e-variable `X` against `Ber(true, false, p)` is the likelihood ratio
of `Ber(true, false, p)` and `Ber(true, false, δ)`: it is an e-variable for all the parameters
`q ≤ δ`, and for the law `Ber(true, false, p)` it is positive almost everywhere and
`∫ Y / X ≤ 1` for every e-variable `Y`. These are the conditions which define the numeraire
e-variable of Larsson, Ramdas and Ruf. The greatest expected logarithm of an e-variable is
the binary relative entropy `klBin p δ`, the same value as for the null with the single law
`Ber(true, false, δ)`. If `p ≤ δ`, the alternative is in the null, and the greatest expected
logarithm is `0`, for the e-variable `1`. The results for the parameters `q ≥ η` are symmetric: if
`p ≤ η < 1`, the best e-variable is the likelihood ratio of `Ber(true, false, p)` and
`Ber(true, false, η)`, with expected logarithm `klBin p η`.

## Main statements

* `TauCeti.isEVar_bernoulliMeasure_iff`, `TauCeti.isEVar_bernoulliMeasure_Iic_iff`,
  `TauCeti.isEVar_bernoulliMeasure_Ici_iff`: the e-variables for one Bernoulli law, and for those of
  parameter at most `δ` or at least `η`.
* `TauCeti.isEVar_bernoulliLikelihoodRatio_Iic`, `TauCeti.isEVar_bernoulliLikelihoodRatio_Ici`: the
  likelihood ratio of the laws of parameters `p` and `δ` is an e-variable for the parameters at most
  `δ` if `δ ≤ p`, and that of the laws of parameters `p` and `η` is one for the parameters at least
  `η` if `p ≤ η`. The positivity of the likelihood ratio and the first-order condition are
  `TauCeti.ae_bernoulliLikelihoodRatio_ne_zero` and
  `TauCeti.lintegral_div_bernoulliLikelihoodRatio_le`.
* `TauCeti.isGreatest_erealIntegral_log_bernoulliMeasure`,
  `TauCeti.isGreatest_erealIntegral_log_bernoulliMeasure_Iic`,
  `TauCeti.isGreatest_erealIntegral_log_bernoulliMeasure_Ici`: the greatest expected logarithm of
  an e-variable against the law of parameter `p` is `klBin p q` for the null with the single law of
  parameter `q`, `klBin p δ` for the parameters at most `δ` if `δ ≤ p`, and `klBin p η` for the
  parameters at least `η` if `p ≤ η`. In each case the law of parameter `p` is assumed to be
  absolutely continuous with respect to the law of parameter `q`, `δ` or `η`. These are cases of
  `TauCeti.isGreatest_erealIntegral_log_bernoulliMeasure_of_isEVar`, which has the same assumption
  of absolute continuity and holds for every null for which the likelihood ratio is an e-variable
  and which has the law in its denominator in its effective null.
* `TauCeti.isGreatest_erealIntegral_log_bernoulliMeasure_of_mem`: it is `0` if the alternative is in
  the null.
* `TauCeti.maxEVarUtility_log_bernoulliMeasure_of_isEVar`,
  `TauCeti.maxEVarUtility_log_bernoulliMeasure`, `TauCeti.maxEVarUtility_log_bernoulliMeasure_Iic`,
  `TauCeti.maxEVarUtility_log_bernoulliMeasure_Ici`,
  `TauCeti.maxEVarUtility_log_bernoulliMeasure_of_mem`: the same values, under the same hypotheses,
  for the maximal expected logarithm `MeasureTheory.Measure.maxEVarUtility`.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2025 Rémy Degenne:
file `Statlib/EValues/Bernoulli.lean` by Rémy Degenne and Gaëtan Serré, declarations
`isEVar_bernoulli_iff`, `isNumeraire_bernoulli`, `maxUtility_bernoulli`,
`maxUtility_bernoulli_singleton`, `image_map_not_bernoulli` and `maxUtility_bernoulli_ge`. The
upper bound on the expected logarithms is deduced here from the first-order condition by
`TauCeti.isGreatest_erealIntegral_log`.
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

/-- The e-variables for the Bernoulli laws of parameter at least `η`. -/
theorem isEVar_bernoulliMeasure_Ici_iff :
    IsEVar X (bernoulliMeasure true false '' Ici η) ↔
      X true ≤ 1 ∧ ENNReal.ofReal η * X true + ENNReal.ofReal (1 - η) * X false ≤ 1 := by
  -- the negation exchanges the parameters at most `σ η` and those at least `η`
  have hσ : σ '' Iic (σ η) = Ici η := by
    ext
    simp [symm_involutive.image_eq_preimage_symm]
  have h : Measure.map not '' (bernoulliMeasure true false '' Iic (σ η)) =
      bernoulliMeasure true false '' Ici η := by
    simp_rw [← hσ, image_image, Probability.map_not_bernoulliMeasure]
  rw [← h, isEVar_image_map_iff (measurable_of_finite X) (measurable_of_finite _),
    isEVar_bernoulliMeasure_Iic_iff]
  simp [add_comm]

/-! ### The likelihood ratio -/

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

/-! ### Expected logarithms -/

/-- If the likelihood ratio of the Bernoulli laws of parameters `p` and `q` is an e-variable for a
null `S` which has the law of parameter `q` in its effective null, for example as an element, then
the greatest expected logarithm under the Bernoulli law of parameter `p` of an e-variable for `S` is
the binary relative entropy `klBin p q`. The hypotheses `h0` and `h1` say that the law of parameter
`p` is absolutely continuous with respect to that of parameter `q`; they hold if `0 < q < 1`. -/
theorem isGreatest_erealIntegral_log_bernoulliMeasure_of_isEVar {S : Set (Measure Bool)}
    (hS : IsEVar (bernoulliLikelihoodRatio p q) S) (hq : Ber(true, false, q) ∈ effectiveSet S)
    (h0 : q = 0 → p = 0) (h1 : q = 1 → p = 1) :
    IsGreatest ((fun X ↦ erealIntegral Ber(true, false, p) fun b ↦ ENNReal.log (X b)) ''
      {X | IsEVar X S}) (klBin p q : ℝ) := by
  have hinv := lintegral_div_bernoulliLikelihoodRatio_le p q 1
  simp only [Pi.one_apply, one_div, lintegral_one, measure_univ] at hinv
  rw [← erealIntegral_log_bernoulliLikelihoodRatio h0 h1]
  refine isGreatest_erealIntegral_log (fun Y hY ↦ hY.measurable.aemeasurable)
    (ne_top_of_le_ne_top ENNReal.one_ne_top hinv) hS fun Y hY ↦ ?_
  rw [measure_univ]
  exact (lintegral_div_bernoulliLikelihoodRatio_le p q Y).trans (mem_effectiveSet_iff.1 hq Y hY)

/-- The greatest expected logarithm under the Bernoulli law of parameter `p` of an e-variable for
the Bernoulli law of parameter `q` is the binary relative entropy `klBin p q`. The hypotheses say
that the first law is absolutely continuous with respect to the second one; they hold if
`0 < q < 1`. -/
theorem isGreatest_erealIntegral_log_bernoulliMeasure (h0 : q = 0 → p = 0) (h1 : q = 1 → p = 1) :
    IsGreatest ((fun X ↦ erealIntegral Ber(true, false, p) fun b ↦ ENNReal.log (X b)) ''
      {X | IsEVar X {Ber(true, false, q)}}) (klBin p q : ℝ) :=
  isGreatest_erealIntegral_log_bernoulliMeasure_of_isEVar (isEVar_bernoulliLikelihoodRatio p q)
    (subset_effectiveSet rfl) h0 h1

/-- The expected logarithm under the Bernoulli law of parameter `p` of an e-variable for the
Bernoulli law of parameter `q` is at most the binary relative entropy, if the first law is
absolutely continuous with respect to the second one. -/
theorem IsEVar.erealIntegral_log_le_klBin (hY : IsEVar Y {Ber(true, false, q)})
    (h0 : q = 0 → p = 0) (h1 : q = 1 → p = 1) :
    erealIntegral Ber(true, false, p) (fun b ↦ ENNReal.log (Y b)) ≤ (klBin p q : ℝ) :=
  (isGreatest_erealIntegral_log_bernoulliMeasure h0 h1).2 (mem_image_of_mem _ hY)

/-- For `δ ≤ p`, the greatest expected logarithm under the Bernoulli law of parameter `p` of an
e-variable for the Bernoulli laws of parameter at most `δ` is the binary relative entropy
`klBin p δ`. The hypothesis `h0` holds if `0 < δ`. -/
theorem isGreatest_erealIntegral_log_bernoulliMeasure_Iic (h0 : δ = 0 → p = 0) (hδp : δ ≤ p) :
    IsGreatest ((fun X ↦ erealIntegral Ber(true, false, p) fun b ↦ ENNReal.log (X b)) ''
      {X | IsEVar X (bernoulliMeasure true false '' Iic δ)}) (klBin p δ : ℝ) :=
  isGreatest_erealIntegral_log_bernoulliMeasure_of_isEVar (isEVar_bernoulliLikelihoodRatio_Iic hδp)
    (subset_effectiveSet (mem_image_of_mem _ self_mem_Iic)) h0
    fun h ↦ le_one'.antisymm (h ▸ hδp)

/-- For `p ≤ η`, the greatest expected logarithm under the Bernoulli law of parameter `p` of an
e-variable for the Bernoulli laws of parameter at least `η` is the binary relative entropy
`klBin p η`. The hypothesis `h1` holds if `η < 1`. -/
theorem isGreatest_erealIntegral_log_bernoulliMeasure_Ici (h1 : η = 1 → p = 1) (hpη : p ≤ η) :
    IsGreatest ((fun X ↦ erealIntegral Ber(true, false, p) fun b ↦ ENNReal.log (X b)) ''
      {X | IsEVar X (bernoulliMeasure true false '' Ici η)}) (klBin p η : ℝ) :=
  isGreatest_erealIntegral_log_bernoulliMeasure_of_isEVar (isEVar_bernoulliLikelihoodRatio_Ici hpη)
    (subset_effectiveSet (mem_image_of_mem _ self_mem_Ici))
    (fun h ↦ (h ▸ hpη).antisymm nonneg') h1

/-- If the parameter `p` of the alternative is in the set `s` of the parameters of the null, the
greatest expected logarithm of an e-variable is `0`. For the parameters at most `δ` this is the case
`p ≤ δ`, and for those at least `η` the case `η ≤ p`. -/
theorem isGreatest_erealIntegral_log_bernoulliMeasure_of_mem {s : Set I} (hp : p ∈ s) :
    IsGreatest ((fun X ↦ erealIntegral Ber(true, false, p) fun b ↦ ENNReal.log (X b)) ''
      {X | IsEVar X (bernoulliMeasure true false '' s)}) 0 :=
  isGreatest_erealIntegral_log_of_mem (forall_mem_image.2 fun _ _ ↦ by simp)
    (mem_image_of_mem _ hp)

/-! ### The maximal expected logarithm -/

/-- If the likelihood ratio of the Bernoulli laws of parameters `p` and `q` is an e-variable for a
null `S` which has the law of parameter `q` in its effective null, then the maximal expected
logarithm for `S` is the binary relative entropy `klBin p q`. The hypotheses `h0` and `h1` hold if
`0 < q < 1`. -/
theorem maxEVarUtility_log_bernoulliMeasure_of_isEVar {S : Set (Measure Bool)}
    (hS : IsEVar (bernoulliLikelihoodRatio p q) S) (hq : Ber(true, false, q) ∈ effectiveSet S)
    (h0 : q = 0 → p = 0) (h1 : q = 1 → p = 1) :
    Ber(true, false, p).maxEVarUtility S .log = (klBin p q : ℝ) :=
  (Measure.isLUB_maxEVarUtility_log _ _).unique
    (isGreatest_erealIntegral_log_bernoulliMeasure_of_isEVar hS hq h0 h1).isLUB

/-- The maximal expected logarithm for the null with the single Bernoulli law of parameter `q` is
the binary relative entropy `klBin p q`, if the alternative is absolutely continuous with respect to
this law. The hypotheses hold if `0 < q < 1`. -/
theorem maxEVarUtility_log_bernoulliMeasure (h0 : q = 0 → p = 0) (h1 : q = 1 → p = 1) :
    Ber(true, false, p).maxEVarUtility {Ber(true, false, q)} .log = (klBin p q : ℝ) :=
  (Measure.isLUB_maxEVarUtility_log _ _).unique
    (isGreatest_erealIntegral_log_bernoulliMeasure h0 h1).isLUB

/-- For `δ ≤ p`, the maximal expected logarithm for the null of the Bernoulli laws of parameter at
most `δ` is the binary relative entropy `klBin p δ`. The hypothesis `h0` holds if `0 < δ`. -/
theorem maxEVarUtility_log_bernoulliMeasure_Iic (h0 : δ = 0 → p = 0) (hδp : δ ≤ p) :
    Ber(true, false, p).maxEVarUtility (bernoulliMeasure true false '' Iic δ) .log =
      (klBin p δ : ℝ) :=
  (Measure.isLUB_maxEVarUtility_log _ _).unique
    (isGreatest_erealIntegral_log_bernoulliMeasure_Iic h0 hδp).isLUB

/-- For `p ≤ η`, the maximal expected logarithm for the null of the Bernoulli laws of parameter at
least `η` is the binary relative entropy `klBin p η`. The hypothesis `h1` holds if `η < 1`. -/
theorem maxEVarUtility_log_bernoulliMeasure_Ici (h1 : η = 1 → p = 1) (hpη : p ≤ η) :
    Ber(true, false, p).maxEVarUtility (bernoulliMeasure true false '' Ici η) .log =
      (klBin p η : ℝ) :=
  (Measure.isLUB_maxEVarUtility_log _ _).unique
    (isGreatest_erealIntegral_log_bernoulliMeasure_Ici h1 hpη).isLUB

/-- If the parameter `p` of the alternative is in the set `s` of the parameters of the null, the
maximal expected logarithm is `0`. -/
theorem maxEVarUtility_log_bernoulliMeasure_of_mem {s : Set I} (hp : p ∈ s) :
    Ber(true, false, p).maxEVarUtility (bernoulliMeasure true false '' s) .log = 0 :=
  (Measure.isLUB_maxEVarUtility_log _ _).unique
    (isGreatest_erealIntegral_log_bernoulliMeasure_of_mem hp).isLUB

end TauCeti
