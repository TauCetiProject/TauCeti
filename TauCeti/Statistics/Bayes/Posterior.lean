/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Likelihood, evidence and posterior of a Bayesian inverse problem

For a prior `μ₀` on a space `X` of unknowns and a potential `Φ : X → Y → ℝ` (the negative
log-likelihood of the data `y`), the *likelihood* is `exp(-Φ(u; y))`, the *evidence* is
`Z(y) = ∫ exp(-Φ(u; y)) dμ₀(u)` and the *posterior* is `μʸ = Z(y)⁻¹ exp(-Φ(·; y)) μ₀`, all with
values in `ℝ≥0∞`. The likelihood is positive and finite everywhere, so the evidence is positive
whenever `μ₀ ≠ 0` and `Φ(·; y)` is measurable, and the posterior then has mass `1` exactly when the
evidence is finite. When `Z(y) = ∞` the posterior is the zero measure, since `∞⁻¹ = 0`.

The evidence is finite, and the posterior is a probability measure, when the prior has a Gaussian
tail `∫ exp(α ‖u‖²) dμ₀ < ∞` for some `α > 0` and `Φ(·; y)` is bounded below by `M - ε ‖u‖²` for
every `ε > 0`: with `ε = α`, `Z(y) ≤ e^{-M} ∫ exp(α ‖u‖²) dμ₀`.

## Main definitions

* `TauCeti.likelihood Φ y u`: the likelihood `exp(-Φ(u; y))`.
* `TauCeti.evidence μ₀ Φ y`: the evidence `Z(y)`.
* `TauCeti.bayesPosterior μ₀ Φ y`: the posterior `μʸ`.

## Main results

* `TauCeti.evidence_pos`: the evidence is positive.
* `TauCeti.bayesPosterior_apply`: the posterior mass of a measurable set.
* `TauCeti.bayesPosterior_eq_tilted`: for a measurable potential, the posterior is Mathlib's
  tilted measure `μ₀.tilted (-Φ(·; y))`, so the `Measure.tilted` API applies to it.
* `TauCeti.isProbabilityMeasure_bayesPosterior_iff`: the posterior is a probability measure
  exactly when the evidence is finite.
* `TauCeti.bayesPosterior_eq_zero`: the junk value `0` of the posterior when `Z(y) = ∞`.
* `TauCeti.bayesPosterior_isProbabilityMeasure`: normalizability under a Gaussian tail of the
  prior and a quadratic lower bound on the potential.
* `TauCeti.evidence_le_measure_univ`: a nonnegative potential has evidence at most the mass of
  the prior.

## References

* A. M. Stuart, *Inverse problems: a Bayesian perspective*, Acta Numerica 19 (2010), 451–559,
  (2.24)–(2.25), p. 470, and Theorem 4.1, p. 501.
* T. J. Sullivan, *Introduction to Uncertainty Quantification*, Springer, 2015, Theorem 6.6,
  p. 100, and Theorem 6.8, p. 102.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {X Y : Type*}

/-- **The likelihood** `exp(-Φ(u; y))`, in `ℝ≥0∞`. -/
def likelihood (Φ : X → Y → ℝ) (y : Y) (u : X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-Φ u y))

/-- The defining formula of `TauCeti.likelihood`. -/
theorem likelihood_def (Φ : X → Y → ℝ) (y : Y) (u : X) :
    likelihood Φ y u = ENNReal.ofReal (Real.exp (-Φ u y)) :=
  (rfl)

/-- The likelihood is positive. -/
@[simp]
theorem likelihood_pos (Φ : X → Y → ℝ) (y : Y) (u : X) : 0 < likelihood Φ y u := by
  rw [likelihood_def]
  exact ENNReal.ofReal_pos.2 (Real.exp_pos _)

/-- The likelihood is finite. -/
@[simp]
theorem likelihood_ne_top (Φ : X → Y → ℝ) (y : Y) (u : X) : likelihood Φ y u ≠ ∞ := by
  rw [likelihood_def]
  exact ENNReal.ofReal_ne_top

variable [MeasurableSpace X]

/-- The likelihood `exp(-Φ(·; y))` is measurable when `Φ(·; y)` is. -/
theorem measurable_likelihood {Φ : X → Y → ℝ} {y : Y} (hm : Measurable fun u ↦ Φ u y) :
    Measurable (likelihood Φ y) := by
  simp only [funext (likelihood_def Φ y)]
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hm.neg)

/-- **The evidence** `Z(y) = ∫ exp(-Φ(u; y)) dμ₀(u)`, in `ℝ≥0∞`. -/
def evidence (μ₀ : Measure X) (Φ : X → Y → ℝ) (y : Y) : ℝ≥0∞ :=
  ∫⁻ u, likelihood Φ y u ∂μ₀

/-- The defining formula of `TauCeti.evidence`. -/
theorem evidence_def (μ₀ : Measure X) (Φ : X → Y → ℝ) (y : Y) :
    evidence μ₀ Φ y = ∫⁻ u, likelihood Φ y u ∂μ₀ :=
  (rfl)

/-- **The posterior** `μʸ = Z(y)⁻¹ exp(-Φ(·; y)) μ₀`. It is the zero measure when `Z(y) = ∞`,
since `(∞ : ℝ≥0∞)⁻¹ = 0`. -/
def bayesPosterior (μ₀ : Measure X) (Φ : X → Y → ℝ) (y : Y) : Measure X :=
  (evidence μ₀ Φ y)⁻¹ • μ₀.withDensity (likelihood Φ y)

/-- The defining formula of `TauCeti.bayesPosterior`. -/
theorem bayesPosterior_def (μ₀ : Measure X) (Φ : X → Y → ℝ) (y : Y) :
    bayesPosterior μ₀ Φ y = (evidence μ₀ Φ y)⁻¹ • μ₀.withDensity (likelihood Φ y) :=
  (rfl)

/-- The evidence is positive for a nonzero prior and an almost everywhere measurable
likelihood, since the likelihood is positive everywhere. -/
theorem evidence_pos {μ₀ : Measure X} (hμ₀ : μ₀ ≠ 0) {Φ : X → Y → ℝ} {y : Y}
    (hm : AEMeasurable (likelihood Φ y) μ₀) : 0 < evidence μ₀ Φ y := by
  have : NeZero μ₀ := ⟨hμ₀⟩
  rw [pos_iff_ne_zero, evidence_def, Ne, lintegral_eq_zero_iff' hm]
  intro h
  obtain ⟨u, hu⟩ := h.exists
  exact (likelihood_pos Φ y u).ne' hu

/-- The posterior mass `Z(y)⁻¹ ∫_s exp(-Φ(u; y)) dμ₀(u)` of a measurable set `s`. -/
theorem bayesPosterior_apply (μ₀ : Measure X) (Φ : X → Y → ℝ) (y : Y) {s : Set X}
    (hs : MeasurableSet s) :
    bayesPosterior μ₀ Φ y s = (evidence μ₀ Φ y)⁻¹ * ∫⁻ u in s, likelihood Φ y u ∂μ₀ := by
  rw [bayesPosterior_def, smul_apply, withDensity_apply _ hs, smul_eq_mul]

/-- The total mass `Z(y)⁻¹ Z(y)` of the posterior. -/
theorem bayesPosterior_univ (μ₀ : Measure X) (Φ : X → Y → ℝ) (y : Y) :
    bayesPosterior μ₀ Φ y Set.univ = (evidence μ₀ Φ y)⁻¹ * evidence μ₀ Φ y := by
  rw [bayesPosterior_apply _ _ _ MeasurableSet.univ, Measure.restrict_univ, evidence_def]

/-- The junk value: if the evidence is infinite, the posterior is the zero measure. -/
theorem bayesPosterior_eq_zero {μ₀ : Measure X} {Φ : X → Y → ℝ} {y : Y}
    (h : evidence μ₀ Φ y = ∞) : bayesPosterior μ₀ Φ y = 0 := by
  rw [bayesPosterior_def, h, ENNReal.inv_top, zero_smul]

/-- For a measurable `Φ(·; y)`, the likelihood `exp(-Φ(·; y))` is integrable exactly when the
evidence is finite. -/
theorem integrable_exp_neg_iff_evidence_ne_top {μ₀ : Measure X} {Φ : X → Y → ℝ} {y : Y}
    (hm : Measurable fun u ↦ Φ u y) :
    Integrable (fun u ↦ Real.exp (-Φ u y)) μ₀ ↔ evidence μ₀ Φ y ≠ ∞ := by
  rw [evidence_def, ← lt_top_iff_ne_top]
  simp only [likelihood_def]
  rw [← hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u ↦ (Real.exp_pos _).le)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Real.measurable_exp.comp hm.neg).aestronglyMeasurable, h⟩⟩

/-- If `Φ(·; y)` is measurable and the evidence is finite, the evidence is the Bochner integral
`∫ exp(-Φ(u; y)) dμ₀(u)`. -/
theorem evidence_eq_ofReal_integral {μ₀ : Measure X} {Φ : X → Y → ℝ} {y : Y}
    (hm : Measurable fun u ↦ Φ u y) (hZ : evidence μ₀ Φ y ≠ ∞) :
    evidence μ₀ Φ y = ENNReal.ofReal (∫ u, Real.exp (-Φ u y) ∂μ₀) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_iff_evidence_ne_top hm).2 hZ)
    (ae_of_all _ fun u ↦ (Real.exp_pos _).le), evidence_def]
  simp only [likelihood_def]

/-- **The posterior is a tilted prior.** If `Φ(·; y)` is measurable, the posterior is Mathlib's
exponentially tilted measure `μ₀.tilted (-Φ(·; y))`; when the evidence is infinite, both are the
zero measure. -/
theorem bayesPosterior_eq_tilted {μ₀ : Measure X} {Φ : X → Y → ℝ} {y : Y}
    (hm : Measurable fun u ↦ Φ u y) :
    bayesPosterior μ₀ Φ y = μ₀.tilted (fun u ↦ -Φ u y) := by
  by_cases hZ : evidence μ₀ Φ y = ∞
  · rw [bayesPosterior_eq_zero hZ, tilted_of_not_integrable
      fun h ↦ (integrable_exp_neg_iff_evidence_ne_top hm).1 h hZ]
  rcases eq_or_ne μ₀ 0 with rfl | hμ₀
  · simp [bayesPosterior_def]
  have hZr := evidence_eq_ofReal_integral hm hZ
  have hpos : 0 < ∫ u, Real.exp (-Φ u y) ∂μ₀ :=
    ENNReal.ofReal_pos.1 (hZr ▸ evidence_pos hμ₀ (measurable_likelihood hm).aemeasurable)
  ext s hs
  rw [bayesPosterior_apply _ _ _ hs, tilted_apply' _ _ hs, hZr,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hpos).ne')]
  refine setLIntegral_congr_fun hs fun u _ ↦ ?_
  rw [likelihood_def, ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv, mul_comm]

/-- For a nonzero prior and a measurable potential `Φ(·; y)`, the posterior is a probability
measure exactly when the evidence is finite. -/
theorem isProbabilityMeasure_bayesPosterior_iff {μ₀ : Measure X} (hμ₀ : μ₀ ≠ 0)
    {Φ : X → Y → ℝ} {y : Y} (hm : Measurable fun u ↦ Φ u y) :
    IsProbabilityMeasure (bayesPosterior μ₀ Φ y) ↔ evidence μ₀ Φ y ≠ ∞ := by
  refine ⟨fun h hZ ↦ ?_, fun hZ ↦ ?_⟩
  · rw [bayesPosterior_eq_zero hZ] at h
    simpa using h.measure_univ
  · have : NeZero μ₀ := ⟨hμ₀⟩
    rw [bayesPosterior_eq_tilted hm]
    exact isProbabilityMeasure_tilted ((integrable_exp_neg_iff_evidence_ne_top hm).2 hZ)

/-- **The posterior is a probability measure.** If the prior is nonzero and has a Gaussian
tail `∫ exp(α ‖u‖²) dμ₀ < ∞` for some `α > 0`, and `Φ(·; y)` is measurable with
`Φ(u; y) ≥ M(ε) - ε ‖u‖²` for every `ε > 0`, then `0 < Z(y) < ∞` and `μʸ` is a probability
measure. -/
theorem bayesPosterior_isProbabilityMeasure [NormedAddCommGroup X] (μ₀ : Measure X)
    [NeZero μ₀]
    (hμ₀ : ∃ α > 0, ∫⁻ u, ENNReal.ofReal (Real.exp (α * ‖u‖ ^ 2)) ∂μ₀ ≠ ∞)
    (Φ : X → Y → ℝ) (y : Y) (hm : Measurable fun u ↦ Φ u y)
    (hlow : ∀ ε > 0, ∃ M, ∀ u, M - ε * ‖u‖ ^ 2 ≤ Φ u y) :
    0 < evidence μ₀ Φ y ∧ evidence μ₀ Φ y ≠ ∞ ∧ IsProbabilityMeasure (bayesPosterior μ₀ Φ y) := by
  have hpos := evidence_pos (NeZero.ne μ₀) (measurable_likelihood hm).aemeasurable
  obtain ⟨α, hα, hint⟩ := hμ₀
  obtain ⟨M, hM⟩ := hlow α hα
  -- `Z(y) ≤ e^{-M} ∫ exp(α ‖u‖²) dμ₀`
  have hle : evidence μ₀ Φ y ≤
      ENNReal.ofReal (Real.exp (-M)) * ∫⁻ u, ENNReal.ofReal (Real.exp (α * ‖u‖ ^ 2)) ∂μ₀ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, evidence_def]
    refine lintegral_mono fun u ↦ ?_
    rw [likelihood_def, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [hM u]))
  have hfin : evidence μ₀ Φ y ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hint) hle
  exact ⟨hpos, hfin,
    (isProbabilityMeasure_bayesPosterior_iff (NeZero.ne μ₀) hm).2 hfin⟩

/-- A nonnegative potential `Φ(·; y)` has evidence at most the mass of the prior, since the
likelihood is then at most `1`. -/
theorem evidence_le_measure_univ {μ₀ : Measure X} {Φ : X → Y → ℝ} {y : Y}
    (hΦ : ∀ u, 0 ≤ Φ u y) : evidence μ₀ Φ y ≤ μ₀ Set.univ := by
  rw [evidence_def, ← lintegral_one]
  refine lintegral_mono fun u ↦ ?_
  rw [likelihood_def, ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_nonpos]
  exact hΦ u

end TauCeti
