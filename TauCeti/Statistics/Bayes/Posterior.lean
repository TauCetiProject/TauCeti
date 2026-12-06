/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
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
* `TauCeti.isProbabilityMeasure_bayesPosterior_iff`: the posterior is a probability measure
  exactly when the evidence is finite.
* `TauCeti.bayesPosterior_eq_zero`: the junk value `0` of the posterior when `Z(y) = ∞`.
* `TauCeti.bayesPosterior_isProbabilityMeasure`: normalizability under a Gaussian tail of the
  prior and a quadratic lower bound on the potential.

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
theorem likelihood_pos (Φ : X → Y → ℝ) (y : Y) (u : X) : 0 < likelihood Φ y u := by
  rw [likelihood_def]
  exact ENNReal.ofReal_pos.2 (Real.exp_pos _)

/-- The likelihood is finite. -/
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

/-- The evidence is positive for a nonzero prior and a measurable potential `Φ(·; y)`, since the
likelihood is positive everywhere. -/
theorem evidence_pos {μ₀ : Measure X} (hμ₀ : μ₀ ≠ 0) {Φ : X → Y → ℝ} {y : Y}
    (hm : Measurable fun u ↦ Φ u y) : 0 < evidence μ₀ Φ y := by
  rw [evidence_def, lintegral_pos_iff_support (measurable_likelihood hm),
    Function.support_eq_univ fun u ↦ (likelihood_pos Φ y u).ne']
  exact Measure.measure_univ_pos.2 hμ₀

/-- The total mass `Z(y)⁻¹ Z(y)` of the posterior. -/
theorem bayesPosterior_univ (μ₀ : Measure X) (Φ : X → Y → ℝ) (y : Y) :
    bayesPosterior μ₀ Φ y Set.univ = (evidence μ₀ Φ y)⁻¹ * evidence μ₀ Φ y := by
  rw [bayesPosterior_def, smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, evidence_def, smul_eq_mul]

/-- The junk value: if the evidence is infinite, the posterior is the zero measure. -/
theorem bayesPosterior_eq_zero {μ₀ : Measure X} {Φ : X → Y → ℝ} {y : Y}
    (h : evidence μ₀ Φ y = ∞) : bayesPosterior μ₀ Φ y = 0 := by
  rw [bayesPosterior_def, h, ENNReal.inv_top, zero_smul]

/-- For a nonzero prior and a measurable potential `Φ(·; y)`, the posterior is a probability
measure exactly when the evidence is finite. -/
theorem isProbabilityMeasure_bayesPosterior_iff {μ₀ : Measure X} (hμ₀ : μ₀ ≠ 0)
    {Φ : X → Y → ℝ} {y : Y} (hm : Measurable fun u ↦ Φ u y) :
    IsProbabilityMeasure (bayesPosterior μ₀ Φ y) ↔ evidence μ₀ Φ y ≠ ∞ := by
  refine ⟨fun h hZ ↦ ?_, fun hZ ↦ ⟨?_⟩⟩
  · rw [bayesPosterior_eq_zero hZ] at h
    simpa using h.measure_univ
  · rw [bayesPosterior_univ, ENNReal.inv_mul_cancel (evidence_pos hμ₀ hm).ne' hZ]

/-- **The posterior is a probability measure.** If the prior has a Gaussian tail
`∫ exp(α ‖u‖²) dμ₀ < ∞` for some `α > 0`, and `Φ(·; y)` is measurable with
`Φ(u; y) ≥ M(ε) - ε ‖u‖²` for every `ε > 0`, then `0 < Z(y) < ∞` and `μʸ` is a probability
measure. -/
theorem bayesPosterior_isProbabilityMeasure [NormedAddCommGroup X] (μ₀ : Measure X)
    [IsProbabilityMeasure μ₀]
    (hμ₀ : ∃ α > 0, ∫⁻ u, ENNReal.ofReal (Real.exp (α * ‖u‖ ^ 2)) ∂μ₀ ≠ ∞)
    (Φ : X → Y → ℝ) (y : Y) (hm : Measurable fun u ↦ Φ u y)
    (hlow : ∀ ε > 0, ∃ M, ∀ u, M - ε * ‖u‖ ^ 2 ≤ Φ u y) :
    0 < evidence μ₀ Φ y ∧ evidence μ₀ Φ y ≠ ∞ ∧ IsProbabilityMeasure (bayesPosterior μ₀ Φ y) := by
  have hpos := evidence_pos (IsProbabilityMeasure.ne_zero μ₀) hm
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
    (isProbabilityMeasure_bayesPosterior_iff (IsProbabilityMeasure.ne_zero μ₀) hm).2 hfin⟩

end TauCeti
