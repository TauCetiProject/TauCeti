/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Decision.Risk.Defs
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import TauCeti.InformationTheory.KullbackLeibler.BretagnolleHuber
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.Composition.TotalVariation
import TauCeti.Probability.Kernel.OfFunOfCountable
import TauCeti.Statistics.Minimax.ReductionToTesting
import TauCeti.Statistics.Minimax.Risk

/-!
# Le Cam's two-point method

Let `(Y, d)` be a pseudometric space, `θ₀ θ₁ : Y` two parameters with `2 s ≤ d θ₀ θ₁`, and
`P 0`, `P 1` the corresponding observation laws on `X`. An estimator is a Markov kernel
`κ : Kernel X Y`. Writing `e j = (κ ∘ₘ P j).real {y | s ≤ d y (θ j)}` for the probability that
the estimate misses `θ j` by at least `s`, Le Cam's two-point method bounds the larger of the two
errors from below by the overlap of the two laws:
```text
max (e 0) (e 1) ≥ (1 - tvDist (P 0) (P 1) / 2) / 2.
```
The open ball of radius `s` around `θ₀` lies in the event `{y | s ≤ d y θ₁}`, so `e 0 + e 1` is at
least one minus the difference of the masses of a single event under `κ ∘ₘ P 0` and
`κ ∘ₘ P 1`; that difference is at most half their total variation, and the kernel does not increase
total variation. The events need not be measurable: their measurable hulls take their place.

## Main results

* `TauCeti.one_sub_tvDist_div_two_le_measureReal_add_measureReal`: `e 0 + e 1` is at least
  `1 - tvDist (P 0) (P 1) / 2`.
* `TauCeti.max_measure_ge_of_tvDist`: Le Cam's two-point bound in total variation.
* `TauCeti.max_measure_ge_of_klDiv`: its Kullback–Leibler form, through the Bretagnolle–Huber and
  Pinsker inequalities: if `klDiv (P 0) (P 1) ≤ α` with `0 ≤ α`, then
  `max (e 0) (e 1) ≥ max (exp (-α) / 4) ((1 - √(α / 2)) / 2)`.
* `TauCeti.minimaxRisk_ge_of_tvDist`: for a data generating kernel `P : Kernel Θ X`, a map
  `g : Θ → Y` with `2 s ≤ d (g θ₀) (g θ₁)` and `0 ≤ s`, Mathlib's `minimaxRisk` under the squared
  distance loss is at least `s² (1 - tvDist (P θ₀) (P θ₁) / 2) / 2`.
* `TauCeti.minimaxRisk_ge_of_klDiv`: its Kullback–Leibler form: if `klDiv (P θ₀) (P θ₁) ≤ α`
  with `0 ≤ α`, then `minimaxRisk` is at least `s² max (exp (-α) / 4) ((1 - √(α / 2)) / 2)`.
* `TauCeti.max_lintegral_dist_sq_ge_of_tvDist`: the two-law squared error bound in total variation.
* `TauCeti.max_lintegral_dist_sq_ge_of_klDiv`: the corresponding Kullback–Leibler bound.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer (2009), Theorem 2.2,
  p. 90.
* M. J. Wainwright, *High-Dimensional Statistics*, Cambridge University Press (2019), (15.13),
  p. 491.
* R. J. Samworth and R. D. Shah, *Modern Statistical Methods*, Lemma 8.4, p. 225.

The total variation form is adapted from B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), `CKSD/Nonparametric/LowerBounds/Testing.lean`
(`one_sub_totalVariationDistance_div_two_le_max_measureReal`, for a measurable deterministic
estimator into a Borel metric space), here for Markov kernels and without measurability of the
events.
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Set

open scoped ENNReal

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]

/-- **Le Cam's two-point inequality for the sum of the errors.** If `2 s ≤ dist θ₀ θ₁`, then for
probability measures `μ`, `ν` and every estimator `κ`, the probabilities that the estimate misses
`θ₀` under `μ` and `θ₁` under `ν` by at least `s` sum to at least `1 - tvDist μ ν / 2`. -/
theorem one_sub_tvDist_div_two_le_measureReal_add_measureReal (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (θ₀ θ₁ : Y) {s : ℝ}
    (hs : 2 * s ≤ dist θ₀ θ₁) (κ : Kernel X Y) [IsMarkovKernel κ] :
    1 - tvDist μ ν / 2 ≤
      (κ ∘ₘ μ).real {y | s ≤ dist y θ₀} + (κ ∘ₘ ν).real {y | s ≤ dist y θ₁} := by
  set T := toMeasurable (κ ∘ₘ μ) {y | s ≤ dist y θ₀}
  -- outside the measurable hull `T` of the first event, the estimate is within `s` of `θ₀`,
  -- hence at distance at least `s` from `θ₁`
  have hsub : Tᶜ ⊆ {y | s ≤ dist y θ₁} := fun y hy ↦ by
    have hy₀ : dist y θ₀ < s := by
      by_contra h
      exact hy (subset_toMeasurable _ _ (not_lt.1 h))
    have := dist_triangle_left θ₀ θ₁ y
    simp only [mem_ofPred_eq]
    linarith
  have hT : (κ ∘ₘ μ).real {y | s ≤ dist y θ₀} = 1 - (κ ∘ₘ μ).real Tᶜ := by
    rw [probReal_compl_eq_one_sub (measurableSet_toMeasurable _ _), sub_sub_cancel,
      measureReal_def, measureReal_def, measure_toMeasurable]
  have htv := abs_measureReal_sub_le_tvDist_div_two (μ := κ ∘ₘ μ) (ν := κ ∘ₘ ν) (by simp) Tᶜ
  linarith [Measure.tvDist_comp_le κ μ ν, measureReal_mono (μ := κ ∘ₘ ν) hsub,
    le_abs_self ((κ ∘ₘ μ).real Tᶜ - (κ ∘ₘ ν).real Tᶜ)]

/-- **Le Cam's two-point bound in total variation.** If `2 s ≤ dist (θ 0) (θ 1)`, every
estimator `κ` misses one of the two parameters by at least `s` with probability at least
`(1 - tvDist (P 0) (P 1) / 2) / 2` under the corresponding law. -/
theorem max_measure_ge_of_tvDist (P : Fin 2 → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    (θ : Fin 2 → Y) {s : ℝ} (hs : 2 * s ≤ dist (θ 0) (θ 1)) (κ : Kernel X Y)
    [IsMarkovKernel κ] :
    (1 - tvDist (P 0) (P 1) / 2) / 2 ≤
      max ((κ ∘ₘ P 0).real {y | s ≤ dist y (θ 0)}) ((κ ∘ₘ P 1).real {y | s ≤ dist y (θ 1)}) := by
  have := one_sub_tvDist_div_two_le_measureReal_add_measureReal (P 0) (P 1) (θ 0) (θ 1) hs κ
  linarith [le_max_left ((κ ∘ₘ P 0).real {y | s ≤ dist y (θ 0)})
    ((κ ∘ₘ P 1).real {y | s ≤ dist y (θ 1)}), le_max_right ((κ ∘ₘ P 0).real
    {y | s ≤ dist y (θ 0)}) ((κ ∘ₘ P 1).real {y | s ≤ dist y (θ 1)})]

private theorem leCam_half_bound {α b : ℝ} (h : max (Real.exp (-α) / 2) (1 - √(α / 2)) ≤ b) :
    max (Real.exp (-α) / 4) ((1 - √(α / 2)) / 2) ≤ b / 2 := by
  rw [max_le_iff] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **Le Cam's two-point bound in Kullback–Leibler form.** If `2 s ≤ dist (θ 0) (θ 1)` and
`klDiv (P 0) (P 1) ≤ α` with `0 ≤ α`, every estimator `κ` misses one of the two parameters by at
least `s` with probability at least `max (exp (-α) / 4) ((1 - √(α / 2)) / 2)`. -/
theorem max_measure_ge_of_klDiv (P : Fin 2 → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    (θ : Fin 2 → Y) {s α : ℝ} (hs : 2 * s ≤ dist (θ 0) (θ 1)) (hα0 : 0 ≤ α)
    (hα : klDiv (P 0) (P 1) ≤ ENNReal.ofReal α) (κ : Kernel X Y) [IsMarkovKernel κ] :
    max (Real.exp (-α) / 4) ((1 - √(α / 2)) / 2) ≤
      max ((κ ∘ₘ P 0).real {y | s ≤ dist y (θ 0)}) ((κ ∘ₘ P 1).real {y | s ≤ dist y (θ 1)}) := by
  refine le_trans ?_ (max_measure_ge_of_tvDist P θ hs κ)
  exact leCam_half_bound (max_exp_neg_div_two_one_sub_sqrt_le_one_sub_tvDist_div_two hα0 hα)

/-- **Le Cam's bound for the minimax risk.** For a data generating kernel `P : Kernel Θ X` and a
map `g : Θ → Y` with `2 s ≤ dist (g θ₀) (g θ₁)` and `0 ≤ s`, Mathlib's minimax risk under the
squared distance loss is at least `s² (1 - tvDist (P θ₀) (P θ₁) / 2) / 2`. -/
theorem minimaxRisk_ge_of_tvDist [OpensMeasurableSpace Y] {Θ : Type*} [MeasurableSpace Θ]
    (P : Kernel Θ X) [IsMarkovKernel P] (g : Θ → Y) (θ₀ θ₁ : Θ) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : 2 * s ≤ dist (g θ₀) (g θ₁)) :
    ENNReal.ofReal (s ^ 2 * (1 - tvDist (P θ₀) (P θ₁) / 2) / 2) ≤
      minimaxRisk (fun θ y ↦ ENNReal.ofReal (dist y (g θ) ^ 2)) P := by
  rw [mul_div_assoc]
  refine ofReal_sq_mul_le_minimaxRisk P g hs0 fun κ _ ↦ ?_
  have h := one_sub_tvDist_div_two_le_measureReal_add_measureReal (P θ₀) (P θ₁) (g θ₀) (g θ₁) hs κ
  -- one of the two errors is at least half their sum
  rcases le_total ((κ ∘ₘ P θ₁).real {y | s ≤ dist y (g θ₁)})
    ((κ ∘ₘ P θ₀).real {y | s ≤ dist y (g θ₀)}) with hle | hle
  · exact ⟨θ₀, by linarith⟩
  · exact ⟨θ₁, by linarith⟩

/-- **Le Cam's bound for the minimax risk in Kullback–Leibler form.** For a data generating kernel
`P : Kernel Θ X` and a map `g : Θ → Y` with `2 s ≤ dist (g θ₀) (g θ₁)` and `0 ≤ s`, if
`klDiv (P θ₀) (P θ₁) ≤ α` with `0 ≤ α`, then Mathlib's minimax risk under the squared distance
loss is at least `s² max (exp (-α) / 4) ((1 - √(α / 2)) / 2)`. -/
theorem minimaxRisk_ge_of_klDiv [OpensMeasurableSpace Y] {Θ : Type*} [MeasurableSpace Θ]
    (P : Kernel Θ X) [IsMarkovKernel P] (g : Θ → Y) (θ₀ θ₁ : Θ) {s α : ℝ} (hs0 : 0 ≤ s)
    (hs : 2 * s ≤ dist (g θ₀) (g θ₁)) (hα0 : 0 ≤ α)
    (hα : klDiv (P θ₀) (P θ₁) ≤ ENNReal.ofReal α) :
    ENNReal.ofReal (s ^ 2 * max (Real.exp (-α) / 4) ((1 - √(α / 2)) / 2)) ≤
      minimaxRisk (fun θ y ↦ ENNReal.ofReal (dist y (g θ) ^ 2)) P := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (minimaxRisk_ge_of_tvDist P g θ₀ θ₁ hs0 hs)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (leCam_half_bound
    (max_exp_neg_div_two_one_sub_sqrt_le_one_sub_tvDist_div_two hα0 hα)) (sq_nonneg _)

/-- **Le Cam's bound for two laws in total variation.** For parameters at distance at least
`2 s`, one of the two mean squared errors is at least `s² (1 - tvDist μ ν / 2) / 2`. -/
theorem max_lintegral_dist_sq_ge_of_tvDist [OpensMeasurableSpace Y] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {est : X → Y} (hest : Measurable est)
    {θ₀ θ₁ : Y} {s : ℝ} (hs0 : 0 ≤ s) (hs : 2 * s ≤ dist θ₀ θ₁) :
    ENNReal.ofReal (s ^ 2 * (1 - tvDist μ ν / 2) / 2) ≤
      max (∫⁻ x, ENNReal.ofReal (dist (est x) θ₀ ^ 2) ∂μ)
        (∫⁻ x, ENNReal.ofReal (dist (est x) θ₁ ^ 2) ∂ν) := by
  -- the two laws as a data generating kernel on the parameter space `Bool`
  let K : Kernel Bool X := Kernel.ofFunOfCountable fun b ↦ if b then μ else ν
  have : IsMarkovKernel K := Kernel.isMarkovKernel_ofFunOfCountable fun b ↦ by
    cases b <;> simpa
  refine le_trans ?_ ((minimaxRisk_ge_of_tvDist K (fun b ↦ if b then θ₀ else θ₁) true false hs0
    (by simpa using hs)).trans
      ((minimaxRisk_le_iSup_lintegral _ K hest).trans (iSup_le fun b ↦ ?_)))
  · simp [K]
  cases b <;> simp [K]

/-- **Le Cam's bound for two laws and a measurable estimator.** Let `μ`, `ν` be probability
measures with `klDiv μ ν ≤ α`, where `0 ≤ α`, and let `2 s ≤ dist θ₀ θ₁` with `0 ≤ s`. For a
measurable `est : X → Y`, the mean squared distance from `est` to `θ₀` under `μ` or that to `θ₁`
under `ν` is at least `s² max (exp (-α) / 4) ((1 - √(α / 2)) / 2)`. -/
theorem max_lintegral_dist_sq_ge_of_klDiv [OpensMeasurableSpace Y] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {est : X → Y} (hest : Measurable est)
    {θ₀ θ₁ : Y} {s α : ℝ} (hs0 : 0 ≤ s) (hs : 2 * s ≤ dist θ₀ θ₁) (hα0 : 0 ≤ α)
    (hα : klDiv μ ν ≤ ENNReal.ofReal α) :
    ENNReal.ofReal (s ^ 2 * max (Real.exp (-α) / 4) ((1 - √(α / 2)) / 2)) ≤
      max (∫⁻ x, ENNReal.ofReal (dist (est x) θ₀ ^ 2) ∂μ)
        (∫⁻ x, ENNReal.ofReal (dist (est x) θ₁ ^ 2) ∂ν) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (max_lintegral_dist_sq_ge_of_tvDist μ ν hest hs0 hs)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (leCam_half_bound
    (max_exp_neg_div_two_one_sub_sqrt_le_one_sub_tvDist_div_two hα0 hα)) (sq_nonneg _)

end TauCeti
