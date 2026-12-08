/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Probability.Decision.Risk.Defs
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.MeasureTheory.MeasurableSpace.Metric

import TauCeti.MeasureTheory.Integral.Lebesgue.Dist

/-!
# Reduction of estimation to testing

Let `(Y, d)` be a pseudometric space, `θ : ι → Y` a family of parameters with
`2 s ≤ d (θ i) (θ j)` for `i ≠ j`, and `P : ι → Measure X` the corresponding observation laws.
An estimator is a Markov kernel `κ : Kernel X Y`. The open balls of radius `s` around the
parameters are pairwise disjoint, so sending a point of `Y` to the index of the ball containing it
(and to a fixed index `i₀` outside all balls) is a measurable map `ballIndex θ s i₀ : Y → ι`
(`TauCeti.ballIndex`, in `TauCeti.Topology.MetricSpace.SeparatedBalls`, and
`TauCeti.measurable_ballIndex`, in `TauCeti.MeasureTheory.MeasurableSpace.Metric`).
Composing `κ` with it gives a test `ψ : Kernel X ι` whose error under `P i` is at most the
probability that the estimate is at distance at least `s` from `θ i`:
`(ψ ∘ₘ P i) {i}ᶜ ≤ (κ ∘ₘ P i) {y | s ≤ d y (θ i)}`.
Together with Markov's inequality for a monotone loss of the distance
(`TauCeti.mul_measure_le_lintegral_edist`, in `TauCeti.MeasureTheory.Integral.Lebesgue.Dist`),
this turns lower bounds for the error of tests into lower bounds for the risk of estimators. In
particular, if every estimator misses `g θ` by at least `s ≥ 0` with probability at least `b`
under `P θ` for some `θ`, then Mathlib's minimax risk `ProbabilityTheory.minimaxRisk` under the
squared distance loss `ofReal (d y (g θ) ^ 2)` is at least `s² b`.

No finiteness or countability of the index set is needed: a union of open balls is open, so every
preimage under `ballIndex` is the union of an open set and a closed set.

For a finite, nonempty, linearly ordered index set and parameters that need not be separated,
`TauCeti.nearestIndex θ y`, in `TauCeti.Topology.MetricSpace.NearestIndex`, is the least
index of a nearest parameter to `y` (measurable by `TauCeti.measurable_nearestIndex`, in
`TauCeti.MeasureTheory.MeasurableSpace.Metric`), and
`dist (θ (nearestIndex θ y)) (θ j) ≤ 2 * dist y (θ j)` for every `j`.

## Main results

* `TauCeti.comp_map_ballIndex_compl_le`: the error of the test `κ.map (ballIndex θ s i₀)`, for
  parameters whose balls of radius `s` are pairwise disjoint.
* `TauCeti.exists_isMarkovKernel_measure_compl_le_measure_dist_ge`: every estimator is dominated
  by a test.
* `TauCeti.ofReal_sq_mul_le_minimaxRisk`: a lower bound for the probability that the estimate
  misses by at least `s` gives a lower bound for the minimax risk under squared distance loss.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer (2009), (2.5) and (2.8),
  pp. 79–80.
* M. J. Wainwright, *High-Dimensional Statistics*, Cambridge University Press (2019),
  Proposition 15.1, pp. 487–488.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set

open scoped ENNReal

namespace TauCeti

variable {ι X Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] [MeasurableSpace ι] [MeasurableSingletonClass ι]

open Function in
/-- If the balls of radius `s` around the parameters are pairwise disjoint, the error of the test
`κ.map (ballIndex θ s i₀)` at `i` is at most the probability that the estimate `κ` is at distance
at least `s` from `θ i`. -/
theorem comp_map_ballIndex_compl_le {θ : ι → Y} {s : ℝ}
    (hθ : Pairwise (Disjoint on fun i ↦ ball (θ i) s)) (i₀ : ι) (κ : Kernel X Y) (μ : Measure X)
    (i : ι) : (κ.map (ballIndex θ s i₀) ∘ₘ μ) {i}ᶜ ≤ (κ ∘ₘ μ) {y | s ≤ dist y (θ i)} := by
  rw [← Measure.map_comp _ _ (measurable_ballIndex hθ i₀),
    Measure.map_apply (measurable_ballIndex hθ i₀) (measurableSet_singleton i).compl]
  exact measure_mono fun y hy ↦ le_dist_of_ballIndex_ne hθ hy

/-- **Reduction of estimation to testing.** For `2 s`-separated parameters `θ i`, every
estimator `κ` is dominated by a test `ψ`: the error of `ψ` under `P i` is at most the probability
under `P i` that the estimate is at distance at least `s` from `θ i`. -/
theorem exists_isMarkovKernel_measure_compl_le_measure_dist_ge [Nonempty ι] (P : ι → Measure X)
    (θ : ι → Y) {s : ℝ} (hs : ∀ i j, i ≠ j → 2 * s ≤ dist (θ i) (θ j)) (κ : Kernel X Y)
    [IsMarkovKernel κ] :
    ∃ ψ : Kernel X ι, IsMarkovKernel ψ ∧
      ∀ i, (ψ ∘ₘ P i) {i}ᶜ ≤ (κ ∘ₘ P i) {y | s ≤ dist y (θ i)} :=
  have hd := pairwise_disjoint_ball_of_two_mul_le_dist hs
  ⟨κ.map (ballIndex θ s (Classical.arbitrary ι)), Kernel.IsMarkovKernel.map κ
    (measurable_ballIndex hd _), fun i ↦ comp_map_ballIndex_compl_le hd _ κ (P i) i⟩

/-- **From the probability of missing to the minimax risk.** For a data generating kernel
`P : Kernel Θ X`, a map `g : Θ → Y` and `0 ≤ s`, if every estimator `κ` misses `g θ` by at least
`s` with probability at least `b` under `P θ` for some `θ`, then Mathlib's minimax risk under the
squared distance loss is at least `s² b`. -/
theorem ofReal_sq_mul_le_minimaxRisk {Θ : Type*} [MeasurableSpace Θ] (P : Kernel Θ X)
    (g : Θ → Y) {s b : ℝ} (hs0 : 0 ≤ s)
    (h : ∀ κ : Kernel X Y, IsMarkovKernel κ → ∃ θ, b ≤ (κ ∘ₘ P θ).real {y | s ≤ dist y (g θ)}) :
    ENNReal.ofReal (s ^ 2 * b) ≤ minimaxRisk (fun θ y ↦ ENNReal.ofReal (dist y (g θ) ^ 2)) P := by
  rw [minimaxRisk]
  refine le_iInf₂ fun κ hκ ↦ ?_
  obtain ⟨θ, hθ⟩ := h κ hκ
  refine le_trans ?_ (le_iSup (fun θ ↦ ∫⁻ y, ENNReal.ofReal (dist y (g θ) ^ 2) ∂((κ ∘ₖ P) θ)) θ)
  -- Markov's inequality for the squared distance
  have hM := mul_measure_le_lintegral_edist (μ := κ ∘ₘ P θ) (g θ) s
    (ℓ := fun e ↦ e ^ 2) fun _ _ h ↦ pow_le_pow_left₀ zero_le h 2
  simp only [edist_dist, ← ENNReal.ofReal_pow dist_nonneg, ← ENNReal.ofReal_pow hs0] at hM
  rw [Kernel.comp_apply]
  refine le_trans ?_ hM
  rw [ENNReal.ofReal_mul (sq_nonneg s)]
  gcongr
  rw [measureReal_def] at hθ
  exact (ENNReal.ofReal_le_ofReal hθ).trans ENNReal.ofReal_toReal_le

end TauCeti
