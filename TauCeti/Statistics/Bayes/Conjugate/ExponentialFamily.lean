/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Statistics.ExponentialFamily.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Conjugate priors for natural exponential families

Let `ν` be a measure on `E = EuclideanSpace ℝ ι`, the reference measure of the natural exponential
family with the identity statistic, with natural parameter space `Θ` and log partition function
`M`. For hyperparameters `n₀ : ℝ` and `x₀ : E`, the **conjugate measure** `conjugatePriorMeasure ν
n₀ x₀` is Lebesgue measure with the density

`f_{n₀, x₀}(θ) = exp (n₀ ⟪x₀, θ⟫ - n₀ M(θ))`

on `Θ` and `0` off `Θ`. When its total mass is positive and finite, the normalized measure is the
conjugate prior of Diaconis and Ylvisaker. If `Θ = E` and `E` has positive dimension, a finite
conjugate measure has `n₀ > 0`: for `n₀ ≤ 0` the exponent is a convex function on `E`, so
`f(θ) + f(-θ) ≥ f(0)`, and the reflection invariance of Lebesgue measure makes the mass infinite.

## Main definitions

* `TauCeti.conjugatePriorMeasure ν n₀ x₀`: the unnormalized conjugate prior.

## Main results

* `TauCeti.lintegral_exp_eq_top_of_convexOn`: for a convex function `g` on a finite-dimensional
  real space of positive dimension, `∫⁻ exp (g θ) dθ = ∞` under any additive Haar measure.
* `TauCeti.pos_of_conjugatePriorMeasure_lt_top`: if `Θ = E` and `ι` is nonempty, a finite
  conjugate measure has `n₀ > 0`.

## References

* P. Diaconis and D. Ylvisaker, *Conjugate priors for exponential families*, Ann. Statist. **7**
  (1979), 269–281, equation (2.3) and Theorem 1, pp. 271–272.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

/-- For a convex function `g` on a finite-dimensional real space of positive dimension, the
exponential `exp ∘ g` has infinite Lebesgue integral under every additive Haar measure: since
`max (g θ) (g (-θ)) ≥ g 0`, the function `exp (g θ) + exp (g (-θ))` is bounded below by the
positive constant `exp (g 0)`, and the reflection `θ ↦ -θ` preserves the measure. -/
theorem lintegral_exp_eq_top_of_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {g : E → ℝ} (hg : ConvexOn ℝ univ g) :
    ∫⁻ θ, ENNReal.ofReal (exp (g θ)) ∂μ = ∞ := by
  have hm : Measurable fun θ ↦ ENNReal.ofReal (exp (g θ)) :=
    ENNReal.measurable_ofReal.comp (measurable_exp.comp
      (continuousOn_univ.1 (hg.continuousOn isOpen_univ)).measurable)
  -- `g 0 ≤ (g θ + g (-θ)) / 2`, so `exp (g 0) ≤ exp (g θ) + exp (g (-θ))`.
  have hle (θ : E) : ENNReal.ofReal (exp (g 0)) ≤
      ENNReal.ofReal (exp (g θ)) + ENNReal.ofReal (exp (g (-θ))) := by
    have hmid := hg.2 (mem_univ θ) (mem_univ (-θ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [smul_neg, add_neg_cancel, smul_eq_mul, smul_eq_mul] at hmid
    rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total (g (-θ)) (g θ) with h | h
    · nlinarith [exp_le_exp.2 (show g 0 ≤ g θ by linarith), exp_pos (g (-θ))]
    · nlinarith [exp_le_exp.2 (show g 0 ≤ g (-θ) by linarith), exp_pos (g θ)]
  have htop : ∫⁻ _θ, ENNReal.ofReal (exp (g 0)) ∂μ = ∞ := by
    rw [lintegral_const, measure_univ_of_isAddLeftInvariant, ENNReal.mul_top]
    exact (ENNReal.ofReal_pos.2 (exp_pos _)).ne'
  have h2 : ∫⁻ _θ, ENNReal.ofReal (exp (g 0)) ∂μ ≤
      2 * ∫⁻ θ, ENNReal.ofReal (exp (g θ)) ∂μ := by
    calc ∫⁻ _θ, ENNReal.ofReal (exp (g 0)) ∂μ
        ≤ ∫⁻ θ, (ENNReal.ofReal (exp (g θ)) + ENNReal.ofReal (exp (g (-θ)))) ∂μ :=
          lintegral_mono hle
      _ = ∫⁻ θ, ENNReal.ofReal (exp (g θ)) ∂μ + ∫⁻ θ, ENNReal.ofReal (exp (g (-θ))) ∂μ :=
          lintegral_add_left hm _
      _ = 2 * ∫⁻ θ, ENNReal.ofReal (exp (g θ)) ∂μ := by
          rw [lintegral_neg_eq_self (fun θ ↦ ENNReal.ofReal (exp (g θ))), two_mul]
  rw [htop, top_le_iff, ENNReal.mul_eq_top] at h2
  simpa using h2

variable {ι : Type*} [Fintype ι]

/-- The **unnormalized conjugate prior** of the natural exponential family of `ν` with the identity
statistic, with hyperparameters `n₀` and `x₀`: Lebesgue measure with the density
`exp (n₀ ⟪x₀, θ⟫ - n₀ M(θ))` on the natural parameter space and `0` off it, where `M` is the log
partition function. -/
def conjugatePriorMeasure (ν : Measure (EuclideanSpace ℝ ι)) (n₀ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  volume.withDensity ((naturalParameterSpace ν id).indicator fun θ ↦
    ENNReal.ofReal (exp (n₀ * ⟪x₀, θ⟫ - n₀ * logPartition ν id θ)))

/-- The defining formula of the conjugate measure. -/
theorem conjugatePriorMeasure_def (ν : Measure (EuclideanSpace ℝ ι)) (n₀ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) :
    conjugatePriorMeasure ν n₀ x₀ =
      volume.withDensity ((naturalParameterSpace ν id).indicator fun θ ↦
        ENNReal.ofReal (exp (n₀ * ⟪x₀, θ⟫ - n₀ * logPartition ν id θ))) :=
  (rfl)

variable {ν : Measure (EuclideanSpace ℝ ι)} {n₀ : ℝ} {x₀ : EuclideanSpace ℝ ι}

/-- The conjugate measure is absolutely continuous with respect to Lebesgue measure. -/
theorem conjugatePriorMeasure_absolutelyContinuous :
    conjugatePriorMeasure ν n₀ x₀ ≪ volume :=
  withDensity_absolutelyContinuous _ _

/-- When the natural parameter space is the whole space, the conjugate measure is Lebesgue measure
with the density `exp (n₀ ⟪x₀, θ⟫ - n₀ M(θ))`. -/
theorem conjugatePriorMeasure_of_naturalParameterSpace_eq_univ
    (hΘ : naturalParameterSpace ν id = univ) :
    conjugatePriorMeasure ν n₀ x₀ = volume.withDensity fun θ ↦
      ENNReal.ofReal (exp (n₀ * ⟪x₀, θ⟫ - n₀ * logPartition ν id θ)) := by
  rw [conjugatePriorMeasure_def, hΘ, indicator_univ]

/-- **The sign of `n₀`.** When the natural parameter space is the whole space `EuclideanSpace ℝ ι`
of positive dimension, a conjugate measure of finite mass has `n₀ > 0`. -/
theorem pos_of_conjugatePriorMeasure_lt_top [Nonempty ι] (hΘ : naturalParameterSpace ν id = univ)
    (h : conjugatePriorMeasure ν n₀ x₀ univ < ∞) : 0 < n₀ := by
  by_contra hn₀
  push Not at hn₀
  -- For `n₀ ≤ 0` the exponent `n₀ ⟪x₀, θ⟫ - n₀ M(θ)` is convex, since `M` is.
  have hM : ConvexOn ℝ univ (logPartition ν id) := hΘ ▸ convexOn_logPartition ν id
  have hg : ConvexOn ℝ univ fun θ ↦ n₀ * ⟪x₀, θ⟫ - n₀ * logPartition ν id θ :=
    (((n₀ • innerₛₗ ℝ x₀).convexOn convex_univ).add (hM.smul (neg_nonneg.2 hn₀))).congr
      fun θ _ ↦ by simp only [Pi.add_apply, LinearMap.smul_apply,
        innerₛₗ_apply_apply, smul_eq_mul]; ring
  rw [conjugatePriorMeasure_of_naturalParameterSpace_eq_univ hΘ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_exp_eq_top_of_convexOn volume hg] at h
  exact lt_irrefl _ h

end TauCeti
