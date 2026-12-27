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
import TauCeti.Analysis.Convex.Integral
import TauCeti.Analysis.Convex.Measure

/-!
# Conjugate priors for natural exponential families

Let `ν` be a measure on `E = EuclideanSpace ℝ ι`, the reference measure of the natural exponential
family with the identity statistic, with natural parameter space `Θ` and log partition function
`M`. For hyperparameters `n₀ : ℝ` and `x₀ : E`, the **conjugate measure** `conjugatePriorMeasure ν
n₀ x₀` is Lebesgue measure with the density

`f_{n₀, x₀}(θ) = exp (n₀ ⟪x₀, θ⟫ - n₀ M(θ))`

on `Θ` and `0` off `Θ`. When its total mass is positive and finite, the normalized measure is the
conjugate prior of Diaconis and Ylvisaker. If `Θ = E` and `E` has positive dimension, a finite
conjugate measure has `n₀ > 0`: for `n₀ ≤ 0` the exponent is a convex function on `E`, and the
exponential of a convex function has infinite integral (`ConvexOn.lintegral_exp_eq_top`).

## Main definitions

* `TauCeti.conjugatePriorMeasure ν n₀ x₀`: the unnormalized conjugate prior.

## Main results

* `TauCeti.conjugatePriorMeasure_apply`, `TauCeti.lintegral_conjugatePriorMeasure`: the conjugate
  measure of a set, and integrals against it, as integrals over `Θ` for Lebesgue measure.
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

/-- The conjugate measure is Lebesgue measure on the natural parameter space with the density
`exp (n₀ ⟪x₀, θ⟫ - n₀ M(θ))`. -/
theorem conjugatePriorMeasure_eq_withDensity_restrict :
    conjugatePriorMeasure ν n₀ x₀ =
      (volume.restrict (naturalParameterSpace ν id)).withDensity fun θ ↦
        ENNReal.ofReal (exp (n₀ * ⟪x₀, θ⟫ - n₀ * logPartition ν id θ)) := by
  have hΘ := (convex_naturalParameterSpace ν id).nullMeasurableSet volume
  ext s hs
  rw [conjugatePriorMeasure_def, withDensity_apply _ hs, withDensity_apply _ hs,
    lintegral_indicator₀ (hΘ.mono_ac Measure.restrict_le_self.absolutelyContinuous),
    Measure.restrict_restrict₀ (hΘ.mono_ac Measure.restrict_le_self.absolutelyContinuous),
    Measure.restrict_restrict hs, inter_comm]

/-- The conjugate measure of a set `s` is the Lebesgue integral of `exp (n₀ ⟪x₀, θ⟫ - n₀ M(θ))`
over the part of `s` in the natural parameter space. The set `s` need not be measurable. -/
@[simp]
theorem conjugatePriorMeasure_apply (s : Set (EuclideanSpace ℝ ι)) :
    conjugatePriorMeasure ν n₀ x₀ s = ∫⁻ θ in s ∩ naturalParameterSpace ν id,
      ENNReal.ofReal (exp (n₀ * ⟪x₀, θ⟫ - n₀ * logPartition ν id θ)) := by
  have hΘ := (convex_naturalParameterSpace ν id).nullMeasurableSet volume
  rw [conjugatePriorMeasure_eq_withDensity_restrict, withDensity_apply',
    Measure.restrict_restrict₀' hΘ]

/-- An integral against the conjugate measure is an integral over the natural parameter space for
Lebesgue measure, weighted by `exp (n₀ ⟪x₀, θ⟫ - n₀ M(θ))`. The integrand `f` need not be
measurable. -/
theorem lintegral_conjugatePriorMeasure (f : EuclideanSpace ℝ ι → ℝ≥0∞) :
    ∫⁻ θ, f θ ∂conjugatePriorMeasure ν n₀ x₀ = ∫⁻ θ in naturalParameterSpace ν id,
      ENNReal.ofReal (exp (n₀ * ⟪x₀, θ⟫ - n₀ * logPartition ν id θ)) * f θ := by
  -- `M` is convex on `Θ`, hence continuous on its interior, which has full measure in `Θ`.
  have hM : AEMeasurable (logPartition ν id) (volume.restrict (naturalParameterSpace ν id)) := by
    rw [(convex_naturalParameterSpace ν id).restrict_eq_restrict_interior volume]
    exact (convexOn_logPartition ν id).continuousOn_interior.aemeasurable
      isOpen_interior.measurableSet
  rw [conjugatePriorMeasure_eq_withDensity_restrict,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ (by fun_prop) (by simp)]
  simp only [Pi.mul_apply]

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
  rw [conjugatePriorMeasure_apply, hΘ, inter_univ, Measure.restrict_univ,
    hg.lintegral_exp_eq_top volume] at h
  exact lt_irrefl _ h

end TauCeti
