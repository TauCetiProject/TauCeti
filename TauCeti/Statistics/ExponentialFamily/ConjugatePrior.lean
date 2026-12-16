/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.Statistics.ExponentialFamily.MaximumLikelihood

import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.Support.ConvexHull

/-!
# Conjugate priors for natural exponential families

Let `ν` be a measure on a finite-dimensional real inner product space `E`, with natural parameter
space `Θ` and log partition function `M` for the statistic `id`. The conjugate measure with
hyperparameters `n₀ : ℝ` and `x₀ : E` is the measure on parameters with density
`exp (n₀ ⟪x₀, θ⟫ - n₀ M(θ))` on `Θ`, and `0` off `Θ`, with respect to the reference measure
`volume` (Lebesgue measure for `EuclideanSpace ℝ ι`). Whenever its total mass is positive and
finite, normalizing it gives the conjugate prior of Diaconis and Ylvisaker: the posterior after
observations drawn from the exponential family is again of this form, with updated
hyperparameters.

This file decides when the conjugate measure can be normalized.

* It is nonzero exactly when `Θ` has nonempty interior; a convex set with empty interior is null.
* For `n₀ > 0` it is finite as soon as `x₀` lies in the interior `𝒳` of the convex hull of the
  support of `ν`: the coercivity of the shifted partition function gives
  `exp (n₀ ⟪x₀, θ⟫ - n₀ M(θ)) ≤ C exp (-n₀ ρ ‖θ‖)` for some `ρ > 0`.
* Conversely, for `n₀ > 0`, `ν ≠ 0` and `Θ` with nonempty interior, the mass is infinite when
  `x₀ ∉ 𝒳`. A direction `u` separating `x₀` from the support has `⟪u, x⟫ ≤ ⟪u, x₀⟫` for
  `ν`-almost every `x`; the density does not decrease along `u`, so it has the same positive
  integral over infinitely many disjoint translates of a ball in `Θ`.
* When `Θ` is the whole (nontrivial) space, a finite conjugate measure has `n₀ > 0`: otherwise the
  exponent is convex, and the density at `θ` and at `-θ` add up to at least its value at `0`.

## Main definitions

* `TauCeti.conjugateDensity ν n₀ x₀`: the density `exp (n₀ ⟪x₀, θ⟫ - n₀ M(θ))` on `Θ`, `0` off it.
* `TauCeti.conjugatePriorMeasure ν n₀ x₀`: the unnormalized conjugate measure, `volume` with
  density `conjugateDensity ν n₀ x₀`.

## Main results

* `TauCeti.continuousOn_conjugateDensity`: the conjugate density is continuous on the interior of
  the natural parameter space.
* `TauCeti.aemeasurable_conjugateDensity`: the conjugate density is almost everywhere measurable
  with respect to `volume`.
* `TauCeti.conjugatePriorMeasure_compl_naturalParameterSpace`: the conjugate measure gives zero
  mass to the complement of the natural parameter space.
* `TauCeti.conjugatePriorMeasure_eq_zero_iff`: the conjugate measure vanishes exactly when the
  natural parameter space has empty interior.
* `TauCeti.exists_conjugateDensity_le_exp_neg_mul_norm`: for `n₀ > 0` and `x₀ ∈ 𝒳`, the conjugate
  density is at most `C exp (-n₀ ρ ‖θ‖)` for some `ρ > 0`.
* `TauCeti.isFiniteMeasure_conjugatePriorMeasure`: finiteness for `n₀ > 0` and `x₀ ∈ 𝒳`.
* `TauCeti.conjugatePriorMeasure_univ_eq_top`: infinite mass for `n₀ > 0`, `ν ≠ 0`, `Θ` with
  nonempty interior and `x₀ ∉ 𝒳`.
* `TauCeti.conjugatePriorMeasure_lt_top_iff`: for `n₀ > 0`, `ν ≠ 0` and `Θ` with nonempty
  interior, the conjugate measure is finite if and only if `x₀ ∈ 𝒳`.
* `TauCeti.pos_of_conjugatePriorMeasure_lt_top`: when `Θ = E` and `E` is nontrivial, finiteness
  forces `n₀ > 0`.

## References

* P. Diaconis and D. Ylvisaker, *Conjugate priors for exponential families*, Ann. Statist. 7
  (1979), 269–281: the family (2.3), pp. 271–272, and Theorem 1, p. 272. The bound proving
  finiteness is not theirs; it is the coercivity estimate
  `MeasureTheory.Measure.exists_mul_exp_mul_norm_le_lintegral_exp_inner_sub`.
-/

public section

noncomputable section

open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasureSpace E]
  {ν : Measure E} {n₀ : ℝ} {x₀ θ : E}

/-- **The conjugate density** with hyperparameters `n₀` and `x₀` of the natural exponential family
with base measure `ν` and statistic `id`: `exp (n₀ ⟪x₀, θ⟫ - n₀ M(θ))` on the natural parameter
space and `0` off it, where `M` is the log partition function. -/
def conjugateDensity (ν : Measure E) (n₀ : ℝ) (x₀ : E) : E → ℝ≥0∞ :=
  (naturalParameterSpace ν id).indicator fun θ ↦
    ENNReal.ofReal (exp (n₀ * ⟪x₀, θ⟫ - n₀ * logPartition ν id θ))

theorem conjugateDensity_def (ν : Measure E) (n₀ : ℝ) (x₀ : E) :
    conjugateDensity ν n₀ x₀ = (naturalParameterSpace ν id).indicator fun θ ↦
      ENNReal.ofReal (exp (n₀ * ⟪x₀, θ⟫ - n₀ * logPartition ν id θ)) :=
  (rfl)

@[simp]
theorem conjugateDensity_of_mem (hθ : θ ∈ naturalParameterSpace ν id) :
    conjugateDensity ν n₀ x₀ θ = ENNReal.ofReal (exp (n₀ * ⟪x₀, θ⟫ - n₀ * logPartition ν id θ)) :=
  indicator_of_mem hθ _

@[simp]
theorem conjugateDensity_of_notMem (hθ : θ ∉ naturalParameterSpace ν id) :
    conjugateDensity ν n₀ x₀ θ = 0 :=
  indicator_of_notMem hθ _

/-- **The conjugate measure** with hyperparameters `n₀` and `x₀` of the natural exponential family
with base measure `ν` and statistic `id`: the reference measure `volume` with density
`exp (n₀ ⟪x₀, θ⟫ - n₀ M(θ))` on the natural parameter space and `0` off it, where `M` is the log
partition function. -/
def conjugatePriorMeasure (ν : Measure E) (n₀ : ℝ) (x₀ : E) : Measure E :=
  volume.withDensity (conjugateDensity ν n₀ x₀)

theorem conjugatePriorMeasure_def (ν : Measure E) (n₀ : ℝ) (x₀ : E) :
    conjugatePriorMeasure ν n₀ x₀ = volume.withDensity (conjugateDensity ν n₀ x₀) :=
  (rfl)

/-- The conjugate mass of a measurable set is the integral of the conjugate density over it. -/
@[simp]
theorem conjugatePriorMeasure_apply (ν : Measure E) (n₀ : ℝ) (x₀ : E) {s : Set E}
    (hs : MeasurableSet s) :
    conjugatePriorMeasure ν n₀ x₀ s = ∫⁻ θ in s, conjugateDensity ν n₀ x₀ θ := by
  rw [conjugatePriorMeasure_def, withDensity_apply _ hs]

/-- Off the interior of the convex hull of the support, some nonzero direction `u` keeps natural
parameters natural and does not decrease the conjugate density along it. -/
private theorem exists_ne_zero_conjugateDensity_le_add_smul [FiniteDimensional ℝ E]
    [OpensMeasurableSpace E] (hν : ν ≠ 0) (hn₀ : 0 < n₀)
    (hx₀ : x₀ ∉ interior (convexHull ℝ ν.support)) :
    ∃ u : E, u ≠ 0 ∧ ∀ θ ∈ naturalParameterSpace ν id, ∀ t : ℝ, 0 ≤ t →
      conjugateDensity ν n₀ x₀ θ ≤ conjugateDensity ν n₀ x₀ (θ + t • u) := by
  have : NeZero ν := ⟨hν⟩
  obtain ⟨u, hu0, hle⟩ := ν.exists_ne_zero_ae_inner_le_of_notMem_interior_convexHull_support hν hx₀
  refine ⟨u, hu0, fun θ hθ t ht ↦ ?_⟩
  have hv : ∀ᵐ x ∂ν, ⟪t • u, id x⟫ ≤ t * ⟪u, x₀⟫ := by
    filter_upwards [hle] with x hx
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left hx ht
  have hM := logPartition_add_le aemeasurable_id hv hθ
  rw [conjugateDensity_of_mem hθ,
    conjugateDensity_of_mem (add_mem_naturalParameterSpace aemeasurable_id hv hθ)]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
  rw [inner_add_right, real_inner_smul_right, real_inner_comm u x₀]
  nlinarith [mul_le_mul_of_nonneg_left hM hn₀.le]

/-- **The domination bound.** For `n₀ > 0` and `x₀` in the interior of the convex hull of the
support of `ν`, the conjugate density is at most `C exp (-n₀ ρ ‖θ‖)` for some `ρ > 0`. -/
theorem exists_conjugateDensity_le_exp_neg_mul_norm [FiniteDimensional ℝ E]
    [OpensMeasurableSpace E] (hn₀ : 0 < n₀) (hx₀ : x₀ ∈ interior (convexHull ℝ ν.support)) :
    ∃ C ρ : ℝ, 0 < ρ ∧
      ∀ θ, conjugateDensity ν n₀ x₀ θ ≤ ENNReal.ofReal (C * exp (-(n₀ * ρ * ‖θ‖))) := by
  have : NeZero ν := ⟨fun h0 ↦ by simp [h0] at hx₀⟩
  obtain ⟨ρ, hρ, m, hm, hcoer⟩ := ν.exists_mul_exp_mul_norm_le_lintegral_exp_inner_sub hx₀
  have hm1 : min m 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  set m' := (min m 1).toReal
  have hm' : 0 < m' := ENNReal.toReal_pos (lt_min hm one_pos).ne' hm1
  refine ⟨exp (-n₀ * log m'), ρ, hρ, fun θ ↦ ?_⟩
  by_cases hθ : θ ∈ naturalParameterSpace ν id
  · rw [conjugateDensity_of_mem hθ, ← exp_add]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
    have h1 := (mul_le_mul_left (min_le_left m 1) _).trans (hcoer θ)
    rw [lintegral_exp_inner_sub_eq hθ, ← ENNReal.ofReal_toReal hm1,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_le_ofReal_iff (exp_pos _).le] at h1
    have h2 := log_le_log (by positivity) h1
    rw [log_mul hm'.ne' (exp_pos _).ne', log_exp, log_exp, real_inner_comm] at h2
    nlinarith [mul_le_mul_of_nonneg_left h2 hn₀.le]
  · rw [conjugateDensity_of_notMem hθ]
    exact zero_le

/-- The conjugate density is continuous on the interior of the natural parameter space. -/
theorem continuousOn_conjugateDensity [FiniteDimensional ℝ E] (ν : Measure E) (n₀ : ℝ)
    (x₀ : E) :
    ContinuousOn (conjugateDensity ν n₀ x₀) (interior (naturalParameterSpace ν id)) := by
  have hM : ContinuousOn (logPartition ν id) (interior (naturalParameterSpace ν id)) :=
    analyticOnNhd_logPartition.continuousOn
  have hg : ContinuousOn (fun θ ↦ ENNReal.ofReal (exp (n₀ * ⟪x₀, θ⟫ - n₀ * logPartition ν id θ)))
      (interior (naturalParameterSpace ν id)) :=
    ENNReal.continuous_ofReal.comp_continuousOn (continuous_exp.comp_continuousOn
      ((by fun_prop : Continuous fun θ : E ↦ n₀ * ⟪x₀, θ⟫).continuousOn.sub
        (continuousOn_const.mul hM)))
  exact hg.congr fun θ hθ ↦ conjugateDensity_of_mem (interior_subset hθ)

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- The conjugate density is almost everywhere measurable: off the frontier of the convex natural
parameter space, which is null, it agrees with its restriction to the interior, where it is
continuous. -/
theorem aemeasurable_conjugateDensity (ν : Measure E) (n₀ : ℝ) (x₀ : E) :
    AEMeasurable (conjugateDensity ν n₀ x₀) volume := by
  have hs := isOpen_interior (s := naturalParameterSpace ν id)
  refine ((aemeasurable_indicator_iff hs.measurableSet).2
    ((continuousOn_conjugateDensity ν n₀ x₀).aemeasurable hs.measurableSet)).congr ?_
  refine (indicator_ae_eq_of_ae_eq_set (interior_ae_eq_of_null_frontier
    ((convex_naturalParameterSpace ν id).addHaar_frontier volume))).trans (.of_eq ?_)
  rw [conjugateDensity_def, indicator_indicator, inter_self]

/-- The conjugate measure is concentrated on the natural parameter space: its complement is
null. -/
theorem conjugatePriorMeasure_compl_naturalParameterSpace (ν : Measure E) (n₀ : ℝ) (x₀ : E) :
    conjugatePriorMeasure ν n₀ x₀ (naturalParameterSpace ν id)ᶜ = 0 := by
  rw [conjugatePriorMeasure_def,
    withDensity_apply_eq_zero' (aemeasurable_conjugateDensity ν n₀ x₀)]
  exact measure_mono_null (fun θ hθ ↦ hθ.1 (conjugateDensity_of_notMem hθ.2)) measure_empty

/-- On a ball inside the interior of the natural parameter space, the conjugate density has
positive integral. -/
private theorem setLIntegral_ball_conjugateDensity_pos (ν : Measure E) (n₀ : ℝ) (x₀ : E)
    {θ₁ : E} {r : ℝ} (hr : 0 < r)
    (hB : Metric.ball θ₁ r ⊆ interior (naturalParameterSpace ν id)) :
    0 < ∫⁻ θ in Metric.ball θ₁ r, conjugateDensity ν n₀ x₀ θ := by
  refine pos_iff_ne_zero.2 fun h0 ↦ (Metric.measure_ball_pos volume θ₁ hr).ne' ?_
  rw [lintegral_eq_zero_iff'
      (((continuousOn_conjugateDensity ν n₀ x₀).mono hB).aemeasurable measurableSet_ball),
    Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball] at h0
  refine measure_eq_zero_iff_ae_notMem.2 (h0.mono fun θ hθ hθB ↦ ?_)
  rw [Pi.zero_apply, conjugateDensity_of_mem (interior_subset (hB hθB))] at hθ
  exact (ENNReal.ofReal_pos.2 (exp_pos _)).ne' (hθ hθB)

/-- The conjugate measure vanishes exactly when the natural parameter space has empty interior. -/
theorem conjugatePriorMeasure_eq_zero_iff :
    conjugatePriorMeasure ν n₀ x₀ = 0 ↔ interior (naturalParameterSpace ν id) = ∅ := by
  refine ⟨fun h0 ↦ eq_empty_iff_forall_notMem.2 fun θ₁ hθ₁ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 isOpen_interior θ₁ hθ₁
    have hpos := setLIntegral_ball_conjugateDensity_pos ν n₀ x₀ hr hB
    rw [← conjugatePriorMeasure_apply ν n₀ x₀ measurableSet_ball, h0] at hpos
    exact (lt_irrefl _ hpos).elim
  · -- a convex set with empty interior lies in its frontier, which is null
    have hnull : volume (naturalParameterSpace ν id) = 0 :=
      measure_mono_null (by rw [frontier, h, sdiff_empty]; exact subset_closure)
        ((convex_naturalParameterSpace ν id).addHaar_frontier volume)
    rw [conjugatePriorMeasure_def, ← withDensity_zero (μ := volume)]
    refine withDensity_congr_ae ((measure_eq_zero_iff_ae_notMem.1 hnull).mono fun θ hθ ↦ ?_)
    rw [conjugateDensity_of_notMem hθ, Pi.zero_apply]

/-- The conjugate measure is nonzero when the natural parameter space has nonempty interior. -/
theorem conjugatePriorMeasure_ne_zero (hΘ : (interior (naturalParameterSpace ν id)).Nonempty) :
    conjugatePriorMeasure ν n₀ x₀ ≠ 0 :=
  fun h0 ↦ hΘ.ne_empty (conjugatePriorMeasure_eq_zero_iff.1 h0)

/-- **Finiteness of the conjugate measure.** For `n₀ > 0` and `x₀` in the interior of the convex
hull of the support of `ν`, the conjugate measure is finite. It is also nonzero, so normalizable,
when the natural parameter space has nonempty interior (`conjugatePriorMeasure_ne_zero`). -/
theorem isFiniteMeasure_conjugatePriorMeasure (hn₀ : 0 < n₀)
    (hx₀ : x₀ ∈ interior (convexHull ℝ ν.support)) :
    IsFiniteMeasure (conjugatePriorMeasure ν n₀ x₀) := by
  obtain ⟨C, ρ, hρ, hbound⟩ := exists_conjugateDensity_le_exp_neg_mul_norm hn₀ hx₀
  refine ⟨?_⟩
  rw [conjugatePriorMeasure_apply ν n₀ x₀ MeasurableSet.univ, Measure.restrict_univ]
  exact (lintegral_mono hbound).trans_lt
    ((integrable_exp_neg_mul_norm volume (mul_pos hn₀ hρ)).const_mul _).lintegral_lt_top

/-- **Improperness off `𝒳`.** For `n₀ > 0`, a nonzero `ν` and a natural parameter space with
nonempty interior, the conjugate measure has infinite mass when `x₀` lies outside the interior of
the convex hull of the support of `ν`. -/
theorem conjugatePriorMeasure_univ_eq_top (hν : ν ≠ 0)
    (hΘ : (interior (naturalParameterSpace ν id)).Nonempty) (hn₀ : 0 < n₀)
    (hx₀ : x₀ ∉ interior (convexHull ℝ ν.support)) :
    conjugatePriorMeasure ν n₀ x₀ univ = ∞ := by
  set F := conjugateDensity ν n₀ x₀
  obtain ⟨u, hu0, hmono⟩ := exists_ne_zero_conjugateDensity_le_add_smul hν hn₀ hx₀
  -- translates of a ball in the interior by multiples of `v`, a multiple of `u` of length `2 r`
  obtain ⟨θ₁, hθ₁⟩ := hΘ
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 isOpen_interior θ₁ hθ₁
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu0
  set v : E := (2 * r / ‖u‖) • u
  have hv : ‖v‖ = 2 * r := by
    rw [norm_smul, norm_of_nonneg (by positivity), div_mul_cancel₀ _ hu'.ne']
  set B : ℕ → Set E := fun k ↦ Metric.ball (θ₁ + (k : ℝ) • v) r
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    intro k l hkl
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hv, Real.norm_eq_abs]
    have h1 : (1 : ℝ) ≤ |(k : ℝ) - l| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (Int.natCast_inj.not.2 hkl))
    nlinarith
  -- each translate carries at least the mass of the ball itself
  have hpiece (k : ℕ) : ∫⁻ θ in Metric.ball θ₁ r, F θ ≤ ∫⁻ θ in B k, F θ := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
    refine le_of_le_of_eq (lintegral_mono fun θ ↦ ?_)
      (lintegral_add_right_eq_self ((B k).indicator F) ((k : ℝ) • v))
    by_cases hθ : θ ∈ Metric.ball θ₁ r
    · have hθ' : θ + (k : ℝ) • v ∈ B k := by
        simpa only [B, Metric.mem_ball, dist_add_right] using hθ
      rw [indicator_of_mem hθ, indicator_of_mem hθ', smul_smul]
      exact hmono θ (interior_subset (hB hθ)) _ (by positivity)
    · rw [indicator_of_notMem hθ]
      exact zero_le
  have hI := setLIntegral_ball_conjugateDensity_pos ν n₀ x₀ hr hB
  rw [conjugatePriorMeasure_apply ν n₀ x₀ MeasurableSet.univ, Measure.restrict_univ]
  refine eq_top_iff.2 ?_
  calc ∞ = ∑' _ : ℕ, ∫⁻ θ in Metric.ball θ₁ r, F θ :=
        (ENNReal.tsum_const_eq_top_of_ne_zero hI.ne').symm
    _ ≤ ∑' k, ∫⁻ θ in B k, F θ := tsum_le_tsum hpiece
    _ = ∫⁻ θ in ⋃ k, B k, F θ := (lintegral_iUnion (fun _ ↦ measurableSet_ball) hdisj F).symm
    _ ≤ ∫⁻ θ, F θ := setLIntegral_le_lintegral _ _

/-- **Properness of conjugate priors** (Diaconis–Ylvisaker, Theorem 1). For `n₀ > 0`, a nonzero `ν`
and a natural parameter space with nonempty interior, the conjugate measure is finite if and only
if `x₀` lies in the interior of the convex hull of the support of `ν`. -/
theorem conjugatePriorMeasure_lt_top_iff (hν : ν ≠ 0)
    (hΘ : (interior (naturalParameterSpace ν id)).Nonempty) (hn₀ : 0 < n₀) :
    conjugatePriorMeasure ν n₀ x₀ univ < ∞ ↔ x₀ ∈ interior (convexHull ℝ ν.support) := by
  refine ⟨fun h ↦ ?_, fun h ↦
    (isFiniteMeasure_conjugatePriorMeasure hn₀ h).measure_univ_lt_top⟩
  by_contra hx
  exact h.ne (conjugatePriorMeasure_univ_eq_top hν hΘ hn₀ hx)

/-- **The sign of `n₀`.** If the natural parameter space is the whole of a nontrivial space, then a
finite conjugate measure has `n₀ > 0`. -/
theorem pos_of_conjugatePriorMeasure_lt_top [Nontrivial E]
    (hΘ : naturalParameterSpace ν id = univ) (h : conjugatePriorMeasure ν n₀ x₀ univ < ∞) :
    0 < n₀ := by
  by_contra hn
  rw [not_lt] at hn
  set g : E → ℝ := fun θ ↦ n₀ * ⟪x₀, θ⟫ - n₀ * logPartition ν id θ
  set F : E → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal (exp (g θ))
  have hF : conjugatePriorMeasure ν n₀ x₀ = volume.withDensity F := by
    rw [conjugatePriorMeasure_def, conjugateDensity_def, hΘ, indicator_univ]
  have hM : Continuous (logPartition ν id) := by
    rw [← continuousOn_univ, ← interior_univ, ← hΘ]
    exact analyticOnNhd_logPartition.continuousOn
  have hFm : Measurable F := by
    simp only [F, g]
    fun_prop
  -- for `n₀ ≤ 0` the exponent `g` is convex, so `F θ + F (-θ) ≥ F 0`
  have hconv := convexOn_logPartition ν id
  rw [hΘ] at hconv
  have hF0 (θ : E) : F 0 ≤ F θ + F (-θ) := by
    have hmid := hconv.2 (mem_univ θ) (mem_univ (-θ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, smul_neg, add_neg_cancel] at hmid
    have hg : 2 * g 0 ≤ g θ + g (-θ) := by
      simp only [g, inner_zero_right, inner_neg_right]
      nlinarith [mul_le_mul_of_nonpos_left hmid hn]
    rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total (g θ) (g (-θ)) with h' | h'
    · linarith [exp_le_exp.2 (show g 0 ≤ g (-θ) by linarith), exp_pos (g θ)]
    · linarith [exp_le_exp.2 (show g 0 ≤ g θ by linarith), exp_pos (g (-θ))]
  rw [hF, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have htop : ∫⁻ θ, F θ + F (-θ) = ∞ := by
    refine eq_top_iff.2 (le_of_eq_of_le ?_ (lintegral_mono hF0))
    rw [lintegral_const, measure_univ_of_isAddLeftInvariant, ENNReal.mul_top]
    exact (ENNReal.ofReal_pos.2 (exp_pos _)).ne'
  rw [lintegral_add_left hFm, lintegral_neg_eq_self] at htop
  exact (ENNReal.add_lt_top.2 ⟨h, h⟩).ne htop

end TauCeti
