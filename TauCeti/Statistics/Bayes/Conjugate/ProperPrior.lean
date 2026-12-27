/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Statistics.Bayes.Conjugate.ExponentialFamily

import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Integral
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.Separation
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Statistics.ExponentialFamily.MaximumLikelihood

/-!
# Properness of conjugate priors for natural exponential families

Let `ν` be a reference measure on `E = EuclideanSpace ℝ ι` (`ι` finite) for the natural
exponential family with the identity statistic, with natural parameter space `Θ` and log partition
function `M`. For hyperparameters `n₀ : ℝ` and `x₀ : E`, the unnormalized conjugate prior
`TauCeti.conjugatePriorMeasure ν n₀ x₀` has Lebesgue density
`exp (n₀ ⟪x₀, θ⟫ - n₀ M(θ))` on `Θ` and `0` off `Θ`.

This file characterizes when `conjugatePriorMeasure ν n₀ x₀` is a proper (finite, normalizable)
measure, proving Theorem 1 of Diaconis and Ylvisaker.

## Main results

* `TauCeti.exists_inner_add_mul_norm_le_logPartition`: linear coercivity of the log partition
  function at any `x₀ ∈ interior (convexHull ℝ ν.support)` on a finite-dimensional real inner
  product space, without assuming openness or nonemptiness of `Θ` or measurability of open sets.
* `TauCeti.exists_exp_mul_inner_sub_mul_logPartition_le_mul_exp_neg_mul_norm`: exponential decay
  of `θ ↦ exp (n₀ * ⟪x₀, θ⟫ - n₀ * logPartition ν id θ)` on `Θ` for `0 < n₀` and
  `x₀ ∈ interior (convexHull ℝ ν.support)`.
* `TauCeti.conjugatePriorMeasure_lt_top`: finiteness of `conjugatePriorMeasure ν n₀ x₀` for
  `0 < n₀` and `x₀ ∈ interior (convexHull ℝ ν.support)`, with no openness or nonemptiness
  assumption on `Θ`.
* `TauCeti.conjugatePriorMeasure_univ_pos_iff`: `0 < conjugatePriorMeasure ν n₀ x₀ univ` if and
  only if `interior Θ` is nonempty, for arbitrary `n₀` and `x₀`.
* `TauCeti.isProbabilityMeasure_inv_smul_conjugatePriorMeasure`: the normalized conjugate measure
  is a probability measure when `interior Θ` is nonempty, `0 < n₀`, and
  `x₀ ∈ interior (convexHull ℝ ν.support)`.
* `TauCeti.conjugatePriorMeasure_eq_top_of_notMem`: infinite total mass when `ν ≠ 0`,
  `interior Θ` is nonempty, `0 ≤ n₀`, and `x₀ ∉ interior (convexHull ℝ ν.support)`.
* `TauCeti.conjugatePriorMeasure_lt_top_iff`: for `ν ≠ 0`, nonempty `interior Θ`, and `0 < n₀`,
  `conjugatePriorMeasure ν n₀ x₀ univ < ∞` if and only if `x₀ ∈ interior (convexHull ℝ ν.support)`.

## References

* P. Diaconis and D. Ylvisaker, *Conjugate priors for exponential families*, Ann. Statist. **7**
  (1979), 269–281, Theorem 1, p. 272.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

section Coercivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- **Linear coercivity of the log partition function.** If `x₀` lies in the interior of the
convex hull of the support of `ν`, then there exist `δ > 0` and `c : ℝ` such that
`⟪x₀, θ⟫ + δ * ‖θ‖ + c ≤ logPartition ν id θ` for every natural parameter `θ`. -/
theorem exists_inner_add_mul_norm_le_logPartition {ν : Measure E} {x₀ : E}
    (hx₀ : x₀ ∈ interior (convexHull ℝ ν.support)) :
    ∃ δ > 0, ∃ c : ℝ, ∀ θ ∈ naturalParameterSpace ν id,
      ⟪x₀, θ⟫ + δ * ‖θ‖ + c ≤ logPartition ν id θ := by
  have : NeZero ν := ⟨fun h0 ↦ by simp [h0] at hx₀⟩
  obtain ⟨δ, hδ, m, hm, hcoer⟩ :=
    ν.exists_mul_exp_mul_norm_le_lintegral_exp_inner_sub_of_aemeasurable hx₀
  have hm' : min m 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  set η : ℝ := (min m 1).toReal
  have hη : 0 < η := ENNReal.toReal_pos (lt_min hm one_pos).ne' hm'
  refine ⟨δ, hδ, log η, fun θ hθ ↦ ?_⟩
  have hinner : AEMeasurable (fun x ↦ ⟪θ, x⟫) ν := by
    simpa only [Function.comp_def, id_eq, log_exp] using
      measurable_log.comp_aemeasurable (mem_naturalParameterSpace.mp hθ).aemeasurable
  have hle : ENNReal.ofReal (η * exp (δ * ‖θ‖)) ≤
      ENNReal.ofReal (exp (logPartition ν id θ - ⟪x₀, θ⟫)) := by
    rw [ENNReal.ofReal_mul hη.le, ENNReal.ofReal_toReal hm']
    exact (mul_le_mul_left (min_le_left _ _) _).trans
      ((hcoer θ hinner).trans_eq (by
        simpa only [id_eq, neg_sub, real_inner_comm θ x₀] using lintegral_exp_inner_sub hθ))
  rw [ENNReal.ofReal_le_ofReal_iff (exp_pos _).le] at hle
  have hlog := log_le_log (mul_pos hη (exp_pos _)) hle
  rw [log_mul hη.ne' (exp_pos _).ne', log_exp, log_exp] at hlog
  linarith

/-- **Exponential decay of the conjugate prior density.** If `0 < n₀` and `x₀` lies in the
interior of the convex hull of the support of `ν`, then the conjugate density
`θ ↦ exp (n₀ * ⟪x₀, θ⟫ - n₀ * logPartition ν id θ)` decays exponentially in `‖θ‖` on the natural
parameter space. -/
theorem exists_exp_mul_inner_sub_mul_logPartition_le_mul_exp_neg_mul_norm {ν : Measure E} {n₀ : ℝ}
    (hn₀ : 0 < n₀) {x₀ : E} (hx₀ : x₀ ∈ interior (convexHull ℝ ν.support)) :
    ∃ C > 0, ∃ α > 0, ∀ θ ∈ naturalParameterSpace ν id,
      exp (n₀ * ⟪x₀, θ⟫ - n₀ * logPartition ν id θ) ≤ C * exp (-(α * ‖θ‖)) := by
  obtain ⟨δ, hδ, c, hbound⟩ := exists_inner_add_mul_norm_le_logPartition hx₀
  refine ⟨exp (-(n₀ * c)), exp_pos _, n₀ * δ, mul_pos hn₀ hδ, fun θ hθ ↦ ?_⟩
  rw [← exp_add, exp_le_exp]
  have h := mul_le_mul_of_nonneg_left (hbound θ hθ) hn₀.le
  linarith

end Coercivity

section Properness

variable {ι : Type*} [Fintype ι]

/-- **Sufficiency for properness.** If `0 < n₀` and `x₀` lies in the interior of the convex hull
of the support of `ν`, then the conjugate measure has finite total mass. Neither openness nor
nonemptiness of the natural parameter space is required. -/
theorem conjugatePriorMeasure_lt_top {ν : Measure (EuclideanSpace ℝ ι)} {n₀ : ℝ} (hn₀ : 0 < n₀)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ interior (convexHull ℝ ν.support)) :
    conjugatePriorMeasure ν n₀ x₀ univ < ∞ := by
  obtain ⟨C, _, α, hα, hbound⟩ :=
    exists_exp_mul_inner_sub_mul_logPartition_le_mul_exp_neg_mul_norm hn₀ hx₀
  have hint : Integrable (fun θ : EuclideanSpace ℝ ι ↦ C * exp (-(α * ‖θ‖))) volume :=
    (integrable_exp_neg_mul_norm volume hα).const_mul C
  calc conjugatePriorMeasure ν n₀ x₀ univ
      = ∫⁻ θ in naturalParameterSpace ν id,
          ENNReal.ofReal (exp (n₀ * ⟪x₀, θ⟫ - n₀ * logPartition ν id θ)) := by
        rw [conjugatePriorMeasure_apply, univ_inter]
    _ ≤ ∫⁻ θ in naturalParameterSpace ν id, ENNReal.ofReal (C * exp (-(α * ‖θ‖))) :=
        lintegral_mono_ae ((ae_restrict_mem₀
          ((convex_naturalParameterSpace ν id).nullMeasurableSet volume)).mono
          fun θ hθ ↦ ENNReal.ofReal_le_ofReal (hbound θ hθ))
    _ ≤ ∫⁻ θ, ENNReal.ofReal (C * exp (-(α * ‖θ‖))) := setLIntegral_le_lintegral _ _
    _ < ∞ := hint.lintegral_lt_top

/-- The conjugate measure has positive total mass if and only if the interior of the natural
parameter space is nonempty, for any hyperparameters `n₀` and `x₀`. -/
theorem conjugatePriorMeasure_univ_pos_iff {ν : Measure (EuclideanSpace ℝ ι)} (n₀ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) :
    0 < conjugatePriorMeasure ν n₀ x₀ univ ↔ (interior (naturalParameterSpace ν id)).Nonempty := by
  have hM : AEMeasurable (logPartition ν id)
      (volume.restrict (interior (naturalParameterSpace ν id))) :=
    (convexOn_logPartition ν id).continuousOn_interior.aemeasurable isOpen_interior.measurableSet
  have hf : AEMeasurable (fun θ ↦ ENNReal.ofReal (exp (n₀ * ⟪x₀, θ⟫ - n₀ * logPartition ν id θ)))
      (volume.restrict (interior (naturalParameterSpace ν id))) := by fun_prop
  have hne (θ : EuclideanSpace ℝ ι) :
      ENNReal.ofReal (exp (n₀ * ⟪x₀, θ⟫ - n₀ * logPartition ν id θ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  rw [conjugatePriorMeasure_apply, univ_inter,
    (convex_naturalParameterSpace ν id).restrict_eq_restrict_interior volume,
    pos_iff_ne_zero, ne_eq, lintegral_eq_zero_iff' hf, Filter.EventuallyEq, ae_iff]
  simp only [Pi.zero_apply, hne, not_false_eq_true, ofPred_true, Measure.restrict_apply_univ,
    isOpen_interior.measure_eq_zero_iff volume, ← ne_eq, Set.ne_empty_iff_nonempty]

/-- **Normalizability of the conjugate prior.** When the interior of the natural parameter space
is nonempty, `0 < n₀`, and `x₀` lies in the interior of the convex hull of the support of `ν`, the
normalized conjugate measure is a probability measure. -/
theorem isProbabilityMeasure_inv_smul_conjugatePriorMeasure
    {ν : Measure (EuclideanSpace ℝ ι)} (hΘ : (interior (naturalParameterSpace ν id)).Nonempty)
    {n₀ : ℝ} (hn₀ : 0 < n₀) {x₀ : EuclideanSpace ℝ ι}
    (hx₀ : x₀ ∈ interior (convexHull ℝ ν.support)) :
    IsProbabilityMeasure
      ((conjugatePriorMeasure ν n₀ x₀ univ)⁻¹ • conjugatePriorMeasure ν n₀ x₀) := by
  have : IsFiniteMeasure (conjugatePriorMeasure ν n₀ x₀) := ⟨conjugatePriorMeasure_lt_top hn₀ hx₀⟩
  have : NeZero (conjugatePriorMeasure ν n₀ x₀) :=
    ⟨Measure.measure_univ_pos.mp ((conjugatePriorMeasure_univ_pos_iff n₀ x₀).mpr hΘ)⟩
  infer_instance

/-- Shifting a natural parameter along a direction `u` with `⟪u, x⟫ ≤ ⟪u, x₀⟫` almost everywhere
keeps it in the natural parameter space and increases the log partition function by at most
`t * ⟪u, x₀⟫`. -/
private theorem add_smul_mem_and_logPartition_le {ν : Measure (EuclideanSpace ℝ ι)} [NeZero ν]
    {u x₀ θ : EuclideanSpace ℝ ι} (hu : ∀ᵐ x ∂ν, ⟪u, x⟫ ≤ ⟪u, x₀⟫)
    (hθ : θ ∈ naturalParameterSpace ν id) {t : ℝ} (ht : 0 ≤ t) :
    θ + t • u ∈ naturalParameterSpace ν id ∧
      logPartition ν id (θ + t • u) ≤ logPartition ν id θ + t * ⟪u, x₀⟫ := by
  rw [mem_naturalParameterSpace] at hθ ⊢
  have hg (x : EuclideanSpace ℝ ι) :
      exp ⟪θ + t • u, id x⟫ = exp (t * ⟪u, x⟫) * exp ⟪θ, id x⟫ := by
    rw [inner_add_left, real_inner_smul_left, exp_add, mul_comm, id_eq]
  have hle : ∀ᵐ x ∂ν, exp ⟪θ + t • u, id x⟫ ≤ exp (t * ⟪u, x₀⟫) * exp ⟪θ, id x⟫ := by
    filter_upwards [hu] with x hx
    rw [hg]
    gcongr
  have hi : Integrable (fun x ↦ exp ⟪θ + t • u, id x⟫) ν :=
    (hθ.const_mul _).mono'
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ ι ↦ exp ⟪θ + t • u, id x⟫
        ).aestronglyMeasurable
      (by filter_upwards [hle] with x hx; rwa [Real.norm_of_nonneg (exp_pos _).le])
  refine ⟨hi, ?_⟩
  have hlog := log_le_log (integral_exp_pos hi) (integral_mono_ae hi (hθ.const_mul _) hle)
  rw [integral_const_mul, log_mul (exp_pos _).ne' (integral_exp_pos hθ).ne', log_exp] at hlog
  rw [logPartition_def, logPartition_def]
  linarith

/-- A nonnegative function bounded below by a positive constant `c` on the half-cylinder obtained by
translating an open ball along a nonzero ray `u` has infinite Lebesgue integral on any superset of
that half-cylinder. -/
private theorem lintegral_eq_top_of_forall_add_smul_ge {g : EuclideanSpace ℝ ι → ℝ≥0∞}
    {Θ : Set (EuclideanSpace ℝ ι)} (θ₀ : EuclideanSpace ℝ ι) {u : EuclideanSpace ℝ ι}
    (hu : u ≠ 0) {r : ℝ} (hr : 0 < r) (c : ℝ≥0∞) (hc : 0 < c)
    (hray : ∀ θ ∈ Metric.ball θ₀ r, ∀ t : ℝ, 0 ≤ t → θ + t • u ∈ Θ ∧ c ≤ g (θ + t • u)) :
    ∫⁻ θ in Θ, g θ = ∞ := by
  set s : ℝ := 2 * r / ‖u‖
  have hs : 0 < s := div_pos (by positivity) (norm_pos_iff.mpr hu)
  set v : EuclideanSpace ℝ ι := s • u
  have hv : ‖v‖ / 2 = r := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]
    ring
  set B : ℕ → Set (EuclideanSpace ℝ ι) := fun k ↦ Metric.ball (θ₀ + (k : ℝ) • v) r
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    simpa only [B, hv] using TauCeti.pairwise_disjoint_ball_add_natCast_smul θ₀ v
  have hB (k : ℕ) (y : EuclideanSpace ℝ ι) (hy : y ∈ B k) : y ∈ Θ ∧ c ≤ g y := by
    have hθ : y - (k : ℝ) • v ∈ Metric.ball θ₀ r := by
      simpa [B, Metric.mem_ball, dist_eq_norm, sub_sub, add_comm] using hy
    have heq : y - (k : ℝ) • v + ((k : ℝ) * s) • u = y := by
      rw [mul_smul, sub_add_cancel]
    simpa [heq] using hray _ hθ ((k : ℝ) * s) (by positivity)
  have htop : ∞ ≤ ∫⁻ θ in Θ, g θ := calc
    ∞ = ∑' _k : ℕ, c * volume (Metric.ball θ₀ r) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero
            (ENNReal.mul_pos hc.ne' (Metric.measure_ball_pos volume θ₀ hr).ne').ne').symm
    _ = ∑' k : ℕ, ∫⁻ _θ in B k, c := by
          congr 1 with k
          rw [setLIntegral_const, Measure.addHaar_ball_center volume (θ₀ + (k : ℝ) • v) r,
            Measure.addHaar_ball_center volume θ₀ r]
    _ ≤ ∑' k : ℕ, ∫⁻ θ in B k, g θ := tsum_le_tsum fun k ↦
          setLIntegral_mono_ae' measurableSet_ball
            (ae_of_all _ fun y hy ↦ (hB k y hy).right)
    _ = ∫⁻ θ in ⋃ k, B k, g θ :=
          (lintegral_iUnion (fun _ ↦ measurableSet_ball) hdisj g).symm
    _ ≤ ∫⁻ θ in Θ, g θ := lintegral_mono_set (iUnion_subset fun k y hy ↦ (hB k y hy).left)
  exact top_unique htop

/-- **Necessity for properness.** If `ν ≠ 0`, the interior of the natural parameter space is
nonempty, `0 ≤ n₀`, and `x₀` lies outside the interior of the convex hull of the support of `ν`,
then the conjugate measure has infinite total mass. -/
theorem conjugatePriorMeasure_eq_top_of_notMem {ν : Measure (EuclideanSpace ℝ ι)} (hne : ν ≠ 0)
    (hΘ : (interior (naturalParameterSpace ν id)).Nonempty) {n₀ : ℝ} (hn₀ : 0 ≤ n₀)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∉ interior (convexHull ℝ ν.support)) :
    conjugatePriorMeasure ν n₀ x₀ univ = ∞ := by
  have : NeZero ν := ⟨hne⟩
  obtain ⟨u, hu0, hu⟩ := (convex_convexHull ℝ _).exists_ne_zero_forall_closure_inner_sub_nonpos
    ((Measure.nonempty_support hne).mono (subset_convexHull ℝ _)) hx₀
  have hae : ∀ᵐ x ∂ν, ⟪u, x⟫ ≤ ⟪u, x₀⟫ := by
    filter_upwards [Measure.support_mem_ae (μ := ν)] with x hx
    have h := hu x (subset_closure (subset_convexHull ℝ _ hx))
    rwa [inner_sub_left, sub_nonpos, real_inner_comm u x, real_inner_comm u x₀] at h
  obtain ⟨θ₀, hθ₀⟩ := hΘ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior θ₀ hθ₀
  have hKsub : Metric.closedBall θ₀ (r / 2) ⊆ interior (naturalParameterSpace ν id) :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hcont : ContinuousOn (fun θ ↦ exp (n₀ * ⟪x₀, θ⟫ - n₀ * logPartition ν id θ))
      (Metric.closedBall θ₀ (r / 2)) := by
    have hM := (convexOn_logPartition ν id).continuousOn_interior.mono hKsub
    fun_prop
  obtain ⟨θ₁, -, hmin⟩ := (isCompact_closedBall θ₀ (r / 2)).exists_isMinOn
    (Metric.nonempty_closedBall.mpr (half_pos hr).le) hcont
  rw [conjugatePriorMeasure_apply, univ_inter]
  refine lintegral_eq_top_of_forall_add_smul_ge θ₀ hu0 (half_pos hr)
    (ENNReal.ofReal (exp (n₀ * ⟪x₀, θ₁⟫ - n₀ * logPartition ν id θ₁)))
    (ENNReal.ofReal_pos.mpr (exp_pos _)) fun θ hθ t ht ↦ ?_
  have hθK : θ ∈ Metric.closedBall θ₀ (r / 2) := Metric.ball_subset_closedBall hθ
  obtain ⟨hmem, hM⟩ := add_smul_mem_and_logPartition_le hae (interior_subset (hKsub hθK)) ht
  refine ⟨hmem, ENNReal.ofReal_le_ofReal ((hmin hθK).trans (exp_le_exp.mpr ?_))⟩
  rw [inner_add_right, real_inner_smul_right, real_inner_comm u x₀]
  nlinarith

/-- **Properness of conjugate priors** (Diaconis–Ylvisaker, Theorem 1). For a nonzero reference
measure `ν` whose natural parameter space has nonempty interior and for `0 < n₀`, the conjugate
measure has finite total mass if and only if `x₀` lies in the interior of the convex hull of the
support of `ν`. Neither openness of the natural parameter space nor nonemptiness of that interior
is required. -/
theorem conjugatePriorMeasure_lt_top_iff {ν : Measure (EuclideanSpace ℝ ι)} (hne : ν ≠ 0)
    (hΘ : (interior (naturalParameterSpace ν id)).Nonempty) {n₀ : ℝ} (hn₀ : 0 < n₀)
    (x₀ : EuclideanSpace ℝ ι) :
    conjugatePriorMeasure ν n₀ x₀ univ < ∞ ↔ x₀ ∈ interior (convexHull ℝ ν.support) := by
  refine ⟨fun hlt ↦ ?_, conjugatePriorMeasure_lt_top hn₀⟩
  by_contra hx₀
  exact hlt.ne (conjugatePriorMeasure_eq_top_of_notMem hne hΘ hn₀.le hx₀)

end Properness

section Examples

/-- Sharpness of `ν ≠ 0`: in dimension zero (`ι = Empty`) with `ν = 0`, the natural parameter
space is `univ` (open and nonempty) and `n₀ = 1 > 0`, yet the conjugate measure is finite (`= 1`)
while `interior (convexHull ℝ ν.support) = ∅`. -/
example :
    let ν : Measure (EuclideanSpace ℝ Empty) := 0
    (interior (naturalParameterSpace ν id)).Nonempty ∧
      conjugatePriorMeasure ν 1 0 univ < ∞ ∧
      (0 : EuclideanSpace ℝ Empty) ∉ interior (convexHull ℝ ν.support) := by
  have hΘ : naturalParameterSpace (0 : Measure (EuclideanSpace ℝ Empty)) id = univ := by
    ext θ; simp [mem_naturalParameterSpace]
  refine ⟨?_, ?_, by simp⟩
  · rw [hΘ, interior_univ]
    exact ⟨0, mem_univ _⟩
  · rw [conjugatePriorMeasure_apply, hΘ, inter_univ, Measure.restrict_univ,
      volume_euclideanSpace_eq_dirac]
    simp [logPartition_zero_measure]

/-- Sharpness of `(interior (naturalParameterSpace ν id)).Nonempty`: for Lebesgue measure carried
by the horizontal axis in `ℝ²`, `ν ≠ 0` and `0 ∉ interior (convexHull ℝ ν.support)`, yet the
natural parameter space is empty so the conjugate measure is `0 < ∞`. -/
example :
    let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, 0]
    let ν : Measure (EuclideanSpace ℝ (Fin 2)) := (volume : Measure ℝ).map f
    ν ≠ 0 ∧ conjugatePriorMeasure ν 1 0 univ < ∞ ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ interior (convexHull ℝ ν.support) := by
  intro f ν
  have hf : Measurable f := (by fun_prop : Continuous f).measurable
  have hΘ : naturalParameterSpace ν id = ∅ := by
    rw [naturalParameterSpace_map hf.aemeasurable]
    refine eq_empty_of_forall_notMem fun θ hθ ↦ ?_
    have hint : Integrable (fun t : ℝ ↦ exp ⟪θ, f t⟫) volume := mem_naturalParameterSpace.mp hθ
    have hconv : ConvexOn ℝ univ fun t : ℝ ↦ ⟪θ, f t⟫ :=
      ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
        simp only [f, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]; linarith⟩
    exact hint.lintegral_lt_top.ne (hconv.lintegral_exp_eq_top volume)
  refine ⟨(Measure.map_ne_zero_iff hf.aemeasurable).mpr (NeZero.ne volume),
    by rw [conjugatePriorMeasure_apply, hΘ, inter_empty]; simp, fun h0 ↦ ?_⟩
  let s : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}
  have hs_closed : IsClosed s := isClosed_eq (by fun_prop) continuous_const
  have hsupp : ν.support ⊆ s := Measure.support_subset_of_isClosed hs_closed <|
    (mem_ae_map_iff hf.aemeasurable hs_closed.measurableSet).mpr <|
      ae_of_all _ fun t ↦ by simp [s, f]
  have hsub : convexHull ℝ ν.support ⊆ s := convexHull_min hsupp fun x hx y hy a b _ _ _ ↦ by
    have hx' : x 1 = 0 := hx
    have hy' : y 1 = 0 := hy
    have hxy : (a • x + b • y) 1 = 0 := by simp [hx', hy']
    exact hxy
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  have hy : (ε / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ Metric.ball 0 ε := by
    simp [Metric.mem_ball, norm_smul, abs_of_pos hε, half_lt_self hε]
  linarith [show ε / 2 = 0 by simpa [s] using hsub (interior_subset (hball hy))]

/-- Interior of the convex hull of the two-point Bernoulli support `{0, e}` in dimension one. -/
private theorem mem_interior_convexHull_support_bernoulli_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ interior (convexHull ℝ
        (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)) +
          Measure.dirac (WithLp.toLp 2 fun _ ↦ (1 : ℝ))).support) ↔
      x 0 ∈ Ioo (0 : ℝ) 1 := by
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let φ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)
  have hsupp :
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)) + Measure.dirac e).support = {0, e} := by
    simp [Measure.support_add, Measure.support_dirac, pair_comm]
  have hconv : φ '' convexHull ℝ ({0, e} : Set (EuclideanSpace ℝ (Fin 1))) = Icc 0 1 := by
    have h1 := LinearMap.image_convexHull φ.toLinearMap ({0, e} : Set (EuclideanSpace ℝ (Fin 1)))
    simpa [image_pair, convexHull_pair, segment_eq_Icc zero_le_one, e, φ] using h1
  have hint :
      φ '' interior (convexHull ℝ ({0, e} : Set (EuclideanSpace ℝ (Fin 1)))) = Ioo 0 1 := by
    simpa only [ContinuousLinearEquiv.coe_toHomeomorph, interior_Icc] using
      (φ.toHomeomorph.image_interior _).trans (congrArg interior hconv)
  rw [hsupp, ← φ.injective.mem_set_image, hint]
  rfl

/-- Bernoulli interior check and sharpness of `0 < n₀` (`ν = δ₀ + δ₁` in dimension one):
at `x₀ = 1 / 2 ∈ interior (convexHull ℝ ν.support)`, the conjugate measure is finite for `n₀ = 1`
but infinite for `n₀ = 0`. -/
example :
    let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0 + Measure.dirac e
    conjugatePriorMeasure ν 1 ((1 / 2 : ℝ) • e) univ < ∞ ∧
      conjugatePriorMeasure ν 0 ((1 / 2 : ℝ) • e) univ = ∞ := by
  intro e ν
  have hΘ : naturalParameterSpace ν id = univ := by
    ext θ; simp [ν, mem_naturalParameterSpace, integrable_add_measure, integrable_dirac]
  have hhalf : (1 / 2 : ℝ) • e ∈ interior (convexHull ℝ ν.support) :=
    (mem_interior_convexHull_support_bernoulli_iff _).mpr (by simp [e]; norm_num)
  refine ⟨conjugatePriorMeasure_lt_top one_pos hhalf, ?_⟩
  rw [conjugatePriorMeasure_apply, hΘ, inter_univ, Measure.restrict_univ]
  simp

/-- Bernoulli boundary check (`ν = δ₀ + δ₁` in dimension one): at the boundary point `x₀ = 1`,
`x₀ ∉ interior (convexHull ℝ ν.support)` and the conjugate measure has infinite total mass. -/
example :
    let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0 + Measure.dirac e
    e ∉ interior (convexHull ℝ ν.support) ∧ conjugatePriorMeasure ν 1 e univ = ∞ := by
  intro e ν
  have hne : ν ≠ 0 := Measure.measure_univ_pos.mp (by simp [ν])
  have hΘint : (interior (naturalParameterSpace ν id)).Nonempty := by
    have hΘ : naturalParameterSpace ν id = univ := by
      ext θ; simp [ν, mem_naturalParameterSpace, integrable_add_measure, integrable_dirac]
    rw [hΘ, interior_univ]; exact ⟨0, mem_univ _⟩
  have henot : e ∉ interior (convexHull ℝ ν.support) := by
    simp [ν, mem_interior_convexHull_support_bernoulli_iff, e]
  exact ⟨henot, conjugatePriorMeasure_eq_top_of_notMem hne hΘint zero_le_one henot⟩

end Examples

end TauCeti
