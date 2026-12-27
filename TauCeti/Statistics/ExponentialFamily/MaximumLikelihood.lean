/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Order.Filter.Extr
public import TauCeti.Statistics.ExponentialFamily.LogPartition

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Convex.Separation
import TauCeti.Analysis.Convex.Strong
import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity

/-!
# Maximum likelihood in natural exponential families

Let `ν` be a measure on a finite-dimensional real inner product space `E` and consider the
natural exponential family with base measure `ν` and statistic the identity. The log likelihood of
an observation `t : E` is `η ↦ ⟪η, t⟫ - logPartition ν id η` on the natural parameter space `N`.

For a nonzero minimal family with nonempty `N`, the log likelihood attains its maximum on `N` if
and only if `t` lies in the interior of the convex hull of the support of `ν`; openness of `N` is
not needed. For the existence, the shifted partition function `η ↦ ∫⁻ exp ⟪η, x - t⟫ dν` is lower
semicontinuous by Fatou's lemma, grows at least exponentially in `‖η‖` (finitely many points of
the support surround `t`) and is finite exactly on `N`, so it attains its minimum. For the
converse, a point `t` outside the interior is separated from the convex hull by a nonzero `u`
with `⟪u, x - t⟫ ≤ 0` on the support; moving a maximizer `η` to `η + u` strictly increases the
likelihood unless `ν` lives on the hyperplane `⟪u, x - t⟫ = 0`, which minimality excludes.

For an arbitrary statistic `T`, a maximizer in the interior of `N` solves the likelihood equation:
the mean of `T` under the fitted law is `t`. Conversely, by the gradient inequality for the convex
log partition function, an interior parameter whose mean is `t` maximizes the log likelihood of
`t`. In a minimal family the maximizer is unique, by
strict midpoint convexity of the log partition function.

## Main results

* `TauCeti.exists_isMaxOn_logLikelihood_iff_mem_interior_convexHull_support`: the log likelihood
  of `t` attains its maximum on `N` if and only if `t ∈ interior (convexHull ℝ ν.support)`.
* `TauCeti.exists_isMaxOn_logLikelihood_of_mem_interior_convexHull_support` and
  `TauCeti.mem_interior_convexHull_support_of_isMaxOn_logLikelihood`: the two directions.
* `MeasureTheory.Measure.exists_mul_exp_mul_norm_le_lintegral_exp_inner_sub` and
  `MeasureTheory.Measure.exists_mul_exp_mul_norm_le_lintegral_exp_inner_sub_of_aemeasurable`:
  the coercivity estimate for the shifted partition function.
* `TauCeti.lintegral_exp_inner_sub`: the shifted partition function identity on the natural
  parameter space.
* `TauCeti.integral_exponentialFamilyMeasure_eq_of_isMaxOn`: the likelihood equation at an
  interior maximizer.
* `TauCeti.isMaxOn_logLikelihood_iff_integral_exponentialFamilyMeasure_eq`: an interior parameter
  maximizes the log likelihood of `t` if and only if its mean is `t`.
* `TauCeti.IsMinimalExponentialFamily.eq_of_isMaxOn`: uniqueness of the maximizer.

## References

* L. D. Brown, *Fundamentals of Statistical Exponential Families* (1986), Theorems 3.6 and 5.5,
  and Theorem 1.13 for the strict convexity.

The proofs are adapted from `CKSD/Inference/ExponentialFamilyMLE.lean` in the lean-CKSD project,
https://github.com/bjbraams/lean-CKSD.
-/

public section

noncomputable section

open MeasureTheory Set Filter Real
open scoped ENNReal RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Coercivity of the shifted partition function** without assuming open sets are measurable:
if `t` lies in the interior of the convex hull of the support of a measure `ν` on a
finite-dimensional real inner product space, then `∫⁻ exp ⟪η, x - t⟫ dν` grows at least like
`m * exp (ρ * ‖η‖)` for some `ρ > 0` and `m > 0`, for every `η` with `ν`-almost everywhere
measurable inner product `x ↦ ⟪η, x⟫`. -/
theorem MeasureTheory.Measure.exists_mul_exp_mul_norm_le_lintegral_exp_inner_sub_of_aemeasurable
    [FiniteDimensional ℝ E] [MeasurableSpace E] (ν : Measure E) {t : E}
    (ht : t ∈ interior (convexHull ℝ ν.support)) :
    ∃ ρ > 0, ∃ m : ℝ≥0∞, 0 < m ∧ ∀ η : E, AEMeasurable (fun x ↦ ⟪η, x⟫) ν →
      m * ENNReal.ofReal (exp (ρ * ‖η‖)) ≤ ∫⁻ x, ENNReal.ofReal (exp ⟪η, x - t⟫) ∂ν := by
  obtain ⟨F, hF, κ, hκ, hdir⟩ := TauCeti.exists_finset_subset_forall_exists_mul_norm_le_inner_sub ht
  refine ⟨κ / 2, half_pos hκ, F.inf fun y ↦ ν (Metric.ball y (κ / 2)), ?_, fun η hη ↦ ?_⟩
  · rw [Finset.lt_inf_iff ENNReal.zero_lt_top]
    exact fun y hy ↦ (Measure.mem_support_iff_forall y).mp (hF hy) _
      (Metric.ball_mem_nhds y (half_pos hκ))
  obtain ⟨y, hy, hyη⟩ := hdir η
  set H : Set E := {x | κ / 2 * ‖η‖ ≤ ⟪η, x - t⟫}
  have hH : NullMeasurableSet H ν := by
    have hsub : AEMeasurable (fun x ↦ ⟪η, x - t⟫) ν := by
      simpa only [inner_sub_right] using hη.sub_const ⟪η, t⟫
    exact hsub.nullMeasurable measurableSet_Ici
  have hballH : Metric.ball y (κ / 2) ⊆ H := fun x hx ↦ by
    have h1 : ⟪η, x - t⟫ = ⟪η, y - t⟫ + ⟪η, x - y⟫ := by
      rw [← inner_add_right, sub_add_sub_cancel']
    have hxy : ‖x - y‖ < κ / 2 := by rwa [← dist_eq_norm, ← Metric.mem_ball]
    have h2 := neg_abs_le ⟪η, x - y⟫
    have h3 := abs_real_inner_le_norm η (x - y)
    have h4 := mul_le_mul_of_nonneg_left hxy.le (norm_nonneg η)
    have hle : κ / 2 * ‖η‖ ≤ ⟪η, x - t⟫ := by nlinarith
    exact hle
  rw [mul_comm]
  calc ENNReal.ofReal (exp (κ / 2 * ‖η‖)) * F.inf (fun y ↦ ν (Metric.ball y (κ / 2)))
      ≤ ENNReal.ofReal (exp (κ / 2 * ‖η‖)) * ν (Metric.ball y (κ / 2)) := by
        gcongr; exact Finset.inf_le hy
    _ ≤ ENNReal.ofReal (exp (κ / 2 * ‖η‖)) * ν H := by gcongr
    _ = ∫⁻ x, H.indicator (fun _ ↦ ENNReal.ofReal (exp (κ / 2 * ‖η‖))) x ∂ν :=
        (lintegral_indicator_const₀ hH _).symm
    _ ≤ _ := lintegral_mono fun x ↦ by
        by_cases hx : x ∈ H
        · rw [indicator_of_mem hx]; exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 hx)
        · rw [indicator_of_notMem hx]; exact zero_le

/-- **Coercivity of the shifted partition function.** If `t` lies in the interior of the convex
hull of the support of a measure `ν` on a finite-dimensional real inner product space, then
`∫⁻ exp ⟪η, x - t⟫ dν` grows at least like `m * exp (ρ * ‖η‖)` for some `ρ > 0` and `m > 0`. -/
theorem MeasureTheory.Measure.exists_mul_exp_mul_norm_le_lintegral_exp_inner_sub
    [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] (ν : Measure E) {t : E}
    (ht : t ∈ interior (convexHull ℝ ν.support)) :
    ∃ ρ > 0, ∃ m : ℝ≥0∞, 0 < m ∧ ∀ η : E,
      m * ENNReal.ofReal (exp (ρ * ‖η‖)) ≤ ∫⁻ x, ENNReal.ofReal (exp ⟪η, x - t⟫) ∂ν :=
  have ⟨ρ, hρ, m, hm, h⟩ :=
    ν.exists_mul_exp_mul_norm_le_lintegral_exp_inner_sub_of_aemeasurable ht
  ⟨ρ, hρ, m, hm, fun η ↦ h η (by fun_prop : Continuous fun x ↦ ⟪η, x⟫).aemeasurable⟩

namespace TauCeti

/-- On the natural parameter space of a nonzero measure, the shifted partition function
`∫⁻ exp ⟪ζ, T x - t⟫ dν` is the exponential of minus the log likelihood
`⟪ζ, t⟫ - logPartition ν T ζ`. -/
theorem lintegral_exp_inner_sub {X : Type*} [MeasurableSpace X] {ν : Measure X} [NeZero ν]
    {T : X → E} {t ζ : E} (hζ : ζ ∈ naturalParameterSpace ν T) :
    ∫⁻ x, ENNReal.ofReal (exp ⟪ζ, T x - t⟫) ∂ν =
      ENNReal.ofReal (exp (-(⟪ζ, t⟫ - logPartition ν T ζ))) := by
  rw [mem_naturalParameterSpace] at hζ
  have hexp (x : X) : exp ⟪ζ, T x - t⟫ = exp (-⟪ζ, t⟫) * exp ⟪ζ, T x⟫ := by
    rw [inner_sub_right, ← exp_add, neg_add_eq_sub]
  simp_rw [hexp]
  rw [← ofReal_integral_eq_lintegral_ofReal (hζ.const_mul _) (ae_of_all _ fun _ ↦ by positivity),
    integral_const_mul, logPartition_def, neg_sub, sub_eq_neg_add, exp_add,
    exp_log (integral_exp_pos hζ)]

section Identity

variable [MeasurableSpace E] [OpensMeasurableSpace E] {ν : Measure E} {t : E}

/-- A parameter at which the shifted partition function `∫⁻ exp ⟪ζ, x - t⟫ dν` is finite is a
natural parameter. -/
private theorem mem_naturalParameterSpace_of_lintegral_ne_top {ζ : E}
    (hζ : ∫⁻ x, ENNReal.ofReal (exp ⟪ζ, x - t⟫) ∂ν ≠ ⊤) : ζ ∈ naturalParameterSpace ν id := by
  have hi : Integrable (fun x ↦ exp ⟪ζ, x - t⟫) ν :=
    ⟨(by fun_prop : Continuous _).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (exp_pos _).le)]
      exact hζ.lt_top⟩
  refine mem_naturalParameterSpace.2 <| (hi.const_mul (exp ⟪ζ, t⟫)).congr (ae_of_all _ fun x ↦ ?_)
  simp only [id_eq, ← exp_add, inner_sub_right, add_sub_cancel]

variable [FiniteDimensional ℝ E]

/-- **Existence of the maximum likelihood estimator.** If `t` lies in the interior of the convex
hull of the support of `ν` and the natural parameter space `N` is nonempty, then the log
likelihood `ζ ↦ ⟪ζ, t⟫ - logPartition ν id ζ` attains its maximum on `N`. -/
theorem exists_isMaxOn_logLikelihood_of_mem_interior_convexHull_support
    (hNne : (naturalParameterSpace ν id).Nonempty)
    (ht : t ∈ interior (convexHull ℝ ν.support)) :
    ∃ η ∈ naturalParameterSpace ν id,
      IsMaxOn (fun ζ ↦ ⟪ζ, t⟫ - logPartition ν id ζ) (naturalParameterSpace ν id) η := by
  have : NeZero ν := ⟨fun h0 ↦ by simp [h0] at ht⟩
  set Φ : E → ℝ≥0∞ := fun ζ ↦ ∫⁻ x, ENNReal.ofReal (exp ⟪ζ, x - t⟫) ∂ν
  -- `Φ` is lower semicontinuous, by Fatou's lemma
  have hlsc : LowerSemicontinuous Φ := by
    intro η
    exact lowerSemicontinuousAt_lintegral
      (fun ζ ↦ (ENNReal.continuous_ofReal.comp (by fun_prop)).aemeasurable)
      (ae_of_all _ fun x ↦
        (ENNReal.continuous_ofReal.comp (by fun_prop)).lowerSemicontinuous.lowerSemicontinuousAt η)
  -- `Φ` has a compact sublevel set at a natural parameter `η₀`
  obtain ⟨ρ, hρ, m, hm, hcoer⟩ := ν.exists_mul_exp_mul_norm_le_lintegral_exp_inner_sub ht
  obtain ⟨η₀, hη₀⟩ := hNne
  have hΦ₀ : Φ η₀ ≠ ⊤ := (lintegral_exp_inner_sub hη₀).trans_ne ENNReal.ofReal_ne_top
  have hKc : IsCompact {η | Φ η ≤ Φ η₀} := by
    refine Metric.isCompact_of_isClosed_isBounded (hlsc.isClosed_preimage _) ?_
    have hm' : min m 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hm'0 : 0 < (min m 1).toReal := ENNReal.toReal_pos (lt_min hm one_pos).ne' hm'
    refine (Metric.isBounded_closedBall (x := (0 : E))
      (r := (Φ η₀).toReal / ((min m 1).toReal * ρ))).subset fun η hη ↦ ?_
    rw [mem_closedBall_zero_iff, le_div_iff₀ (by positivity)]
    have h1 : ENNReal.ofReal ((min m 1).toReal * exp (ρ * ‖η‖)) ≤ Φ η₀ := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hm']
      exact (mul_le_mul_left (min_le_left _ _) _).trans ((hcoer η).trans hη)
    rw [ENNReal.ofReal_le_iff_le_toReal hΦ₀] at h1
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (ρ * ‖η‖)) hm'0.le]
  -- a minimizer of `Φ` on the sublevel set maximizes the likelihood
  obtain ⟨η, hηK, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨η₀, le_refl (Φ η₀)⟩ hKc
    (hlsc.lowerSemicontinuousOn _)
  have hηN := mem_naturalParameterSpace_of_lintegral_ne_top (ne_top_of_le_ne_top hΦ₀ hηK)
  refine ⟨η, hηN, fun ζ hζ ↦ ?_⟩
  have hle : Φ η ≤ Φ ζ := by
    by_cases hζK : Φ ζ ≤ Φ η₀
    · exact hmin hζK
    · exact hηK.trans (not_le.1 hζK).le
  have e1 : Φ η = _ := lintegral_exp_inner_sub hηN
  have e2 : Φ ζ = _ := lintegral_exp_inner_sub hζ
  rw [e1, e2, ENNReal.ofReal_le_ofReal_iff (exp_pos _).le, exp_le_exp] at hle
  exact neg_le_neg_iff.1 hle

/-- **No maximum off the interior.** In a nonzero minimal family, if the log likelihood
`ζ ↦ ⟪ζ, t⟫ - logPartition ν id ζ` attains its maximum on the natural parameter space `N`, then
`t` lies in the interior of the convex hull of the support of `ν`. -/
theorem mem_interior_convexHull_support_of_isMaxOn_logLikelihood (hne : ν ≠ 0)
    (hminimal : IsMinimalExponentialFamily ν id) {η : E} (hη : η ∈ naturalParameterSpace ν id)
    (hmax : IsMaxOn (fun ζ ↦ ⟪ζ, t⟫ - logPartition ν id ζ) (naturalParameterSpace ν id) η) :
    t ∈ interior (convexHull ℝ ν.support) := by
  have : NeZero ν := ⟨hne⟩
  by_contra ht
  obtain ⟨u, hu0, hu⟩ := (convex_convexHull ℝ _).exists_ne_zero_forall_closure_inner_sub_nonpos
    ((Measure.nonempty_support hne).mono (subset_convexHull ℝ _)) ht
  have hle : ∀ᵐ x ∂ν, ⟪u, x⟫ ≤ ⟪u, t⟫ := by
    filter_upwards [Measure.support_mem_ae (μ := ν)] with x hx
    have := hu x (subset_closure (subset_convexHull ℝ _ hx))
    rwa [inner_sub_left, sub_nonpos, real_inner_comm u x, real_inner_comm u t] at this
  have hpos : ν {x | ⟪u, x⟫ < ⟪u, t⟫} ≠ 0 := fun h0 ↦
    isMinimalExponentialFamily_iff.1 hminimal u hu0 ⟪u, t⟫ (by
      filter_upwards [hle, measure_eq_zero_iff_ae_notMem.1 h0] with x h1 h2
      exact le_antisymm h1 (not_lt.1 h2))
  rw [mem_naturalParameterSpace] at hη
  -- the weight at `η + u` is at most `exp ⟪u, t⟫` times the weight at `η`, strictly on a
  -- set of positive measure
  have hg (x : E) : exp ⟪η + u, id x⟫ = exp ⟪u, x⟫ * exp ⟪η, id x⟫ := by
    rw [inner_add_left, exp_add, mul_comm, id_eq]
  have hgle : ∀ᵐ x ∂ν, exp ⟪η + u, id x⟫ ≤ exp ⟪u, t⟫ * exp ⟪η, id x⟫ := by
    filter_upwards [hle] with x hx
    rw [hg]; gcongr
  have hgi : Integrable (fun x ↦ exp ⟪η + u, id x⟫) ν :=
    (hη.const_mul _).mono'
      (by fun_prop : Continuous fun x : E ↦ exp ⟪η + u, id x⟫).aestronglyMeasurable
      (by filter_upwards [hgle] with x hx; rwa [Real.norm_of_nonneg (exp_pos _).le])
  have hlt : ∫ x, exp ⟪η + u, id x⟫ ∂ν < ∫ x, exp ⟪u, t⟫ * exp ⟪η, id x⟫ ∂ν := by
    rw [← sub_pos, ← integral_sub (hη.const_mul _) hgi]
    refine (integral_pos_iff_support_of_nonneg_ae (by
      filter_upwards [hgle] with x hx; simpa using hx) ((hη.const_mul _).sub hgi)).2
      (pos_iff_ne_zero.2 fun h0 ↦ hpos (measure_mono_null (fun x hx ↦ ?_) h0))
    simp only [Function.mem_support, Pi.sub_apply]
    refine (sub_pos.2 ?_).ne'
    rw [hg]
    exact mul_lt_mul_of_pos_right (exp_lt_exp.2 hx) (exp_pos _)
  have key : ⟪η + u, t⟫ - logPartition ν id (η + u) ≤ ⟪η, t⟫ - logPartition ν id η :=
    hmax (mem_naturalParameterSpace.2 hgi)
  have hlog := log_lt_log (integral_exp_pos hgi) hlt
  rw [integral_const_mul, log_mul (exp_pos _).ne' (integral_exp_pos hη).ne', log_exp] at hlog
  rw [logPartition_def, logPartition_def, inner_add_left] at key
  linarith

/-- **Existence of the maximum likelihood estimator in a natural exponential family.** For a
nonzero minimal natural exponential family with base measure `ν` on a finite-dimensional real inner
product space and statistic the identity, whose natural parameter space `N` is nonempty, the log
likelihood `ζ ↦ ⟪ζ, t⟫ - logPartition ν id ζ` of an observation `t` attains its maximum on `N` if
and only if `t` lies in the interior of the convex hull of the support of `ν`. -/
theorem exists_isMaxOn_logLikelihood_iff_mem_interior_convexHull_support (ν : Measure E)
    (hne : ν ≠ 0) (hminimal : IsMinimalExponentialFamily ν id)
    (hNne : (naturalParameterSpace ν id).Nonempty) (t : E) :
    (∃ η ∈ naturalParameterSpace ν id,
        IsMaxOn (fun ζ ↦ ⟪ζ, t⟫ - logPartition ν id ζ) (naturalParameterSpace ν id) η) ↔
      t ∈ interior (convexHull ℝ ν.support) :=
  ⟨fun ⟨_, hη, hmax⟩ ↦
    mem_interior_convexHull_support_of_isMaxOn_logLikelihood hne hminimal hη hmax,
    exists_isMaxOn_logLikelihood_of_mem_interior_convexHull_support hNne⟩

end Identity

section Statistic

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {T : X → E} {t η : E}

/-- **The likelihood equation.** If the log likelihood `ζ ↦ ⟪ζ, t⟫ - logPartition ν T ζ` of an
observation `t` attains its maximum on the natural parameter space at an interior point `η`, then
the mean of the statistic `T` under the law with parameter `η` is `t`. -/
theorem integral_exponentialFamilyMeasure_eq_of_isMaxOn [FiniteDimensional ℝ E]
    (hη : η ∈ interior (naturalParameterSpace ν T))
    (hmax : IsMaxOn (fun ζ ↦ ⟪ζ, t⟫ - logPartition ν T ζ) (naturalParameterSpace ν T) η) :
    ∫ x, T x ∂exponentialFamilyMeasure ν T η = t := by
  have hA := hasFDerivAt_logPartition hη
  have h0 := (hmax.isLocalMax (mem_interior_iff_mem_nhds.1 hη)).hasFDerivAt_eq_zero
    (((innerSL ℝ t).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun ζ ↦ real_inner_comm _ _)).sub hA)
  rw [sub_eq_zero] at h0
  exact ext_inner_right ℝ fun v ↦ by simpa using (congrArg (· v) h0).symm

/-- **Maximum likelihood at an interior parameter.** An interior natural parameter `η` maximizes
the log likelihood `ζ ↦ ⟪ζ, t⟫ - logPartition ν T ζ` of an observation `t` on the natural
parameter space if and only if the mean of the statistic `T` under the law with parameter `η` is
`t`. -/
theorem isMaxOn_logLikelihood_iff_integral_exponentialFamilyMeasure_eq [FiniteDimensional ℝ E]
    (hη : η ∈ interior (naturalParameterSpace ν T)) :
    IsMaxOn (fun ζ ↦ ⟪ζ, t⟫ - logPartition ν T ζ) (naturalParameterSpace ν T) η ↔
      ∫ x, T x ∂exponentialFamilyMeasure ν T η = t := by
  refine ⟨integral_exponentialFamilyMeasure_eq_of_isMaxOn hη, ?_⟩
  rintro rfl
  refine isMaxOn_iff.2 fun ζ hζ ↦ ?_
  -- the gradient inequality for the convex log partition function at `η`
  have h := (convexOn_logPartition ν T).add_le_of_hasFDerivWithinAt (interior_subset hη) hζ
    (hasFDerivAt_logPartition hη).hasFDerivWithinAt
  simp only [innerSL_apply_apply, inner_sub_right] at h
  rw [real_inner_comm ζ, real_inner_comm η] at h
  linarith

/-- **Uniqueness of the maximum likelihood estimator.** In a minimal natural exponential family,
the log likelihood `ζ ↦ ⟪ζ, t⟫ - logPartition ν T ζ` of an observation `t` has at most one maximizer
on the natural parameter space. -/
theorem IsMinimalExponentialFamily.eq_of_isMaxOn (hmin : IsMinimalExponentialFamily ν T) {ζ : E}
    (hζ : ζ ∈ naturalParameterSpace ν T) (hη : η ∈ naturalParameterSpace ν T)
    (hζmax : IsMaxOn (fun ζ ↦ ⟪ζ, t⟫ - logPartition ν T ζ) (naturalParameterSpace ν T) ζ)
    (hηmax : IsMaxOn (fun ζ ↦ ⟪ζ, t⟫ - logPartition ν T ζ) (naturalParameterSpace ν T) η) :
    ζ = η := by
  by_contra hζη
  have h1 := hηmax ((convex_naturalParameterSpace ν T).midpoint_mem hζ hη)
  have h2 := hηmax hζ
  have h3 := hζmax hη
  have hlt := hmin.logPartition_midpoint_lt hζ hη hζη
  simp only [mem_ofPred_eq, midpoint_eq_smul_add, invOf_eq_inv,
    real_inner_smul_left, inner_add_left] at h1 h2 h3 hlt
  linarith

end Statistic

end TauCeti
