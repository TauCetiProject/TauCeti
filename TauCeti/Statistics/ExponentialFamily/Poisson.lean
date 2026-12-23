/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Statistics.ExponentialFamily.MaximumLikelihood
public import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Tilted

/-!
# The Poisson natural exponential family

With Poisson reference rate `r > 0`, the natural parameter is the log rate relative to
`r`. In particular, taking `r = 1` gives the usual log-rate parametrization. The mean map
has range the open positive half-line, which is also the interior of the convex hull of
the support. Thus a zero count, despite having positive mass, admits no finite maximizer.

We use the Poisson tilt formula `TauCeti.Probability.poissonMeasure_tilted_mul` and the
likelihood equation for exponential families (Brown, *Fundamentals of Statistical
Exponential Families*, Theorem 5.5).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace TauCeti

open Probability

variable {r : ℝ≥0} {η t : ℝ}

/-- The real Poisson family is minimal exactly when the reference rate is positive. -/
@[simp] theorem isMinimalExponentialFamily_map_cast_poissonMeasure_iff :
    IsMinimalExponentialFamily Po(ℝ, r) id ↔ 0 < r := by
  rw [isMinimalExponentialFamily_iff]
  constructor
  · intro h
    by_contra! hr
    have hr0 := nonpos_iff_eq_zero.mp hr
    exact h 1 one_ne_zero 0 (by simp [hr0, poissonMeasure_zero])
  · intro hr u hu c hc
    rw [ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) measurable_const),
      ae_iff_of_countable] at hc
    have h (n : ℕ) := hc n ((poissonMeasure_singleton_ne_zero_iff r n).2 (.inl hr.ne'))
    have h01 := (h 1).trans (h 0).symm
    exact hu (by simpa using h01)

/-- All real parameters are admissible, so the Poisson family is regular. -/
@[simp] theorem naturalParameterSpace_map_cast_poissonMeasure (r : ℝ≥0) :
    naturalParameterSpace Po(ℝ, r) id = univ :=
  (naturalParameterSpace_eq_integrableExpSet _).trans
    (integrableExpSet_id_map_cast_poissonMeasure r)

/-- The log partition function of a real Poisson law of rate `r` is `η ↦ r * (exp η - 1)`. -/
@[simp] theorem logPartition_map_cast_poissonMeasure (r : ℝ≥0) :
    logPartition Po(ℝ, r) id = fun η ↦ (r : ℝ) * (exp η - 1) :=
  (logPartition_eq_cgf _).trans (cgf_id_map_cast_poissonMeasure r)

/-- Tilting a real Poisson count by `η` multiplies its rate by `exp η`. -/
@[simp] theorem exponentialFamilyMeasure_map_cast_poissonMeasure (r : ℝ≥0) (η : ℝ) :
    exponentialFamilyMeasure Po(ℝ, r) id η = Po(ℝ, r * (exp η).toNNReal) := by
  rw [← map_exponentialFamilyMeasure (by fun_prop)]
  simp [exponentialFamilyMeasure_def, mul_comm _ η, poissonMeasure_tilted_mul]

/-- The mean map for a Poisson reference law of rate `r`. -/
theorem integral_exponentialFamilyMeasure_map_cast_poissonMeasure (r : ℝ≥0) (η : ℝ) :
    ∫ x, x ∂exponentialFamilyMeasure Po(ℝ, r) id η = r * exp η := by
  rw [exponentialFamilyMeasure_map_cast_poissonMeasure, integral_id_map_cast_poissonMeasure]
  simp [exp_nonneg]

/-- A positive count has a unique maximizing parameter, the log of its ratio to the
reference rate. Nonpositive observations admit no maximizer. -/
theorem isMaxOn_logLikelihood_map_cast_poissonMeasure_iff (hr : 0 < r) :
    IsMaxOn (fun ζ ↦ ζ * t - logPartition Po(ℝ, r) id ζ) univ η ↔
      0 < t ∧ η = log (t / r) := by
  have hN := naturalParameterSpace_map_cast_poissonMeasure r
  have he := isMaxOn_logLikelihood_iff_integral_exponentialFamilyMeasure_eq
    (ν := Po(ℝ, r)) (T := id) (η := η) (t := t) (by simp [hN])
  simp only [hN, id_eq, mul_comm t, RCLike.inner_apply, conj_trivial,
    integral_exponentialFamilyMeasure_map_cast_poissonMeasure] at he
  rw [he]
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  constructor
  · rintro rfl
    exact ⟨mul_pos hr' (exp_pos _), by rw [mul_div_cancel_left₀ _ hr'.ne', log_exp]⟩
  · rintro ⟨ht, rfl⟩
    rw [exp_log (by positivity), mul_div_cancel₀ _ hr'.ne']

/-- The interior of the convex hull of the support of a positive-rate real Poisson law
is the open positive half-line. -/
theorem interior_convexHull_support_map_cast_poissonMeasure (hr : 0 < r) :
    interior (convexHull ℝ Po(ℝ, r).support) = Ioi 0 := by
  have hN := naturalParameterSpace_map_cast_poissonMeasure r
  ext x
  rw [← exists_isMaxOn_logLikelihood_iff_mem_interior_convexHull_support _
    (NeZero.ne _) (isMinimalExponentialFamily_map_cast_poissonMeasure_iff.mpr hr)
    (by rw [hN]; exact univ_nonempty), hN]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm x,
    isMaxOn_logLikelihood_map_cast_poissonMeasure_iff hr]
  simp

end TauCeti
