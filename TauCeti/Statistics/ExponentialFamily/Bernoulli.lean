/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Statistics.ExponentialFamily.MaximumLikelihood

import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Bernoulli.Support
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.Support
import TauCeti.Probability.Distributions.Tilted
import TauCeti.Statistics.ExponentialFamily.Pi
import TauCeti.Topology.UnitInterval.Half

/-!
# The Bernoulli and binomial natural exponential families

With a real binomial reference law `Bin(ℝ, n, p)` (and in particular the Bernoulli law
`Ber((1 : ℝ), 0, p)` at `n = 1`, or the counting reference measure `δ₀ + δ₁`), the natural
parameter space is all of `ℝ`, so the family is regular. It is minimal exactly when `0 < n` and
`p ∉ {0, 1}`. Exponential tilting shifts the log-odds by the natural parameter: for an interior
reference probability `p`, tilting by `η` gives the binomial law with success probability
`unitInterval.sigmoid (η + log (p / (1 - p)))`. For a single trial (`n = 1`), taking
`p = unitInterval.half` or the counting base measure `δ₀ + δ₁` gives the same tilted Bernoulli
laws `Ber((1 : ℝ), 0, unitInterval.sigmoid η)`, recovering the classical logit parametrization
`η = log (p / (1 - p))` with mean map `Real.sigmoid`; the counting base `δ₀ + δ₁` has log
partition function `η ↦ log (1 + exp η)`, whereas the fair Bernoulli reference
`Ber((1 : ℝ), 0, unitInterval.half)` has log partition function
`η ↦ log ((1 + exp η) / 2) = log (1 + exp η) - log 2`.

Applying the exponential-family maximum likelihood theory
(`TauCeti.isMaxOn_logLikelihood_iff_integral_exponentialFamilyMeasure_eq` and
`TauCeti.exists_isMaxOn_logLikelihood_iff_mem_interior_convexHull_support`), for `0 < n` and an
interior reference probability `p ∉ {0, 1}`, the log likelihood of an observation `t` attains its
maximum on `ℝ` if and only if `t` lies in the open interval `(0, n)` — the interior of the convex
hull of the support — with unique maximizer `log (t / (n - t)) - log (p / (1 - p))`. The same
formulas transfer to a finite sample of independent Bernoulli observations with canonical
statistic the sample sum `x ↦ ∑ i, x i`.

## Main results

* `TauCeti.isMinimalExponentialFamily_map_cast_binomial_iff`,
  `TauCeti.isMinimalExponentialFamily_bernoulliMeasure_iff`,
  `TauCeti.isMinimalExponentialFamily_dirac_zero_add_dirac_one`,
  `TauCeti.isMinimalExponentialFamily_pi_bernoulliMeasure_sum_iff`: exact minimality criteria.
* `TauCeti.naturalParameterSpace_map_cast_binomial`,
  `TauCeti.naturalParameterSpace_bernoulliMeasure`,
  `TauCeti.naturalParameterSpace_dirac_zero_add_dirac_one`,
  `TauCeti.naturalParameterSpace_pi_bernoulliMeasure`: regularity (natural parameter space `univ`).
* `TauCeti.logPartition_map_cast_binomial`, `TauCeti.logPartition_bernoulliMeasure`,
  `TauCeti.logPartition_dirac_zero_add_dirac_one`,
  `TauCeti.logPartition_pi_bernoulliMeasure_sum`: closed forms of the log partition function.
* `TauCeti.exponentialFamilyMeasure_map_cast_binomial`,
  `TauCeti.exponentialFamilyMeasure_bernoulliMeasure`,
  `TauCeti.exponentialFamilyMeasure_dirac_zero_add_dirac_one`,
  `TauCeti.exponentialFamilyMeasure_pi_bernoulliMeasure_sum`: tilting acts by shifting the
  log-odds.
* `TauCeti.integral_exponentialFamilyMeasure_map_cast_binomial`,
  `TauCeti.integral_exponentialFamilyMeasure_map_cast_binomial_eq_mul_sigmoid`,
  `TauCeti.integral_exponentialFamilyMeasure_bernoulliMeasure`,
  `TauCeti.integral_exponentialFamilyMeasure_bernoulliMeasure_eq_sigmoid`,
  `TauCeti.integral_exponentialFamilyMeasure_dirac_zero_add_dirac_one`,
  `TauCeti.integral_sum_exponentialFamilyMeasure_pi_bernoulliMeasure`,
  `TauCeti.integral_sum_exponentialFamilyMeasure_pi_bernoulliMeasure_eq_mul_sigmoid`: the mean
  maps in rational and sigmoid forms.
* `TauCeti.isMaxOn_logLikelihood_map_cast_binomial_iff`,
  `TauCeti.isMaxOn_logLikelihood_bernoulliMeasure_iff`,
  `TauCeti.isMaxOn_logLikelihood_dirac_zero_add_dirac_one_iff`,
  `TauCeti.isMaxOn_logLikelihood_pi_bernoulliMeasure_sum_iff`: existence and exact formula for the
  maximum likelihood estimator.
* `TauCeti.interior_convexHull_support_map_cast_binomial`,
  `TauCeti.interior_convexHull_support_bernoulliMeasure`,
  `TauCeti.interior_convexHull_support_dirac_zero_add_dirac_one`: for interior `p` (in the
  binomial and Bernoulli laws), the interior of the convex hull of the support is `(0, n)`
  (respectively `(0, 1)`).

## References

* L. D. Brown, *Fundamentals of Statistical Exponential Families*, IMS Lecture Notes 9 (1986),
  Example 1.2 and Theorem 5.5.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped unitInterval RealInnerProductSpace

namespace TauCeti

open Probability

/-! ### The binomial natural exponential family -/

section Binomial

/-- The real binomial family with `n` trials and reference probability `p` is minimal exactly when
`0 < n` and `p` is neither `0` nor `1`. -/
@[simp]
theorem isMinimalExponentialFamily_map_cast_binomial_iff (n : ℕ) (p : I) :
    IsMinimalExponentialFamily Bin(ℝ, n, p) id ↔ 0 < n ∧ p ≠ 0 ∧ p ≠ 1 := by
  rw [isMinimalExponentialFamily_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · by_contra! hn
      obtain rfl : n = 0 := Nat.le_zero.mp hn
      exact h 1 one_ne_zero 0 (by simp [map_cast_binomial_zero])
    · rintro rfl
      exact h 1 one_ne_zero 0 (by simp)
    · rintro rfl
      exact h 1 one_ne_zero n (by simp)
  · rintro ⟨hn, hp0, hp1⟩ u hu c hc
    rw [ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) measurable_const),
      ae_iff_of_countable] at hc
    have h0 := hc 0 ((binomial_singleton_pos_iff n 0 p).2 ⟨Nat.zero_le n, .inr rfl, .inl hp1⟩).ne'
    have h1 := hc 1 ((binomial_singleton_pos_iff n 1 p).2 ⟨hn, .inl hp0, .inl hp1⟩).ne'
    exact hu (by simpa using h1.trans h0.symm)

/-- Every statistic of a cast binomial law has full natural parameter space `univ`. -/
@[simp]
theorem naturalParameterSpace_map_cast_binomial {R E : Type*} [MeasurableSpace R]
    [AddMonoidWithOne R] [MeasurableSingletonClass R] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : R → E) (n : ℕ) (p : I) :
    naturalParameterSpace Bin(R, n, p) T = univ :=
  eq_univ_of_forall fun _ ↦ mem_naturalParameterSpace.2 (integrable_map_cast_binomial _)

/-- The log partition function of a real binomial law `Bin(ℝ, n, p)` is
`η ↦ n * log (1 - p + p * exp η)`. -/
@[simp]
theorem logPartition_map_cast_binomial (n : ℕ) (p : I) :
    logPartition Bin(ℝ, n, p) id = fun η ↦ (n : ℝ) * log (1 - p + p * exp η) := by
  funext η
  rw [logPartition_eq_cgf, cgf_id_map_cast_binomial, log_pow]

/-- Exponential tilting of a real binomial law `Bin(ℝ, n, p)` by `η` yields `Bin(ℝ, n, q)` where
`q = p * exp η / (1 - p + p * exp η)`. Includes the boundary cases `p = 0` and `p = 1`. -/
theorem exponentialFamilyMeasure_map_cast_binomial_of_eq (n : ℕ) (p : I) (η : ℝ) {q : I}
    (hq : (q : ℝ) = p * exp η / (1 - p + p * exp η)) :
    exponentialFamilyMeasure Bin(ℝ, n, p) id η = Bin(ℝ, n, q) := by
  rw [← map_exponentialFamilyMeasure (by fun_prop), exponentialFamilyMeasure_def]
  simp_rw [Real.inner_apply]
  rw [binomial_tilted_mul n p η hq]

/-- Exponential tilting of a real binomial law with interior reference probability `p` shifts its
log-odds by `η`. -/
theorem exponentialFamilyMeasure_map_cast_binomial (n : ℕ) {p : I} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (η : ℝ) :
    exponentialFamilyMeasure Bin(ℝ, n, p) id η =
      Bin(ℝ, n, unitInterval.sigmoid (η + log ((p : ℝ) / (1 - p)))) := by
  refine exponentialFamilyMeasure_map_cast_binomial_of_eq n p η ?_
  have hp0' : 0 < (p : ℝ) := unitInterval.pos_iff_ne_zero.2 hp0
  have hp1' : 0 < 1 - (p : ℝ) := sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 hp1)
  have hη : η + log ((p : ℝ) / (1 - p)) = log (exp η * ((p : ℝ) / (1 - p))) := by
    rw [log_mul (exp_pos η).ne' (div_pos hp0' hp1').ne', log_exp]
  rw [unitInterval.coe_sigmoid, hη, Real.sigmoid_log (mul_pos (exp_pos η) (div_pos hp0' hp1'))]
  field_simp

/-- Exponential tilting of the fair real binomial law `Bin(ℝ, n, 1/2)` by `η` gives the binomial
law with success probability `unitInterval.sigmoid η`. -/
@[simp]
theorem exponentialFamilyMeasure_map_cast_binomial_half (n : ℕ) (η : ℝ) :
    exponentialFamilyMeasure Bin(ℝ, n, unitInterval.half) id η =
      Bin(ℝ, n, unitInterval.sigmoid η) := by
  rw [exponentialFamilyMeasure_map_cast_binomial n unitInterval.half_ne_zero
    unitInterval.half_ne_one η]
  norm_num [unitInterval.coe_half]

/-- The mean map of the real binomial exponential family `Bin(ℝ, n, p)`, valid including the
boundary parameters `p = 0` and `p = 1`. -/
theorem integral_exponentialFamilyMeasure_map_cast_binomial (n : ℕ) (p : I) (η : ℝ) :
    ∫ x, x ∂exponentialFamilyMeasure Bin(ℝ, n, p) id η =
      n * ((p : ℝ) * exp η / (1 - p + p * exp η)) := by
  have hD : 0 < 1 - (p : ℝ) + p * exp η := by
    simpa only [mgf_id_bernoulliMeasure] using mgf_id_bernoulliMeasure_pos p η
  let q : I := ⟨(p : ℝ) * exp η / (1 - p + p * exp η),
    div_nonneg (mul_nonneg p.property.1 (exp_pos η).le) hD.le,
    (div_le_one hD).2 (by linarith [p.property.2])⟩
  rw [exponentialFamilyMeasure_map_cast_binomial_of_eq n p η (q := q) rfl]
  simpa only [id_eq, mul_comm] using integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, n, q)))

/-- For an interior reference probability `p`, the mean map of `Bin(ℝ, n, p)` is
`η ↦ n * Real.sigmoid (η + log (p / (1 - p)))`. -/
theorem integral_exponentialFamilyMeasure_map_cast_binomial_eq_mul_sigmoid (n : ℕ) {p : I}
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (η : ℝ) :
    ∫ x, x ∂exponentialFamilyMeasure Bin(ℝ, n, p) id η =
      n * Real.sigmoid (η + log ((p : ℝ) / (1 - p))) := by
  rw [exponentialFamilyMeasure_map_cast_binomial n hp0 hp1 η]
  have h := integral_of_hasLaw_binomial
    (HasLaw.id (μ := Bin(ℝ, n, unitInterval.sigmoid (η + log ((p : ℝ) / (1 - p))))))
  simpa only [id_eq, unitInterval.coe_sigmoid, mul_comm] using h

/-- For `0 < n` and interior reference probability `p`, an observation `t` has a maximizing natural
parameter for the binomial log likelihood if and only if `t ∈ (0, n)`, with unique maximizer
`log (t / (n - t)) - log (p / (1 - p))`. -/
theorem isMaxOn_logLikelihood_map_cast_binomial_iff {n : ℕ} (hn : 0 < n) {p : I}
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) {η t : ℝ} :
    IsMaxOn (fun ζ ↦ ζ * t - logPartition Bin(ℝ, n, p) id ζ) univ η ↔
      t ∈ Ioo (0 : ℝ) n ∧ η = log (t / (n - t)) - log ((p : ℝ) / (1 - p)) := by
  have hN := naturalParameterSpace_map_cast_binomial (id : ℝ → ℝ) n p
  have he := isMaxOn_logLikelihood_iff_integral_exponentialFamilyMeasure_eq
    (ν := Bin(ℝ, n, p)) (T := id) (η := η) (t := t) (by simp [hN])
  simp only [hN, id_eq, mul_comm t, RCLike.inner_apply, conj_trivial,
    integral_exponentialFamilyMeasure_map_cast_binomial_eq_mul_sigmoid n hp0 hp1] at he
  rw [he]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  constructor
  · rintro rfl
    set s := Real.sigmoid (η + log ((p : ℝ) / (1 - p)))
    refine ⟨⟨mul_pos hn' (Real.sigmoid_pos _), mul_lt_of_lt_one_right hn' (Real.sigmoid_lt_one _)⟩,
      ?_⟩
    have hratio : (n : ℝ) * s / ((n : ℝ) - (n : ℝ) * s) = s / (1 - s) := by
      rw [← mul_one_sub, mul_div_mul_left _ _ hn'.ne']
    rw [hratio, Real.log_sigmoid_div_one_sub]
    ring
  · rintro ⟨⟨ht0, htn⟩, rfl⟩
    rw [sub_add_cancel]
    have hdiv : t / ((n : ℝ) - t) = (t / n) / (1 - t / n) := by
      have hnt : (n : ℝ) - t ≠ 0 := (sub_pos.2 htn).ne'
      field_simp [hn'.ne', hnt]
    rw [hdiv, Real.sigmoid_log_div_one_sub (div_pos ht0 hn') ((div_lt_one hn').2 htn),
      mul_div_cancel₀ _ hn'.ne']

/-- For an interior reference probability `p`, the interior of the convex hull of the support of
`Bin(ℝ, n, p)` is the open interval `(0, n)` (including `n = 0`, where both sides are empty). -/
theorem interior_convexHull_support_map_cast_binomial (n : ℕ) {p : I} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    interior (convexHull ℝ Bin(ℝ, n, p).support) = Ioo (0 : ℝ) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [map_cast_binomial_zero, Measure.support_dirac]
  have hN := naturalParameterSpace_map_cast_binomial (id : ℝ → ℝ) n p
  ext x
  rw [← exists_isMaxOn_logLikelihood_iff_mem_interior_convexHull_support _
    (NeZero.ne _) ((isMinimalExponentialFamily_map_cast_binomial_iff n p).2 ⟨hn, hp0, hp1⟩)
    (by rw [hN]; exact univ_nonempty), hN]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm x,
    isMaxOn_logLikelihood_map_cast_binomial_iff hn hp0 hp1]
  simp

end Binomial

/-! ### The Bernoulli natural exponential family -/

section Bernoulli

/-- The real Bernoulli family `Ber((1 : ℝ), 0, p)` is minimal exactly when `p` is neither `0` nor
`1`. -/
@[simp]
theorem isMinimalExponentialFamily_bernoulliMeasure_iff (p : I) :
    IsMinimalExponentialFamily Ber((1 : ℝ), 0, p) id ↔ p ≠ 0 ∧ p ≠ 1 := by
  rw [← map_cast_binomial_one_eq_bernoulliMeasure, isMinimalExponentialFamily_map_cast_binomial_iff]
  simp

/-- Every statistic of a Bernoulli law on a space with measurable singletons has full natural
parameter space `univ`. -/
@[simp]
theorem naturalParameterSpace_bernoulliMeasure {X E : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : X → E) (a b : X) (p : I) :
    naturalParameterSpace Ber(a, b, p) T = univ :=
  eq_univ_of_forall fun _ ↦ mem_naturalParameterSpace.2 (integrable_bernoulliMeasure a b p _)

/-- The log partition function of `Ber((1 : ℝ), 0, p)` is `η ↦ log (1 - p + p * exp η)`. -/
@[simp]
theorem logPartition_bernoulliMeasure (p : I) :
    logPartition Ber((1 : ℝ), 0, p) id = fun η ↦ log (1 - p + p * exp η) := by
  rw [← map_cast_binomial_one_eq_bernoulliMeasure, logPartition_map_cast_binomial]
  simp

/-- Exponential tilting of `Ber((1 : ℝ), 0, p)` by `η` yields `Ber((1 : ℝ), 0, q)` where
`q = p * exp η / (1 - p + p * exp η)`. Includes `p = 0` and `p = 1`. -/
theorem exponentialFamilyMeasure_bernoulliMeasure_of_eq (p : I) (η : ℝ) {q : I}
    (hq : (q : ℝ) = p * exp η / (1 - p + p * exp η)) :
    exponentialFamilyMeasure Ber((1 : ℝ), 0, p) id η = Ber((1 : ℝ), 0, q) := by
  rw [← map_cast_binomial_one_eq_bernoulliMeasure p, ← map_cast_binomial_one_eq_bernoulliMeasure q,
    exponentialFamilyMeasure_map_cast_binomial_of_eq 1 p η hq]

/-- Exponential tilting of `Ber((1 : ℝ), 0, p)` with interior reference probability `p` shifts its
log-odds by `η`. -/
theorem exponentialFamilyMeasure_bernoulliMeasure {p : I} (hp0 : p ≠ 0) (hp1 : p ≠ 1) (η : ℝ) :
    exponentialFamilyMeasure Ber((1 : ℝ), 0, p) id η =
      Ber((1 : ℝ), 0, unitInterval.sigmoid (η + log ((p : ℝ) / (1 - p)))) := by
  rw [← map_cast_binomial_one_eq_bernoulliMeasure p, ← map_cast_binomial_one_eq_bernoulliMeasure _,
    exponentialFamilyMeasure_map_cast_binomial 1 hp0 hp1 η]

/-- Exponential tilting of the fair real Bernoulli law `Ber((1 : ℝ), 0, 1/2)` by `η` gives the
Bernoulli law with success probability `unitInterval.sigmoid η`. -/
@[simp]
theorem exponentialFamilyMeasure_bernoulliMeasure_half (η : ℝ) :
    exponentialFamilyMeasure Ber((1 : ℝ), 0, unitInterval.half) id η =
      Ber((1 : ℝ), 0, unitInterval.sigmoid η) := by
  rw [← map_cast_binomial_one_eq_bernoulliMeasure _, ← map_cast_binomial_one_eq_bernoulliMeasure _,
    exponentialFamilyMeasure_map_cast_binomial_half]

/-- The mean map of the Bernoulli exponential family `Ber((1 : ℝ), 0, p)`. -/
theorem integral_exponentialFamilyMeasure_bernoulliMeasure (p : I) (η : ℝ) :
    ∫ x, x ∂exponentialFamilyMeasure Ber((1 : ℝ), 0, p) id η =
      (p : ℝ) * exp η / (1 - p + p * exp η) := by
  rw [← map_cast_binomial_one_eq_bernoulliMeasure,
    integral_exponentialFamilyMeasure_map_cast_binomial]
  simp

/-- For an interior reference probability `p`, the mean map of `Ber((1 : ℝ), 0, p)` is
`η ↦ Real.sigmoid (η + log (p / (1 - p)))`. -/
theorem integral_exponentialFamilyMeasure_bernoulliMeasure_eq_sigmoid {p : I}
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (η : ℝ) :
    ∫ x, x ∂exponentialFamilyMeasure Ber((1 : ℝ), 0, p) id η =
      Real.sigmoid (η + log ((p : ℝ) / (1 - p))) := by
  rw [← map_cast_binomial_one_eq_bernoulliMeasure,
    integral_exponentialFamilyMeasure_map_cast_binomial_eq_mul_sigmoid 1 hp0 hp1 η]
  simp

/-- For an interior reference probability `p`, the Bernoulli log likelihood of `t` attains its
maximum on `ℝ` if and only if `t ∈ (0, 1)`, with unique maximizer
`log (t / (1 - t)) - log (p / (1 - p))`. -/
theorem isMaxOn_logLikelihood_bernoulliMeasure_iff {p : I} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    {η t : ℝ} :
    IsMaxOn (fun ζ ↦ ζ * t - logPartition Ber((1 : ℝ), 0, p) id ζ) univ η ↔
      t ∈ Ioo 0 1 ∧ η = log (t / (1 - t)) - log ((p : ℝ) / (1 - p)) := by
  rw [← map_cast_binomial_one_eq_bernoulliMeasure]
  simpa using isMaxOn_logLikelihood_map_cast_binomial_iff one_pos hp0 hp1 (η := η) (t := t)

/-- For an interior reference probability `p`, the interior of the convex hull of the support of
`Ber((1 : ℝ), 0, p)` is the open unit interval `(0, 1)`. -/
theorem interior_convexHull_support_bernoulliMeasure {p : I} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    interior (convexHull ℝ Ber((1 : ℝ), 0, p).support) = Ioo 0 1 := by
  rw [support_bernoulliMeasure, ite_eq_right hp0, ite_eq_right hp1, pair_comm, convexHull_pair,
    segment_eq_Icc zero_le_one, interior_Icc]

end Bernoulli

/-! ### The canonical counting reference measure `δ₀ + δ₁` -/

section CountingBase

/-- The Bernoulli family with counting reference measure `δ₀ + δ₁` is minimal. -/
@[simp]
theorem isMinimalExponentialFamily_dirac_zero_add_dirac_one :
    IsMinimalExponentialFamily (Measure.dirac (0 : ℝ) + Measure.dirac 1) id := by
  rw [add_comm, ← two_smul_bernoulliMeasure_half,
    isMinimalExponentialFamily_smul_measure_iff (by norm_num),
    isMinimalExponentialFamily_bernoulliMeasure_iff]
  exact ⟨unitInterval.half_ne_zero, unitInterval.half_ne_one⟩

/-- The Bernoulli family with counting reference measure `δ₀ + δ₁` has full natural parameter space
`univ`. -/
@[simp]
theorem naturalParameterSpace_dirac_zero_add_dirac_one :
    naturalParameterSpace (Measure.dirac (0 : ℝ) + Measure.dirac 1) id = univ := by
  rw [add_comm, ← two_smul_bernoulliMeasure_half,
    naturalParameterSpace_smul_measure (by norm_num) (by norm_num),
    naturalParameterSpace_bernoulliMeasure]

/-- The log partition function of the Bernoulli family with counting reference measure `δ₀ + δ₁`
is `η ↦ log (1 + exp η)`. -/
@[simp]
theorem logPartition_dirac_zero_add_dirac_one :
    logPartition (Measure.dirac (0 : ℝ) + Measure.dirac 1) id = fun η ↦ log (1 + exp η) := by
  funext η
  rw [add_comm, ← two_smul_bernoulliMeasure_half,
    logPartition_smul_measure (by norm_num) (by norm_num) (by simp),
    logPartition_bernoulliMeasure, ENNReal.toReal_ofNat,
    ← log_mul two_ne_zero (by simpa only [mgf_id_bernoulliMeasure] using
      (mgf_id_bernoulliMeasure_pos unitInterval.half η).ne')]
  congr 1
  norm_num [unitInterval.coe_half]
  ring

/-- Tilting the counting reference measure `δ₀ + δ₁` by `η` gives the real Bernoulli law with
success probability `unitInterval.sigmoid η`. -/
@[simp]
theorem exponentialFamilyMeasure_dirac_zero_add_dirac_one (η : ℝ) :
    exponentialFamilyMeasure (Measure.dirac (0 : ℝ) + Measure.dirac 1) id η =
      Ber((1 : ℝ), 0, unitInterval.sigmoid η) := by
  rw [add_comm, ← two_smul_bernoulliMeasure_half,
    exponentialFamilyMeasure_smul_measure (by norm_num) (by norm_num),
    exponentialFamilyMeasure_bernoulliMeasure_half]

/-- The mean map of the canonical Bernoulli family with reference measure `δ₀ + δ₁` is
`Real.sigmoid`. -/
theorem integral_exponentialFamilyMeasure_dirac_zero_add_dirac_one (η : ℝ) :
    ∫ x, x ∂exponentialFamilyMeasure (Measure.dirac (0 : ℝ) + Measure.dirac 1) id η =
      Real.sigmoid η := by
  rw [exponentialFamilyMeasure_dirac_zero_add_dirac_one, integral_id_bernoulliMeasure,
    unitInterval.coe_sigmoid]

/-- At the logit natural parameter `log (p / (1 - p))`, the canonical Bernoulli family recovers
`Ber((1 : ℝ), 0, p)` for every interior success probability `p`. -/
theorem exponentialFamilyMeasure_dirac_zero_add_dirac_one_logit {p : I}
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    exponentialFamilyMeasure (Measure.dirac (0 : ℝ) + Measure.dirac 1) id
        (log ((p : ℝ) / (1 - p))) =
      Ber((1 : ℝ), 0, p) := by
  rw [exponentialFamilyMeasure_dirac_zero_add_dirac_one,
    unitInterval.sigmoid_log_div_one_sub (unitInterval.pos_iff_ne_zero.2 hp0)
      (unitInterval.lt_one_iff_ne_one.2 hp1)]

/-- The log likelihood `ζ ↦ ζ * t - log (1 + exp ζ)` of the canonical Bernoulli family attains
its maximum on `ℝ` if and only if `t ∈ (0, 1)`, with unique maximizer `log (t / (1 - t))`. -/
theorem isMaxOn_logLikelihood_dirac_zero_add_dirac_one_iff {η t : ℝ} :
    IsMaxOn (fun ζ ↦ ζ * t - logPartition (Measure.dirac (0 : ℝ) + Measure.dirac 1) id ζ)
        univ η ↔
      t ∈ Ioo 0 1 ∧ η = log (t / (1 - t)) := by
  have hsub (ζ : ℝ) :
      ζ * t - logPartition (Measure.dirac (0 : ℝ) + Measure.dirac 1) id ζ =
        (ζ * t - logPartition Ber((1 : ℝ), 0, unitInterval.half) id ζ) - log 2 := by
    rw [add_comm, ← two_smul_bernoulliMeasure_half,
      logPartition_smul_measure (by norm_num) (by norm_num) (by simp), ENNReal.toReal_ofNat]
    ring
  have hiff :
      IsMaxOn (fun ζ ↦ ζ * t - logPartition (Measure.dirac (0 : ℝ) + Measure.dirac 1) id ζ)
          univ η ↔
        IsMaxOn (fun ζ ↦ ζ * t - logPartition Ber((1 : ℝ), 0, unitInterval.half) id ζ) univ η := by
    simp only [hsub, IsMaxOn, IsMaxFilter, Filter.eventually_principal, sub_le_sub_iff_right]
  rw [hiff, isMaxOn_logLikelihood_bernoulliMeasure_iff unitInterval.half_ne_zero
    unitInterval.half_ne_one]
  norm_num [unitInterval.coe_half]

/-- The interior of the convex hull of the support of `δ₀ + δ₁` is the open unit interval
`(0, 1)`. -/
theorem interior_convexHull_support_dirac_zero_add_dirac_one :
    interior (convexHull ℝ (Measure.dirac (0 : ℝ) + Measure.dirac 1).support) = Ioo 0 1 := by
  rw [add_comm, ← two_smul_bernoulliMeasure_half, Measure.support_smul_measure _ _ (by norm_num)]
  exact interior_convexHull_support_bernoulliMeasure
    unitInterval.half_ne_zero unitInterval.half_ne_one

end CountingBase

/-! ### Finite i.i.d. Bernoulli samples -/

section Sample

variable {ι : Type*} [Fintype ι]

/-- Every statistic of a finite product of Bernoulli laws on spaces with measurable singletons has
full natural parameter space `univ`. -/
@[simp]
theorem naturalParameterSpace_pi_bernoulliMeasure {X : ι → Type*} {E : Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : ∀ i, X i) (p : ι → I) (T : (∀ i, X i) → E) :
    naturalParameterSpace (Measure.pi fun i ↦ Ber(a i, b i, p i)) T = univ :=
  eq_univ_of_forall fun _ ↦ mem_naturalParameterSpace.2 (integrable_pi_bernoulliMeasure a b p _)

/-- The log partition function of an i.i.d. Bernoulli sample with canonical statistic the sum
`x ↦ ∑ i, x i` is `η ↦ Fintype.card ι * log (1 - p + p * exp η)`. -/
@[simp]
theorem logPartition_pi_bernoulliMeasure_sum (p : I) :
    logPartition (Measure.pi fun _ : ι ↦ Ber((1 : ℝ), 0, p)) (fun x ↦ ∑ i, x i) =
      fun η ↦ (Fintype.card ι : ℝ) * log (1 - p + p * exp η) := by
  funext η
  simpa only [id_eq, logPartition_bernoulliMeasure] using
    logPartition_pi_sum (ι := ι) Ber((1 : ℝ), 0, p) id η

/-- Exponential tilting of an i.i.d. Bernoulli sample along the sum statistic tilts each coordinate
to `Ber((1 : ℝ), 0, q)` where `q = p * exp η / (1 - p + p * exp η)`. -/
theorem exponentialFamilyMeasure_pi_bernoulliMeasure_sum_of_eq (p : I) (η : ℝ) {q : I}
    (hq : (q : ℝ) = p * exp η / (1 - p + p * exp η)) :
    exponentialFamilyMeasure (Measure.pi fun _ : ι ↦ Ber((1 : ℝ), 0, p))
        (fun x ↦ ∑ i, x i) η =
      Measure.pi fun _ : ι ↦ Ber((1 : ℝ), 0, q) := by
  simpa only [id_eq, exponentialFamilyMeasure_bernoulliMeasure_of_eq p η hq] using
    exponentialFamilyMeasure_pi_sum (fun _ : ι ↦ Ber((1 : ℝ), 0, p)) (fun _ ↦ (id : ℝ → ℝ)) η

/-- Exponential tilting of an i.i.d. Bernoulli sample with interior reference probability `p` along
the sum statistic shifts the coordinate log-odds by `η`. -/
theorem exponentialFamilyMeasure_pi_bernoulliMeasure_sum {p : I} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (η : ℝ) :
    exponentialFamilyMeasure (Measure.pi fun _ : ι ↦ Ber((1 : ℝ), 0, p))
        (fun x ↦ ∑ i, x i) η =
      Measure.pi fun _ : ι ↦
        Ber((1 : ℝ), 0, unitInterval.sigmoid (η + log ((p : ℝ) / (1 - p)))) := by
  simpa only [id_eq, exponentialFamilyMeasure_bernoulliMeasure hp0 hp1] using
    exponentialFamilyMeasure_pi_sum (fun _ : ι ↦ Ber((1 : ℝ), 0, p)) (fun _ ↦ (id : ℝ → ℝ)) η

/-- Exponential tilting of a fair i.i.d. Bernoulli sample along the sum statistic gives an i.i.d.
Bernoulli sample with success probability `unitInterval.sigmoid η`. -/
@[simp]
theorem exponentialFamilyMeasure_pi_bernoulliMeasure_half_sum (η : ℝ) :
    exponentialFamilyMeasure (Measure.pi fun _ : ι ↦ Ber((1 : ℝ), 0, unitInterval.half))
        (fun x ↦ ∑ i, x i) η =
      Measure.pi fun _ : ι ↦ Ber((1 : ℝ), 0, unitInterval.sigmoid η) := by
  rw [exponentialFamilyMeasure_pi_bernoulliMeasure_sum unitInterval.half_ne_zero
    unitInterval.half_ne_one η]
  norm_num [unitInterval.coe_half]

/-- The i.i.d. Bernoulli sample with canonical sum statistic is minimal exactly when the index
type is nonempty and `p` is neither `0` nor `1`. -/
@[simp]
theorem isMinimalExponentialFamily_pi_bernoulliMeasure_sum_iff (p : I) :
    IsMinimalExponentialFamily (Measure.pi fun _ : ι ↦ Ber((1 : ℝ), 0, p)) (fun x ↦ ∑ i, x i) ↔
      Nonempty ι ∧ p ≠ 0 ∧ p ≠ 1 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [not_nonempty_iff.2 hι, false_and, iff_false, isMinimalExponentialFamily_iff]
    push Not
    exact ⟨1, one_ne_zero, 0, by simp⟩
  · simpa only [id_eq, hι, true_and, isMinimalExponentialFamily_bernoulliMeasure_iff] using
      isMinimalExponentialFamily_pi_sum_iff (ι := ι) Ber((1 : ℝ), 0, p) id

/-- The expected sum of an i.i.d. Bernoulli sample under the exponential-family law at `η`. -/
theorem integral_sum_exponentialFamilyMeasure_pi_bernoulliMeasure (p : I) (η : ℝ) :
    ∫ x, (∑ i, x i) ∂exponentialFamilyMeasure (Measure.pi fun _ : ι ↦ Ber((1 : ℝ), 0, p))
        (fun x ↦ ∑ i, x i) η =
      Fintype.card ι * ((p : ℝ) * exp η / (1 - p + p * exp η)) := by
  have hT : Integrable (id : ℝ → ℝ) (exponentialFamilyMeasure Ber((1 : ℝ), 0, p) id η) :=
    (integrable_exponentialFamilyMeasure_iff (by simp)).2 (integrable_bernoulliMeasure _ _ _ _)
  simpa only [id_eq, integral_exponentialFamilyMeasure_bernoulliMeasure, nsmul_eq_mul] using
    integral_sum_exponentialFamilyMeasure_pi (ι := ι) hT

/-- For an interior reference probability `p`, the expected sum of an i.i.d. Bernoulli sample under
the exponential-family law at `η` is `Fintype.card ι * Real.sigmoid (η + log (p / (1 - p)))`. -/
theorem integral_sum_exponentialFamilyMeasure_pi_bernoulliMeasure_eq_mul_sigmoid {p : I}
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (η : ℝ) :
    ∫ x, (∑ i, x i) ∂exponentialFamilyMeasure (Measure.pi fun _ : ι ↦ Ber((1 : ℝ), 0, p))
        (fun x ↦ ∑ i, x i) η =
      Fintype.card ι * Real.sigmoid (η + log ((p : ℝ) / (1 - p))) := by
  have hT : Integrable (id : ℝ → ℝ) (exponentialFamilyMeasure Ber((1 : ℝ), 0, p) id η) :=
    (integrable_exponentialFamilyMeasure_iff (by simp)).2 (integrable_bernoulliMeasure _ _ _ _)
  simpa only [id_eq, integral_exponentialFamilyMeasure_bernoulliMeasure_eq_sigmoid hp0 hp1,
    nsmul_eq_mul] using integral_sum_exponentialFamilyMeasure_pi (ι := ι) hT

/-- For a nonempty finite sample of i.i.d. Bernoulli trials with interior reference probability `p`,
the log likelihood of a total success count `t` attains its maximum on `ℝ` if and only if
`t ∈ (0, card ι)`, with unique maximizer
`log (t / (card ι - t)) - log (p / (1 - p))`. -/
theorem isMaxOn_logLikelihood_pi_bernoulliMeasure_sum_iff [Nonempty ι]
    {p : I} (hp0 : p ≠ 0) (hp1 : p ≠ 1) {η t : ℝ} :
    IsMaxOn (fun ζ ↦ ζ * t - logPartition (Measure.pi fun _ : ι ↦ Ber((1 : ℝ), 0, p))
        (fun x ↦ ∑ i, x i) ζ) univ η ↔
      t ∈ Ioo (0 : ℝ) (Fintype.card ι) ∧
        η = log (t / (Fintype.card ι - t)) - log ((p : ℝ) / (1 - p)) := by
  rw [logPartition_pi_bernoulliMeasure_sum, ← logPartition_map_cast_binomial (Fintype.card ι) p]
  exact isMaxOn_logLikelihood_map_cast_binomial_iff Fintype.card_pos hp0 hp1

end Sample

end TauCeti
