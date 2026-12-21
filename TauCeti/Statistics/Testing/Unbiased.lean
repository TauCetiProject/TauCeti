/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Completeness.Bounded
public import TauCeti.Statistics.Experiments.Tests
public import TauCeti.Statistics.ExponentialFamily.Basic
public import TauCeti.Statistics.Sufficiency.Basic
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Kernel.Disintegration.Map
import TauCeti.Statistics.ExponentialFamily.LogPartition
import TauCeti.Statistics.Testing.NeymanPearson

/-!
# Unbiased tests and Neyman structure

In a one-parameter exponential family `exponentialFamilyMeasure ν T η`, the two-sided test
rejecting when the statistic `T` falls outside `[c₁, c₂]`, of size `α` at `η₀` and with
`E[T φ] = α E[T]` there, is uniformly most powerful unbiased for `η = η₀` against `η ≠ η₀`. For a
general parameter space, unbiased tests with continuous power are similar on the common boundary
of the hypotheses, and similar tests have Neyman structure under a boundedly complete sufficient
statistic.

## Main results

* `TauCeti.isStatisticalTest_two_tail`, `TauCeti.two_tail_eq_one_and_eq_zero`,
  `TauCeti.two_tail_lt_imp`: measurability, tail values, and pointwise Neyman–Pearson threshold
  conditions for a two-tail test with possibly observation-dependent cutoffs and randomizations.
* `TauCeti.integral_le_integral_of_two_tail_of_moment_eq`: a function equal to `1` outside
  `[c₁, c₂]` and to `0` inside `(c₁, c₂)` is at least as powerful at every parameter as any test
  with the same size and the same first moment `∫ T ψ` at an interior point `η₀` of the natural
  parameter space.
* `TauCeti.testPower_eq_and_integral_mul_eq_of_unbiased`: an a.e. bounded and nonnegative unbiased
  function of level `α` for `η = η₀` (for instance a test) has size `α` and `E[T ψ] = α E[T]`
  at `η₀`.
* `TauCeti.isUniformlyMostPowerfulUnbiasedTest_of_two_tail_moment_constraints`: the two-sided
  uniformly most powerful unbiased test.
* `TauCeti.HasTestLevel.isSimilarTest_closure_inter_closure`: an unbiased test whose power is
  continuous at every point of `closure H₀ ∩ closure H₁` is similar there.
* `TauCeti.condExp_eq_const_of_isSimilarTest`: **Neyman structure** of similar tests.

## References

* M. J. Schervish, *Theory of Statistics*, Springer (1995), Proposition 4.92, Theorem 4.104,
  Corollary 4.109 and Lemma 4.122.
* E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, Sections 4.2 and 4.3.

The proofs are adapted from the lean-CKSD project (<https://github.com/bjbraams/lean-CKSD>), file
`CKSD/Inference/InvariantTesting.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology

namespace TauCeti

variable {Θ X S : Type*} [MeasurableSpace X]

omit [MeasurableSpace X] in
/-- A function equal to `1` where `T < c₁` or `c₂ < T` and to `0` where `c₁ < T < c₂` has
absolute value at most `1` off `{T = c₁} ∪ {T = c₂}`. -/
private lemma abs_le_one_of_two_tail {T φ : X → ℝ} {c₁ c₂ : ℝ}
    (htail : ∀ x, (T x < c₁ ∨ c₂ < T x → φ x = 1) ∧ (c₁ < T x ∧ T x < c₂ → φ x = 0)) {x : X}
    (h₁ : T x ≠ c₁) (h₂ : T x ≠ c₂) : |φ x| ≤ 1 := by
  by_cases hout : T x < c₁ ∨ c₂ < T x
  · simp [(htail x).1 hout]
  · rw [(htail x).2 ⟨(not_lt.1 fun h ↦ hout (.inl h)).lt_of_ne' h₁,
      (not_lt.1 fun h ↦ hout (.inr h)).lt_of_ne h₂⟩]
    simp

/-- If `|φ| ≤ 1` off `{T = c₁} ∪ {T = c₂}` and `T` is a.e.-measurable, then integrability of
`φ e^{η₁ T}` gives integrability of `φ e^{η₂ T}` for every `η₂` in the natural parameter space. -/
private lemma integrable_mul_exp_mul_of_abs_le_one {ν : Measure X} {T φ : X → ℝ}
    {c₁ c₂ η₁ η₂ : ℝ} (hT : AEMeasurable T ν) (hφ : ∀ x, T x ≠ c₁ → T x ≠ c₂ → |φ x| ≤ 1)
    (hη₂ : η₂ ∈ naturalParameterSpace ν T) (h : Integrable (fun x ↦ φ x * exp (η₁ * T x)) ν) :
    Integrable (fun x ↦ φ x * exp (η₂ * T x)) ν := by
  rw [mem_naturalParameterSpace] at hη₂
  simp only [Real.inner_apply] at hη₂
  have hsplit (x : X) : exp (η₂ * T x) = exp ((η₂ - η₁) * T x) * exp (η₁ * T x) := by
    rw [← exp_add]; ring_nf
  refine ((h.norm.const_mul (exp ((η₂ - η₁) * c₁) + exp ((η₂ - η₁) * c₂))).add hη₂).mono'
    ((h.aestronglyMeasurable.mul ((hT.const_mul (η₂ - η₁)).exp.aestronglyMeasurable)).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply, hsplit x]; ring))
    (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs, Real.abs_exp]
  have e₁ := exp_pos ((η₂ - η₁) * c₁)
  have e₂ := exp_pos ((η₂ - η₁) * c₂)
  have hp := mul_nonneg (abs_nonneg (φ x)) (exp_pos (η₁ * T x)).le
  have hZ := exp_pos (η₂ * T x)
  -- On `{T = cᵢ}` the two weights differ by the factor `e^{(η₂ - η₁) cᵢ}`; elsewhere `|φ| ≤ 1`.
  by_cases h₁ : T x = c₁
  · rw [show |φ x| * exp (η₂ * T x) = exp ((η₂ - η₁) * c₁) * (|φ x| * exp (η₁ * T x)) by
      rw [hsplit, h₁]; ring]
    nlinarith [mul_nonneg e₂.le hp]
  by_cases h₂ : T x = c₂
  · rw [show |φ x| * exp (η₂ * T x) = exp ((η₂ - η₁) * c₂) * (|φ x| * exp (η₁ * T x)) by
      rw [hsplit, h₂]; ring]
    nlinarith [mul_nonneg e₁.le hp]
  nlinarith [mul_le_mul_of_nonneg_right (hφ x h₁ h₂) hZ.le, mul_nonneg (add_pos e₁ e₂).le hp]

/-- If `|φ| ≤ 1` off `{T = c₁} ∪ {T = c₂}`, `T` is a.e.-measurable and `φ e^{η T}` and
`T e^{η T}` are integrable, then so is `φ T e^{η T}`. -/
private lemma integrable_mul_mul_exp_mul_of_abs_le_one {ν : Measure X} {T φ : X → ℝ}
    {c₁ c₂ η : ℝ} (hT : AEMeasurable T ν) (hφ : ∀ x, T x ≠ c₁ → T x ≠ c₂ → |φ x| ≤ 1)
    (h : Integrable (fun x ↦ φ x * exp (η * T x)) ν)
    (hTe : Integrable (fun x ↦ T x * exp (η * T x)) ν) :
    Integrable (fun x ↦ φ x * (T x * exp (η * T x))) ν := by
  refine ((h.norm.const_mul (|c₁| + |c₂|)).add hTe.norm).mono'
    ((h.aestronglyMeasurable.mul hT.aestronglyMeasurable).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply]; ring)) (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs, Real.abs_exp]
  have hp := mul_nonneg (abs_nonneg (φ x)) (exp_pos (η * T x)).le
  have hT' := mul_nonneg (abs_nonneg (T x)) (exp_pos (η * T x)).le
  -- On `{T = cᵢ}`, `|T| ≤ |c₁| + |c₂|`; elsewhere `|φ| ≤ 1`.
  by_cases hc : T x = c₁ ∨ T x = c₂
  · have hb : |T x| ≤ |c₁| + |c₂| := by
      rcases hc with hc | hc <;> rw [hc] <;> linarith [abs_nonneg c₁, abs_nonneg c₂]
    nlinarith [mul_le_mul_of_nonneg_right hb hp]
  push Not at hc
  nlinarith [mul_le_mul_of_nonneg_right (hφ x hc.1 hc.2) hT',
    mul_nonneg (add_nonneg (abs_nonneg c₁) (abs_nonneg c₂)) hp]

/-- A two-tail test rejecting where `T x < c₁ x` or `c₂ x < T x` and randomizing with
probabilities `γ₁ x`, `γ₂ x` at `c₁ x`, `c₂ x` is a statistical test whenever `T`, `c₁`, `c₂`,
`γ₁`, `γ₂` are measurable and `γ₁`, `γ₂` take values in `[0, 1]`. -/
theorem isStatisticalTest_two_tail {T c₁ c₂ γ₁ γ₂ : X → ℝ} (hT : Measurable T)
    (hc₁ : Measurable c₁) (hc₂ : Measurable c₂) (hγ₁m : Measurable γ₁) (hγ₂m : Measurable γ₂)
    (hγ₁ : ∀ x, γ₁ x ∈ Icc 0 1) (hγ₂ : ∀ x, γ₂ x ∈ Icc 0 1) :
    IsStatisticalTest fun x ↦
      if T x < c₁ x ∨ c₂ x < T x then (1 : ℝ)
      else if T x = c₁ x then γ₁ x else if T x = c₂ x then γ₂ x else 0 := by
  refine .mk (Measurable.ite ((measurableSet_lt hT hc₁).union (measurableSet_lt hc₂ hT))
    measurable_const (Measurable.ite (measurableSet_eq_fun hT hc₁) hγ₁m
      (Measurable.ite (measurableSet_eq_fun hT hc₂) hγ₂m measurable_const))) fun x ↦ ?_
  split_ifs
  exacts [⟨zero_le_one, le_rfl⟩, hγ₁ x, hγ₂ x, ⟨le_rfl, zero_le_one⟩]

omit [MeasurableSpace X] in
/-- The two-tail test value equals `1` outside `[c₁, c₂]` and `0` inside `(c₁, c₂)`. -/
theorem two_tail_eq_one_and_eq_zero (t c₁ c₂ γ₁ γ₂ : ℝ) :
    (t < c₁ ∨ c₂ < t →
      (if t < c₁ ∨ c₂ < t then (1 : ℝ)
        else if t = c₁ then γ₁ else if t = c₂ then γ₂ else 0) = 1) ∧
    (c₁ < t ∧ t < c₂ →
      (if t < c₁ ∨ c₂ < t then (1 : ℝ)
        else if t = c₁ then γ₁ else if t = c₂ then γ₂ else 0) = 0) :=
  ⟨fun h ↦ by simp only [h, ite_true], fun h ↦ by
    simp only [h.1.ne', h.2.ne, not_lt.2 h.1.le, not_lt.2 h.2.le, or_self, ite_false]⟩

omit [MeasurableSpace X] in
/-- **Pointwise two-tail threshold condition.** If `u` equals `1` outside `[c₁, c₂]` and `0`
inside `(c₁, c₂)`, while `a ≤ b` on `[c₁, c₂]` and `b ≤ a` outside `(c₁, c₂)`, then `u` equals
`1` whenever `b < a` and `0` whenever `a < b`. -/
theorem two_tail_lt_imp {t c₁ c₂ a b u : ℝ}
    (hab : (c₁ ≤ t → t ≤ c₂ → a ≤ b) ∧ (t ≤ c₁ ∨ c₂ ≤ t → b ≤ a))
    (htail : (t < c₁ ∨ c₂ < t → u = 1) ∧ (c₁ < t ∧ t < c₂ → u = 0)) :
    (b < a → u = 1) ∧ (a < b → u = 0) := by
  refine ⟨fun h ↦ htail.1 ?_, fun h ↦ htail.2 ?_⟩
  · by_contra! hT
    exact (hab.1 hT.1 hT.2).not_gt h
  · by_contra! hT
    by_cases h₁ : c₁ < t
    · exact (hab.2 (.inr (hT h₁))).not_gt h
    · exact (hab.2 (.inl (not_lt.1 h₁))).not_gt h

/-- **Two-tailed tests in an exponential family.** Let `η₀` be an interior point of the natural
parameter space. A function `φ` equal to `1` where `T < c₁` or `T > c₂` and to `0` where
`c₁ < T < c₂` is at least as powerful at every `η` as every test `ψ` with the same size and the
same moment `∫ T ψ` at `η₀`. No measurability or bound is asked of `φ` on `{T = c₁} ∪ {T = c₂}`:
if `φ` is not integrable there, all its integrals vanish and `ψ = 0` almost everywhere. -/
theorem integral_le_integral_of_two_tail_of_moment_eq {ν : Measure X} {T : X → ℝ}
    {η₀ c₁ c₂ : ℝ} (hη₀ : η₀ ∈ interior (naturalParameterSpace ν T)) (η : ℝ) {φ ψ : X → ℝ}
    (hψ : IsStatisticalTest ψ)
    (htail : ∀ x, (T x < c₁ ∨ c₂ < T x → φ x = 1) ∧ (c₁ < T x ∧ T x < c₂ → φ x = 0))
    (hsize : ∫ x, ψ x ∂exponentialFamilyMeasure ν T η₀ =
      ∫ x, φ x ∂exponentialFamilyMeasure ν T η₀)
    (hmom : ∫ x, T x * ψ x ∂exponentialFamilyMeasure ν T η₀ =
      ∫ x, T x * φ x ∂exponentialFamilyMeasure ν T η₀) :
    ∫ x, ψ x ∂exponentialFamilyMeasure ν T η ≤ ∫ x, φ x ∂exponentialFamilyMeasure ν T η := by
  by_cases hη : η ∈ naturalParameterSpace ν T
  swap
  · rw [mem_naturalParameterSpace] at hη
    rw [exponentialFamilyMeasure_def, tilted_of_not_integrable hη]
    simp
  rcases eq_zero_or_neZero ν with rfl | hν
  · simp
  have hfree := fun x ↦ abs_le_one_of_two_tail (x := x) htail
  have hη₀m := interior_subset hη₀
  rw [naturalParameterSpace_eq_integrableExpSet] at hη₀
  have hT := aemeasurable_of_mem_interior_integrableExpSet hη₀
  have hη₀' : Integrable (fun x ↦ exp (η₀ * T x)) ν := interior_subset hη₀
  have hTe : Integrable (fun x ↦ T x * exp (η₀ * T x)) ν := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet hη₀ 1
  simp only [integral_exponentialFamilyMeasure_eq_div_mgf] at hsize hmom ⊢
  have hZ₀ : mgf T ν η₀ ≠ 0 := (integral_exp_pos hη₀').ne'
  rw [div_left_inj₀ hZ₀] at hsize hmom
  refine div_le_div_of_nonneg_right ?_ mgf_nonneg
  have hfac (x : X) : exp (η * T x) = exp (η₀ * T x) * exp ((η - η₀) * T x) := by
    rw [← exp_add]; ring_nf
  by_cases hφi : Integrable (fun x ↦ φ x * exp (η₀ * T x)) ν
  swap
  · -- Junk case: `φ` has no integrals, so `ψ e^{η₀ T}` has integral `0`, hence so has
    -- `ψ e^{η T} = e^{(η - η₀) T} (ψ e^{η₀ T})`.
    rw [integral_undef hφi] at hsize
    rw [integral_undef fun h ↦ hφi (integrable_mul_exp_mul_of_abs_le_one hT hfree hη₀m h)]
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans_le
      (MeasureTheory.integral_mul_eq_zero_of_integral_eq_zero
        (ae_of_all _ fun x ↦ mul_nonneg (hψ.nonneg x) (exp_pos _).le) (hψ.integrable_mul hη₀')
        hsize fun x ↦ exp ((η - η₀) * T x)).le
    simp only [hfac x]
    ring
  obtain ⟨k₀, k₁, hk⟩ := exists_chord_exp_mul (η - η₀) c₁ c₂
  refine integral_le_of_generalized_neyman_pearson ν (fun x ↦ exp (η * T x))
    ![fun x ↦ exp (η₀ * T x), fun x ↦ T x * exp (η₀ * T x)] ![k₀, k₁]
    (by simpa only [mem_naturalParameterSpace, Real.inner_apply] using hη)
    (fun i ↦ by fin_cases i; exacts [hη₀', hTe]) φ ψ
    (fun i ↦ by
      fin_cases i; exacts [hφi, integrable_mul_mul_exp_mul_of_abs_le_one hT hfree hφi hTe])
    hψ (ae_of_all _ fun x ↦ ?_) ?_
  · have h1 : k₀ * exp (η₀ * T x) + k₁ * (T x * exp (η₀ * T x)) =
        exp (η₀ * T x) * (k₀ + k₁ * T x) := by ring
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hfac x, h1,
      mul_lt_mul_iff_right₀ (exp_pos (η₀ * T x))] using two_tail_lt_imp (hk (T x)) (htail x)
  · -- The second constraint integrand `g (T e^{η₀ T})` is the moment integrand `(T g) e^{η₀ T}`.
    have e₂ (g : X → ℝ) : ∫ x, g x * (T x * exp (η₀ * T x)) ∂ν =
        ∫ x, T x * g x * exp (η₀ * T x) ∂ν :=
      integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e₂, hsize, hmom,
      le_refl]

/-- **Unbiased tests in an exponential family.** A `ν`-a.e. nonnegative, `ν`-a.e. bounded and
a.e.-strongly measurable `ψ` (for instance a test) whose power is at most `α` at `η₀` and at least
`α` at every `η ≠ η₀` near `η₀` has power exactly `α` at `η₀` and satisfies `E[T ψ] = α E[T]`
there. -/
theorem testPower_eq_and_integral_mul_eq_of_unbiased {ν : Measure X} {T : X → ℝ} {η₀ α : ℝ}
    {ψ : X → ℝ} (hψm : AEStronglyMeasurable ψ ν) (hψ₀ : 0 ≤ᵐ[ν] ψ) {C : ℝ}
    (hψC : ∀ᵐ x ∂ν, |ψ x| ≤ C)
    (hlev : testPower (exponentialFamilyMeasure ν T) ψ η₀ ≤ α)
    (hunb : ∀ᶠ η in 𝓝[≠] η₀, α ≤ testPower (exponentialFamilyMeasure ν T) ψ η) :
    testPower (exponentialFamilyMeasure ν T) ψ η₀ = α ∧
      ∫ x, T x * ψ x ∂exponentialFamilyMeasure ν T η₀ =
        α * ∫ x, T x ∂exponentialFamilyMeasure ν T η₀ := by
  -- At an interior point of the natural parameter space the power has a local minimum, hence a
  -- zero derivative, at `η₀`; otherwise the family vanishes near `η₀`, which forces `α = 0`.
  have hcase : (NeZero ν ∧ η₀ ∈ interior (naturalParameterSpace ν T)) ∨
      ∃ᶠ η in 𝓝[≠] η₀, exponentialFamilyMeasure ν T η = 0 := by
    rcases eq_zero_or_neZero ν with rfl | hν
    · exact .inr (Eventually.of_forall (exponentialFamilyMeasure_zero_measure T)).frequently
    by_cases h : η₀ ∈ interior (naturalParameterSpace ν T)
    exacts [.inl ⟨hν, h⟩, .inr (frequently_exponentialFamilyMeasure_eq_zero h)]
  rcases hcase with ⟨hν, hη₀⟩ | hfreq
  swap
  · -- A vanishing power near `η₀` forces `α = 0`, so `ψ = 0` almost everywhere at `η₀`.
    obtain ⟨η, hα, hη⟩ := (hunb.and_frequently hfreq).exists
    rw [testPower_def, hη, integral_zero_measure] at hα
    have hac : exponentialFamilyMeasure ν T η₀ ≪ ν := by
      rw [exponentialFamilyMeasure_def]; exact tilted_absolutelyContinuous _ _
    have h0 : 0 ≤ testPower (exponentialFamilyMeasure ν T) ψ η₀ :=
      (testPower_def _ ψ η₀).symm ▸ integral_nonneg_of_ae (hac.ae_le hψ₀)
    obtain rfl : α = 0 := by linarith
    have hβ := le_antisymm hlev h0
    refine ⟨hβ, ?_⟩
    rw [testPower_def] at hβ
    rw [zero_mul]
    exact MeasureTheory.integral_mul_eq_zero_of_integral_eq_zero (hac.ae_le hψ₀)
      (Integrable.of_bound (hψm.mono_ac hac) C (hac.ae_le hψC)) hβ T
  have hpow (η : ℝ) : testPower (exponentialFamilyMeasure ν T) ψ η =
      (∫ x, ψ x * exp (η * T x) ∂ν) / mgf T ν η := by
    rw [testPower_def, integral_exponentialFamilyMeasure_eq_div_mgf]
  have hM := hasDerivAt_integral_mul_exp_mul hη₀ hψm hψC
  rw [naturalParameterSpace_eq_integrableExpSet] at hη₀
  have hZ := hasDerivAt_mgf hη₀
  have hZ₀ : mgf T ν η₀ ≠ 0 := (integral_exp_pos (interior_subset hη₀ :)).ne'
  have hβ := (hM.div hZ hZ₀).congr_of_eventuallyEq (Eventually.of_forall hpow)
  have hβ₀ : testPower (exponentialFamilyMeasure ν T) ψ η₀ = α := le_antisymm hlev
    (ge_of_tendsto (hβ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hunb)
  have hmin : IsLocalMin (testPower (exponentialFamilyMeasure ν T) ψ) η₀ := by
    filter_upwards [eventually_nhdsWithin_iff.1 hunb] with η h
    rcases eq_or_ne η η₀ with rfl | hne
    exacts [le_rfl, hβ₀.trans_le (h hne)]
  have hzero := hmin.hasDerivAt_eq_zero hβ
  rw [div_eq_zero_iff, sub_eq_zero] at hzero
  have hM₀ : ∫ x, ψ x * exp (η₀ * T x) ∂ν = α * mgf T ν η₀ := by
    rw [← hβ₀, hpow]; field_simp
  have hM' : ∫ x, T x * ψ x * exp (η₀ * T x) ∂ν = α * ∫ x, T x * exp (η₀ * T x) ∂ν := by
    rcases hzero with h | h
    · rw [hM₀] at h
      exact mul_right_cancel₀ hZ₀ (by linarith)
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) hZ₀
  refine ⟨hβ₀, ?_⟩
  rw [integral_exponentialFamilyMeasure_eq_div_mgf, integral_exponentialFamilyMeasure_eq_div_mgf,
    hM', mul_div_assoc]

/-- **The two-sided uniformly most powerful unbiased test** in a one-parameter exponential
family, on an open set `U` of natural parameters: the test rejecting when `T` falls outside
`[c₁, c₂]` (with randomizations `γ₁`, `γ₂` at the endpoints), of size `α` at `η₀` and with
`E[T φ] = α E[T]` there, is uniformly most powerful unbiased of level `α` for `η = η₀` against
`η ≠ η₀`. -/
theorem isUniformlyMostPowerfulUnbiasedTest_of_two_tail_moment_constraints (ν : Measure X)
    (T : X → ℝ) (hT : Measurable T) (U : Set ℝ) (hU : IsOpen U)
    (hUN : U ⊆ naturalParameterSpace ν T) (η₀ : U) (α : ℝ) (c₁ c₂ γ₁ γ₂ : ℝ)
    (hγ₁ : γ₁ ∈ Icc 0 1) (hγ₂ : γ₂ ∈ Icc 0 1) :
    let P := fun η : U ↦ exponentialFamilyMeasure ν T η.val
    let φ := fun x ↦ if T x < c₁ ∨ c₂ < T x then (1 : ℝ) else if T x = c₁ then γ₁
      else if T x = c₂ then γ₂ else 0
    testPower P φ η₀ = α → ∫ x, T x * φ x ∂P η₀ = α * ∫ x, T x ∂P η₀ →
      IsUniformlyMostPowerfulUnbiasedTest P {η₀} {η | η ≠ η₀} α φ := by
  intro P φ hsize hmom
  have hφ : IsStatisticalTest φ :=
    isStatisticalTest_two_tail hT measurable_const measurable_const measurable_const
      measurable_const (fun _ ↦ hγ₁) (fun _ ↦ hγ₂)
  have htail (x : X) : (T x < c₁ ∨ c₂ < T x → φ x = 1) ∧ (c₁ < T x ∧ T x < c₂ → φ x = 0) :=
    two_tail_eq_one_and_eq_zero (T x) c₁ c₂ γ₁ γ₂
  have hint : η₀.val ∈ interior (naturalParameterSpace ν T) :=
    interior_mono hUN (hU.interior_eq.symm ▸ η₀.property)
  rcases eq_zero_or_neZero ν with rfl | hν
  · -- For the zero reference measure every power vanishes.
    have hP (η : U) : P η = 0 := exponentialFamilyMeasure_zero_measure T η.val
    simp only [testPower_def, hP, integral_zero_measure] at hsize
    subst hsize
    exact .mk (.mk hφ fun θ _ ↦ by simp [testPower_def, hP])
      (fun θ _ ↦ by simp [testPower_def, hP]) fun ψ _ _ θ _ ↦ by simp [testPower_def, hP]
  have (η : U) : IsProbabilityMeasure (P η) := isProbabilityMeasure_exponentialFamilyMeasure
    (hUN η.property)
  have hcomp (η : U) {ψ : X → ℝ} (hψ : IsStatisticalTest ψ) (hs : testPower P ψ η₀ = α)
      (hm : ∫ x, T x * ψ x ∂P η₀ = α * ∫ x, T x ∂P η₀) : testPower P ψ η ≤ testPower P φ η :=
    by
    rw [testPower_def] at hs hsize ⊢
    rw [testPower_def]
    exact integral_le_integral_of_two_tail_of_moment_eq hint η hψ htail
      (hs.trans hsize.symm) (hm.trans hmom.symm)
  have hα : α ∈ Icc (0 : ℝ) 1 := hsize ▸ testPower_def P φ η₀ ▸ hφ.integral_mem_Icc _
  refine .mk (.mk hφ fun θ hθ ↦ (mem_singleton_iff.1 hθ) ▸ hsize.le) (fun θ _ ↦ ?_)
    fun ψ hψ hu θ _ ↦ ?_
  · -- `φ` is at least as powerful as the constant test `α`.
    simpa [testPower_def] using hcomp θ (IsStatisticalTest.const hα) (by simp [testPower_def])
      (by rw [integral_mul_const, mul_comm])
  · have hunb : ∀ᶠ η in 𝓝[≠] η₀.val, α ≤ testPower (exponentialFamilyMeasure ν T) ψ η := by
      filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds η₀.property), self_mem_nhdsWithin]
        with η hηU hne
      simpa only [testPower_def] using hu ⟨η, hηU⟩ fun h ↦ hne (congrArg Subtype.val h)
    obtain ⟨hs, hm⟩ := testPower_eq_and_integral_mul_eq_of_unbiased
      hψ.isStatisticalTest.measurable.aestronglyMeasurable
      (ae_of_all _ hψ.isStatisticalTest.nonneg) (ae_of_all _ hψ.isStatisticalTest.abs_le_one)
      (by simpa only [testPower_def] using hψ.testPower_le rfl) hunb
    exact hcomp θ hψ.isStatisticalTest (by simpa only [testPower_def] using hs) hm

/-- **Similarity on the common boundary** (Schervish, Proposition 4.92). An unbiased test of level
`α` for `H₀` against `H₁`, whose power function is continuous at every point of
`closure H₀ ∩ closure H₁`, is similar of size `α` on `closure H₀ ∩ closure H₁`. -/
theorem HasTestLevel.isSimilarTest_closure_inter_closure [TopologicalSpace Θ]
    {P : Θ → Measure X} {H₀ H₁ : Set Θ} {α : ℝ} {φ : X → ℝ} (hφ : HasTestLevel P H₀ α φ)
    (hu : ∀ θ ∈ H₁, α ≤ testPower P φ θ)
    (hc : ∀ θ ∈ closure H₀ ∩ closure H₁, ContinuousAt (testPower P φ) θ) :
    IsSimilarTest P (closure H₀ ∩ closure H₁) α φ :=
  .mk hφ.isStatisticalTest fun θ hθ ↦ le_antisymm
    ((hc θ hθ).continuousWithinAt.closure_le hθ.1 continuousWithinAt_const
      fun _ h ↦ hφ.testPower_le h)
    (continuousWithinAt_const.closure_le hθ.2 (hc θ hθ).continuousWithinAt hu)

/-- **Neyman structure** (Schervish, Lemma 4.122). If `T` is a sufficient and boundedly complete
statistic for a family of probability measures, every test similar of size `α` on the whole
parameter space has conditional rejection probability `(P θ)[φ | σ(T)] = α` almost surely under
every `P θ`. -/
theorem condExp_eq_const_of_isSimilarTest [MeasurableSpace S] (P : Θ → Measure X)
    [∀ θ, IsProbabilityMeasure (P θ)] (T : X → S) (hs : IsSufficientStatistic P T)
    (hc : IsBoundedlyCompleteStatistic P T) (φ : X → ℝ) (α : ℝ)
    (hsim : IsSimilarTest P univ α φ) (θ : Θ) :
    (P θ)[φ | (inferInstance : MeasurableSpace S).comap T] =ᵐ[P θ] fun _ ↦ α := by
  obtain ⟨hT, K, hK, hdis⟩ := isSufficientStatistic_def.1 hs
  have hφ := hsim.isStatisticalTest
  filter_upwards [condExp_ae_eq_integral_of_map_prodMk_eq_compProd hT (hdis θ)
      (hφ.integrable (P θ)), hc.ae_integral_kernel_eq hT hdis hφ.measurable ⟨1, hφ.abs_le_one⟩
      (fun θ ↦ (testPower_def P φ θ).symm.trans (hsim.testPower_eq (mem_univ θ))) θ]
      with x h₁ h₂
  exact h₁.trans h₂

end TauCeti
