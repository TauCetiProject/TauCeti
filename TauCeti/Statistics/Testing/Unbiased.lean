/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Statistics.Completeness.Bounded
public import TauCeti.Statistics.Experiments.Tests
public import TauCeti.Statistics.ExponentialFamily.Basic
public import TauCeti.Statistics.Sufficiency.Basic
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Probability.Kernel.Disintegration.Map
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

* `Real.exists_chord_exp_mul`: an affine function above `t ↦ exp (d t)` on `[c₁, c₂]` and below
  it outside `(c₁, c₂)`.
* `TauCeti.hasDerivAt_integral_mul_exp_mul`: differentiation under the integral sign of
  `η ↦ ∫ g e^{η T} dν` at an interior point of the natural parameter space, for bounded `g`.
* `TauCeti.integral_le_integral_of_two_tail_of_moment_eq`: a function equal to `1` outside
  `[c₁, c₂]` and to `0` inside `(c₁, c₂)` is at least as powerful at every parameter as any test
  with the same size and the same first moment `∫ T ψ` at an interior point `η₀` of the natural
  parameter space.
* `TauCeti.frequently_exponentialFamilyMeasure_eq_zero`: off the interior of the natural parameter
  space the family vanishes at parameters arbitrarily close by.
* `TauCeti.testPower_eq_and_integral_mul_eq_of_unbiased`: a bounded nonnegative unbiased
  function of level `α` for `η = η₀` (for instance a test) has size `α` and `E[T ψ] = α E[T]`
  at `η₀`.
* `TauCeti.isUniformlyMostPowerfulUnbiasedTest_of_two_tail_moment_constraints`: the two-sided
  uniformly most powerful unbiased test.
* `TauCeti.HasTestLevel.isSimilarTest_closure_inter_closure`: an unbiased test whose power is
  continuous on `closure H₀ ∩ closure H₁` is similar there.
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

/-- **Chord of an exponential.** For real `c₁`, `c₂` there is an affine function `t ↦ k₀ + k₁ t`
lying above `t ↦ exp (d t)` on `[c₁, c₂]` and below it outside `(c₁, c₂)`: the chord through the
two endpoints when `c₁ < c₂`, the tangent line at `c₁` when `c₁ = c₂`, and the zero function when
`c₂ < c₁`. -/
theorem Real.exists_chord_exp_mul (d c₁ c₂ : ℝ) :
    ∃ k₀ k₁ : ℝ, ∀ t, (c₁ ≤ t → t ≤ c₂ → exp (d * t) ≤ k₀ + k₁ * t) ∧
      (t ≤ c₁ ∨ c₂ ≤ t → k₀ + k₁ * t ≤ exp (d * t)) := by
  rcases lt_or_ge c₂ c₁ with hc | hc
  · exact ⟨0, 0, fun t ↦ ⟨fun h₁ h₂ ↦ absurd (h₁.trans h₂) hc.not_ge, fun _ ↦ by
      simpa using (exp_pos _).le⟩⟩
  rcases hc.lt_or_eq with hc | rfl
  · set G : ℝ → ℝ := fun t ↦ exp (d * t)
    have hconv : ConvexOn ℝ univ G := convexOn_exp.comp_linearMap (LinearMap.lsmul ℝ ℝ d)
    -- The three-point form of convexity, with non-strict inequalities.
    have h3 {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) (hxz : x < z) :
        (z - x) * G y ≤ (z - y) * G x + (y - x) * G z := by
      rcases hxy.lt_or_eq with hxy | rfl
      · rcases hyz.lt_or_eq with hyz | rfl
        · have := hconv.slope_mono_adjacent (mem_univ x) (mem_univ z) hxy hyz
          rw [div_le_div_iff₀ (by linarith) (by linarith)] at this
          nlinarith
        · nlinarith
      · nlinarith
    have hpos : 0 < c₂ - c₁ := by linarith
    refine ⟨G c₁ - (G c₂ - G c₁) / (c₂ - c₁) * c₁, (G c₂ - G c₁) / (c₂ - c₁), fun t ↦ ?_⟩
    have key : (G c₁ - (G c₂ - G c₁) / (c₂ - c₁) * c₁ + (G c₂ - G c₁) / (c₂ - c₁) * t) *
        (c₂ - c₁) = (c₂ - t) * G c₁ + (t - c₁) * G c₂ := by
      field_simp
      ring
    refine ⟨fun h₁ h₂ ↦ ?_, fun h ↦ ?_⟩
    · rw [← mul_le_mul_iff_of_pos_right hpos, key]
      nlinarith [h3 h₁ h₂ hc]
    · rw [← mul_le_mul_iff_of_pos_right hpos, key]
      rcases h with h | h
      · nlinarith [h3 h hc.le (h.trans_lt hc)]
      · nlinarith [h3 hc.le h (hc.trans_le h)]
  · refine ⟨exp (d * c₁) - d * exp (d * c₁) * c₁, d * exp (d * c₁), fun t ↦ ⟨fun h₁ h₂ ↦ ?_, ?_⟩⟩
    · obtain rfl := le_antisymm h₂ h₁
      linarith
    · intro _
      calc exp (d * c₁) - d * exp (d * c₁) * c₁ + d * exp (d * c₁) * t
          = exp (d * c₁) * (d * (t - c₁) + 1) := by ring
        _ ≤ exp (d * c₁) * exp (d * (t - c₁)) := by gcongr; exact add_one_le_exp _
        _ = exp (d * t) := by rw [← exp_add]; ring_nf

namespace TauCeti

variable {Θ X S : Type*} [MeasurableSpace X]

/-- **Differentiation under the integral sign in the natural parameter.** For a bounded
a.e.-strongly measurable weight `g` and an interior point `η` of the natural parameter space,
`η ↦ ∫ g e^{η T} dν` has derivative `∫ g T e^{η T} dν` at `η`. -/
theorem hasDerivAt_integral_mul_exp_mul {ν : Measure X} {T g : X → ℝ} {η C : ℝ}
    (hη : η ∈ interior (naturalParameterSpace ν T)) (hg : AEStronglyMeasurable g ν)
    (hgC : ∀ x, |g x| ≤ C) :
    HasDerivAt (fun η ↦ ∫ x, g x * exp (η * T x) ∂ν)
      (∫ x, g x * (T x * exp (η * T x)) ∂ν) η := by
  rw [naturalParameterSpace_eq_integrableExpSet] at hη
  -- The nonnegative weight `g + C`, as a density.
  set f : X → NNReal := fun x ↦ (g x + C).toNNReal
  have hC : ∀ x, 0 ≤ g x + C := fun x ↦ by linarith [neg_abs_le (g x), hgC x]
  have hf : AEMeasurable f ν := (hg.aemeasurable.add_const C).real_toNNReal
  have hfg : ∀ x, (f x : ℝ) = g x + C := fun x ↦ Real.coe_toNNReal _ (hC x)
  have hbd : ∀ᵐ x ∂ν, ‖g x + C‖ ≤ 2 * C := ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (hC x)]; linarith [le_abs_self (g x), hgC x]
  have hint (h : X → ℝ) : ∫ x, h x ∂ν.withDensity (fun x ↦ f x) = ∫ x, (g x + C) * h x ∂ν := by
    simp only [integral_withDensity_eq_integral_smul₀ hf, NNReal.smul_def, smul_eq_mul, hfg]
  have hsub : integrableExpSet T ν ⊆ integrableExpSet T (ν.withDensity fun x ↦ f x) := by
    intro t ht
    refine (integrable_withDensity_iff_integrable_smul₀ hf).2 ((ht.const_mul (2 * C)).mono'
      (hf.coe_nnreal_real.aestronglyMeasurable.smul ht.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_))
    rw [NNReal.smul_def, smul_eq_mul, norm_mul, hfg, Real.norm_of_nonneg (hC x),
      Real.norm_of_nonneg (exp_pos _).le]
    gcongr
    linarith [le_abs_self (g x), hgC x]
  have h₁ := hasDerivAt_mgf (interior_mono hsub hη)
  have h₂ := (hasDerivAt_mgf hη).const_mul C
  simp only [mgf, hint] at h₁ h₂
  have hTe : Integrable (fun x ↦ T x * exp (η * T x)) ν := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet hη 1
  have hint₂ : ∀ η' ∈ integrableExpSet T ν,
      ∫ x, g x * exp (η' * T x) ∂ν = ∫ x, (g x + C) * exp (η' * T x) ∂ν -
        C * ∫ x, exp (η' * T x) ∂ν := fun η' hη' ↦ by
    rw [← integral_const_mul, ← integral_sub (hη'.bdd_mul (hg.add_const C) hbd)
      (hη'.const_mul C)]
    simp only [add_mul, add_sub_cancel_right]
  have hderiv := h₁.sub h₂
  rw [← integral_const_mul, ← integral_sub (hTe.bdd_mul (hg.add_const C) hbd)
    (hTe.const_mul C)] at hderiv
  simp only [add_mul, add_sub_cancel_right] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_interior.mem_nhds hη] with η' hη'
  simp only [Pi.sub_apply, mgf, hint]
  exact hint₂ η' (interior_subset hη')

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

omit [MeasurableSpace X] in
/-- A function equal to `1` where `T < c₁` or `c₂ < T` and to `0` where `c₁ < T < c₂` satisfies
the Neyman–Pearson threshold conditions for the objective `e^{a T} e^{d T}` against the
constraint combination `k₀ e^{a T} + k₁ T e^{a T}`, when `k₀ + k₁ t` is a chord of `e^{d t}` over
`[c₁, c₂]`. -/
private lemma two_tail_threshold {T φ : X → ℝ} {c₁ c₂ a d k₀ k₁ : ℝ}
    (hk : ∀ t, (c₁ ≤ t → t ≤ c₂ → exp (d * t) ≤ k₀ + k₁ * t) ∧
      (t ≤ c₁ ∨ c₂ ≤ t → k₀ + k₁ * t ≤ exp (d * t)))
    (htail : ∀ x, (T x < c₁ ∨ c₂ < T x → φ x = 1) ∧ (c₁ < T x ∧ T x < c₂ → φ x = 0)) (x : X) :
    (k₀ * exp (a * T x) + k₁ * (T x * exp (a * T x)) < exp (a * T x) * exp (d * T x) →
      φ x = 1) ∧
    (exp (a * T x) * exp (d * T x) < k₀ * exp (a * T x) + k₁ * (T x * exp (a * T x)) →
      φ x = 0) := by
  have he := exp_pos (a * T x)
  refine ⟨fun h ↦ (htail x).1 ?_, fun h ↦ (htail x).2 ?_⟩
  · by_contra! hT
    nlinarith [(hk (T x)).1 hT.1 hT.2]
  · by_contra! hT
    by_cases h₁ : c₁ < T x
    · nlinarith [(hk (T x)).2 (Or.inr (hT h₁))]
    · nlinarith [(hk (T x)).2 (Or.inl (not_lt.1 h₁))]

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
  simp only [integral_exponentialFamilyMeasure_eq_div, Real.inner_apply] at hsize hmom ⊢
  have hZ₀ := (integral_exp_pos hη₀').ne'
  rw [div_left_inj₀ hZ₀] at hsize hmom
  refine div_le_div_of_nonneg_right ?_ (integral_nonneg fun _ ↦ (exp_pos _).le)
  have hc (g : X → ℝ) (η' : ℝ) : ∫ x, exp (η' * T x) * g x ∂ν = ∫ x, g x * exp (η' * T x) ∂ν :=
    integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  simp only [hc] at hsize ⊢
  by_cases hφi : Integrable (fun x ↦ φ x * exp (η₀ * T x)) ν
  swap
  · -- Junk case: `φ` has no integrals, so `ψ` has size `0` and vanishes almost everywhere.
    rw [integral_undef hφi] at hsize
    rw [integral_undef fun h ↦ hφi (integrable_mul_exp_mul_of_abs_le_one hT hfree hη₀m h)]
    have hψ0 := (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg (hψ.nonneg x)
      (exp_pos _).le) (by simpa only [mul_comm] using hψ.integrable_mul hη₀')).1 hsize
    refine (integral_eq_zero_of_ae (hψ0.mono fun x hx ↦ ?_)).le
    simp only [Pi.zero_apply, mul_eq_zero, exp_ne_zero, or_false] at hx
    simp [hx]
  obtain ⟨k₀, k₁, hk⟩ := exists_chord_exp_mul (η - η₀) c₁ c₂
  have hfac (x : X) : exp (η * T x) = exp (η₀ * T x) * exp ((η - η₀) * T x) := by
    rw [← exp_add]; ring_nf
  refine integral_le_of_generalized_neyman_pearson ν (fun x ↦ exp (η * T x))
    ![fun x ↦ exp (η₀ * T x), fun x ↦ T x * exp (η₀ * T x)] ![k₀, k₁]
    (by simpa only [mem_naturalParameterSpace, Real.inner_apply] using hη)
    (fun i ↦ by fin_cases i; exacts [hη₀', hTe]) φ ψ
    (fun i ↦ by
      fin_cases i; exacts [hφi, integrable_mul_mul_exp_mul_of_abs_le_one hT hfree hφi hTe])
    hψ (ae_of_all _ fun x ↦ ?_) ?_
  · simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hfac x] using
      two_tail_threshold hk htail x
  · have e₂ (g : X → ℝ) : ∫ x, g x * (T x * exp (η₀ * T x)) ∂ν =
        ∫ x, exp (η₀ * T x) * (T x * g x) ∂ν :=
      integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e₂, hsize, hmom,
      le_refl]

/-- Off the interior of the natural parameter space, a real exponential family vanishes at
parameters arbitrarily close to the given one: the natural parameter space is an interval, and the
exponential family is the zero measure outside it. -/
theorem frequently_exponentialFamilyMeasure_eq_zero {ν : Measure X} {T : X → ℝ} {η₀ : ℝ}
    (h : η₀ ∉ interior (naturalParameterSpace ν T)) :
    ∃ᶠ η in 𝓝[≠] η₀, exponentialFamilyMeasure ν T η = 0 := by
  refine Frequently.mono (fun hS ↦ h ?_) fun η (hη : η ∉ naturalParameterSpace ν T) ↦ by
    rw [mem_naturalParameterSpace] at hη
    rw [exponentialFamilyMeasure_def, tilted_of_not_integrable hη]
  simp only [not_not] at hS
  obtain ⟨a, haS, ha⟩ := ((hS.filter_mono (nhdsLT_le_nhdsNE η₀)).and self_mem_nhdsWithin).exists
  obtain ⟨b, hbS, hb⟩ := ((hS.filter_mono (nhdsGT_le_nhdsNE η₀)).and self_mem_nhdsWithin).exists
  exact mem_interior_iff_mem_nhds.2 (mem_of_superset (Icc_mem_nhds ha hb)
    ((convex_iff_ordConnected.1 (convex_naturalParameterSpace ν T)).out haS hbS))

/-- **Unbiased tests in an exponential family.** A bounded nonnegative a.e.-strongly measurable
`ψ` (for instance a test) whose power is at most `α` at `η₀` and at least `α` at every `η ≠ η₀`
near `η₀` has power exactly `α` at `η₀` and satisfies `E[T ψ] = α E[T]` there. At an interior
point of the natural parameter space, its power function has a local minimum, hence a zero
derivative, at `η₀`; otherwise `α = 0`. -/
theorem testPower_eq_and_integral_mul_eq_of_unbiased {ν : Measure X} {T : X → ℝ} {η₀ α : ℝ}
    {ψ : X → ℝ} (hψm : AEStronglyMeasurable ψ ν) (hψ₀ : ∀ x, 0 ≤ ψ x) {C : ℝ}
    (hψC : ∀ x, |ψ x| ≤ C)
    (hlev : testPower (exponentialFamilyMeasure ν T) ψ η₀ ≤ α)
    (hunb : ∀ᶠ η in 𝓝[≠] η₀, α ≤ testPower (exponentialFamilyMeasure ν T) ψ η) :
    testPower (exponentialFamilyMeasure ν T) ψ η₀ = α ∧
      ∫ x, T x * ψ x ∂exponentialFamilyMeasure ν T η₀ =
        α * ∫ x, T x ∂exponentialFamilyMeasure ν T η₀ := by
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
    have h0 : 0 ≤ testPower (exponentialFamilyMeasure ν T) ψ η₀ :=
      (testPower_def _ ψ η₀).symm ▸ integral_nonneg hψ₀
    obtain rfl : α = 0 := by linarith
    refine ⟨le_antisymm hlev h0, ?_⟩
    have hβ := le_antisymm hlev h0
    rw [testPower_def, integral_eq_zero_iff_of_nonneg hψ₀ (Integrable.of_bound (hψm.mono_ac
      (by rw [exponentialFamilyMeasure_def]; exact tilted_absolutelyContinuous _ _)) C
      (ae_of_all _ hψC))] at hβ
    rw [zero_mul, integral_eq_zero_of_ae (hβ.mono fun x hx ↦ by simp [hx])]
  have hpow (η : ℝ) : testPower (exponentialFamilyMeasure ν T) ψ η =
      (∫ x, ψ x * exp (η * T x) ∂ν) / mgf T ν η := by
    simp only [testPower_def, integral_exponentialFamilyMeasure_eq_div, Real.inner_apply, mgf]
    simp only [mul_comm (exp _)]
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
  have hM' : ∫ x, ψ x * (T x * exp (η₀ * T x)) ∂ν = α * ∫ x, T x * exp (η₀ * T x) ∂ν := by
    rcases hzero with h | h
    · rw [hM₀] at h
      exact mul_right_cancel₀ hZ₀ (by linarith)
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) hZ₀
  refine ⟨hβ₀, ?_⟩
  simp only [integral_exponentialFamilyMeasure_eq_div, Real.inner_apply]
  rw [show ∫ x, exp (η₀ * T x) * (T x * ψ x) ∂ν = ∫ x, ψ x * (T x * exp (η₀ * T x)) ∂ν from
    integral_congr_ae (ae_of_all _ fun x ↦ by ring), hM',
    show ∫ x, exp (η₀ * T x) * T x ∂ν = ∫ x, T x * exp (η₀ * T x) ∂ν from
    integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _), mul_div_assoc]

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
  have hφ : IsStatisticalTest φ := by
    refine .mk (Measurable.ite ((measurableSet_lt hT measurable_const).union
      (measurableSet_lt measurable_const hT)) measurable_const
      (Measurable.ite (measurableSet_eq_fun hT measurable_const) measurable_const
        (Measurable.ite (measurableSet_eq_fun hT measurable_const) measurable_const
          measurable_const))) fun x ↦ ?_
    simp only [φ]
    split_ifs <;> first | assumption | simp
  have htail (x : X) : (T x < c₁ ∨ c₂ < T x → φ x = 1) ∧ (c₁ < T x ∧ T x < c₂ → φ x = 0) :=
    ⟨fun h ↦ by simp only [φ, h, ite_true], fun h ↦ by
      simp only [φ, h.1.ne', h.2.ne, not_lt.2 h.1.le, not_lt.2 h.2.le, or_self, ite_false]⟩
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
      hψ.isStatisticalTest.measurable.aestronglyMeasurable hψ.isStatisticalTest.nonneg
      hψ.isStatisticalTest.abs_le_one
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
