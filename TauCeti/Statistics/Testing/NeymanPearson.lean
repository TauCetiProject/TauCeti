/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Copyright (c) 2026 Zixiao Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Zixiao Wang, Rajarshi Mukherjee
-/
module

public import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
public import TauCeti.Statistics.Experiments.Density
public import TauCeti.Statistics.Experiments.Tests
import TauCeti.Statistics.Testing.Threshold

/-!
# The Neyman–Pearson lemma

For testing a simple null hypothesis `P₀` against a simple alternative `P₁` dominated by a
common measure `μ` with densities `f₀` and `f₁`, a Neyman–Pearson test rejects when `f₁ > k f₀`,
accepts when `f₁ < k f₀`, and randomizes on the boundary `{f₁ = k f₀}` to achieve a prescribed
size `α ∈ (0, 1)`. Such a test exists for a probability null `P₀` and finite alternative `P₁`,
and maximizes power among all tests of level `α`; conversely, for finite measures `P₀` and `P₁`,
any level-`α` test at least as powerful as a Neyman–Pearson test must agree `μ`-almost everywhere
with it off `{f₁ = k f₀}`, and must have size `α` unless its power under `P₁` equals
`P₁.real univ` (`1` when `P₁` is a probability measure).

More generally, with `μ`-integrable objective `f₀` and constraint functions `fᵢ` and signed
multipliers `kᵢ`, any test `φ` rejecting on `{f₀ > ∑ kᵢ fᵢ}` and accepting on `{f₀ < ∑ kᵢ fᵢ}`
maximizes `∫ ψ f₀ dμ` among tests `ψ` satisfying `∑ kᵢ ∫ ψ fᵢ dμ ≤ ∑ kᵢ ∫ φ fᵢ dμ`.

In the Bayes / sum-of-errors formulation without a separate reference measure `μ`, for two finite
measures `P` and `Q`, error weight `t > 0`, and boundary randomization `η ∈ [0, 1]`, the
likelihood ratio `TauCeti.NeymanPearson.npLikelihoodRatio P Q` (in
`TauCeti/MeasureTheory/Measure/Decomposition/RNDeriv.lean`) is taken with respect to `P + Q`, and
`npTest P Q t η` minimizes the weighted sum of Type I and Type II errors
`TauCeti.NeymanPearson.npSumError P Q t T = ∫ T dP + t ∫ (1 - T) dQ` (in
`TauCeti/Statistics/Experiments/Tests.lean`) over `{T | IsStatisticalTest T}`.

## Main definitions

* `TauCeti.NeymanPearson.npTest P Q t η`: the test rejecting where
  `(dP / d(P + Q)).toReal = 0` or `npLikelihoodRatio P Q` exceeds `t⁻¹`, randomizing with weight
  `η` at `t⁻¹`, and accepting otherwise.

## Main results

* `TauCeti.integral_le_of_generalized_neyman_pearson`: the generalized Neyman–Pearson lemma for
  `μ`-integrable objective and constraint functions with signed multipliers.
* `TauCeti.integral_le_of_neyman_pearson`: power comparison for a supplied test satisfying the
  Neyman–Pearson threshold conditions.
* `TauCeti.exists_neyman_pearson_test`: existence and optimality of a level-`α` Neyman–Pearson
  test for `α ∈ (0, 1)` (probability `P₀` and finite `P₁`).
* `TauCeti.ae_eq_off_boundary_of_most_powerful`: necessity of the Neyman–Pearson form on
  `{f₁ ≠ k f₀}` and exact size `α` when power under `P₁` is strictly less than `P₁.real univ`
  (for finite `P₀` and `P₁`).
* `TauCeti.NeymanPearson.neyman_pearson`: for finite `P` and `Q`, `t > 0`, and `η ∈ [0, 1]`,
  `npTest P Q t η` minimizes `npSumError P Q t` over `{T | IsStatisticalTest T}`.

## References

* T. S. Ferguson, *Mathematical Statistics: A Decision Theoretic Approach*, Academic Press (1967),
  Neyman–Pearson Lemma (a)–(b), p. 201.
* J. Pfanzagl, *Parametric Statistical Theory*, de Gruyter (1994), Lemma 4.3.3, pp. 133–134, and
  Lemma 4.3.12, p. 135.
* M. J. Schervish, *Theory of Statistics*, Springer (1995), Theorem 3.87 (p. 175), Proposition 3.91
  (p. 178), Lemma 4.45 (p. 234), and Lemma 4.78 (p. 247).
* Y. Ingster and I. A. Suslina, *Nonparametric Goodness-of-Fit Testing under Gaussian Models*,
  Springer (2012).
* The sum-of-errors formalization (`TauCeti.NeymanPearson.npTest` and
  `TauCeti.NeymanPearson.neyman_pearson`, together with `npLikelihoodRatio` in
  `TauCeti/MeasureTheory/Measure/Decomposition/RNDeriv.lean` and `npSumError` in
  `TauCeti/Statistics/Experiments/Tests.lean`) is adapted from Zixiao Wang and Rajarshi
  Mukherjee's [Mathlib PR #39791](https://github.com/leanprover-community/mathlib4/pull/39791),
  copyright (c) 2026 Zixiao Wang, licensed under Apache 2.0.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- Pointwise Neyman–Pearson sign inequality: if `u` is `1` when `b < a` and `0` when `a < b`,
then `0 ≤ (u - v) * (a - b)` for any `v ∈ [0, 1]`. -/
private lemma np_pointwise_nonneg {u v a b : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1)
    (hab : (b < a → u = 1) ∧ (a < b → u = 0)) : 0 ≤ (u - v) * (a - b) := by
  rcases lt_trichotomy b a with h | h | h
  · exact mul_nonneg (sub_nonneg.2 (hv₁.trans_eq (hab.1 h).symm)) (sub_pos.2 h).le
  · simp [h]
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 ((hab.2 h).symm ▸ hv₀)) (sub_neg.2 h).le

/-- Real-valued specialization of `HasDensity.integral_eq` with product order `g x * f x`. -/
private lemma hasDensity_integral_mul_eq {P μ : Measure X} {f : X → ℝ}
    (h : HasDensity P μ f) (g : X → ℝ) :
    ∫ x, g x ∂P = ∫ x, g x * f x ∂μ := by
  simpa only [smul_eq_mul, mul_comm] using h.integral_eq g

/-- Integrability of `(φ - ψ) * f` for tests `φ`, `ψ` and integrable `f`. -/
private lemma integrable_sub_mul {μ : Measure X} {f φ ψ : X → ℝ} (hf : Integrable f μ)
    (hφ : IsStatisticalTest φ) (hψ : IsStatisticalTest ψ) :
    Integrable (fun x ↦ (φ x - ψ x) * f x) μ := by
  have h : (fun x ↦ (φ x - ψ x) * f x) = (fun x ↦ φ x * f x) - fun x ↦ ψ x * f x :=
    funext fun x ↦ sub_mul _ _ _
  rw [h]
  exact (hφ.integrable_mul hf).sub (hψ.integrable_mul hf)

/-- Difference of test integrals against an integrable function `f`. -/
private lemma integral_sub_mul_eq (μ : Measure X) {f φ ψ : X → ℝ} (hf : Integrable f μ)
    (hφ : IsStatisticalTest φ) (hψ : IsStatisticalTest ψ) :
    ∫ x, (φ x - ψ x) * f x ∂μ = ∫ x, φ x * f x ∂μ - ∫ x, ψ x * f x ∂μ := by
  simp_rw [sub_mul]
  exact integral_sub (hφ.integrable_mul hf) (hψ.integrable_mul hf)

/-- Integral expansion of `(φ - ψ) * (f₀ - ∑ i, k i * f i)` for two tests `φ` and `ψ`. -/
private lemma integral_sub_mul_sub_sum (μ : Measure X) {ι : Type*} [Fintype ι]
    {f₀ : X → ℝ} {f : ι → X → ℝ} (k : ι → ℝ) (hf₀ : Integrable f₀ μ)
    (hf : ∀ i, Integrable (f i) μ) {φ ψ : X → ℝ}
    (hφ : IsStatisticalTest φ) (hψ : IsStatisticalTest ψ) :
    ∫ x, (φ x - ψ x) * (f₀ x - ∑ i, k i * f i x) ∂μ =
      (∫ x, φ x * f₀ x ∂μ - ∫ x, ψ x * f₀ x ∂μ) -
        ∑ i, k i * (∫ x, φ x * f i x ∂μ - ∫ x, ψ x * f i x ∂μ) := by
  have hii (i : ι) : Integrable (fun x ↦ k i * ((φ x - ψ x) * f i x)) μ :=
    (integrable_sub_mul (hf i) hφ hψ).const_mul (k i)
  have hrew (x : X) : (φ x - ψ x) * (f₀ x - ∑ i, k i * f i x) =
      (φ x - ψ x) * f₀ x - ∑ i, k i * ((φ x - ψ x) * f i x) := by
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hrew]
  rw [integral_sub (integrable_sub_mul hf₀ hφ hψ) (integrable_finsetSum _ fun i _ ↦ hii i),
    integral_finsetSum _ fun i _ ↦ hii i, integral_sub_mul_eq μ hf₀ hφ hψ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_sub_mul_eq μ (hf i) hφ hψ]

/-- Ratio threshold test rejecting when `f₀ x = 0` and delegating to `thresholdTest` otherwise. -/
private def ratioThresholdTest (f₀ f₁ : X → ℝ) (k γ : ℝ) (x : X) : ℝ :=
  if f₀ x = 0 then 1 else thresholdTest (fun x ↦ f₁ x / f₀ x) k γ x

private lemma measurable_ratioThresholdTest {f₀ f₁ : X → ℝ} (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (k γ : ℝ) : Measurable (ratioThresholdTest f₀ f₁ k γ) :=
  Measurable.ite (hf₀ (measurableSet_singleton 0)) measurable_const
    (measurable_thresholdTest (hf₁.div hf₀) k γ)

omit [MeasurableSpace X] in
private lemma ratioThresholdTest_mem_Icc (f₀ f₁ : X → ℝ) (k : ℝ) {γ : ℝ}
    (hγ : γ ∈ Icc (0 : ℝ) 1) (x : X) :
    ratioThresholdTest f₀ f₁ k γ x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : f₀ x = 0
  · simp [ratioThresholdTest, hx]
  · simp [ratioThresholdTest, hx, thresholdTest_mem_Icc hγ x]

private lemma isStatisticalTest_ratioThresholdTest {f₀ f₁ : X → ℝ} (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (k : ℝ) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    IsStatisticalTest (ratioThresholdTest f₀ f₁ k γ) :=
  .mk (measurable_ratioThresholdTest hf₀ hf₁ k γ) (ratioThresholdTest_mem_Icc f₀ f₁ k hγ)

omit [MeasurableSpace X] in
private lemma ratioThresholdTest_threshold {f₀ f₁ : X → ℝ} (k γ : ℝ) {x : X}
    (hx₀ : 0 ≤ f₀ x) (hx₁ : 0 ≤ f₁ x) :
    (k * f₀ x < f₁ x → ratioThresholdTest f₀ f₁ k γ x = 1) ∧
      (f₁ x < k * f₀ x → ratioThresholdTest f₀ f₁ k γ x = 0) := by
  by_cases h0 : f₀ x = 0
  · refine ⟨fun _ ↦ by simp [ratioThresholdTest, h0], fun hlt ↦ ?_⟩
    simp only [h0, mul_zero] at hlt
    exact absurd hlt hx₁.not_gt
  · have hx₀pos : 0 < f₀ x := lt_of_le_of_ne hx₀ (Ne.symm h0)
    refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_⟩
    · simp [ratioThresholdTest, h0, (lt_div_iff₀ hx₀pos).2 hgt]
    · simp [ratioThresholdTest, h0, (div_lt_iff₀ hx₀pos).2 hlt]

/-! ### The generalized and constrained Neyman–Pearson lemmas -/

/-- **Generalized Neyman–Pearson lemma.** For `μ`-integrable objective `f₀` and constraint
functions `fᵢ`, if a test `φ` rejects where `f₀ > ∑ kᵢ fᵢ` and accepts where `f₀ < ∑ kᵢ fᵢ`
almost everywhere with respect to `μ`, then `∫ ψ f₀ dμ ≤ ∫ φ f₀ dμ` for every test `ψ`
satisfying `∑ kᵢ ∫ ψ fᵢ dμ ≤ ∑ kᵢ ∫ φ fᵢ dμ`. -/
theorem integral_le_of_generalized_neyman_pearson {ι : Type*} [Fintype ι] (μ : Measure X)
    (f₀ : X → ℝ) (f : ι → X → ℝ) (k : ι → ℝ) (hf₀ : Integrable f₀ μ)
    (hf : ∀ i, Integrable (f i) μ) (φ ψ : X → ℝ) (hφ : IsStatisticalTest φ)
    (hψ : IsStatisticalTest ψ)
    (hthreshold : ∀ᵐ x ∂μ, ((∑ i, k i * f i x) < f₀ x → φ x = 1) ∧
      (f₀ x < ∑ i, k i * f i x → φ x = 0))
    (hconstraints : ∑ i, k i * ∫ x, ψ x * f i x ∂μ ≤ ∑ i, k i * ∫ x, φ x * f i x ∂μ) :
    ∫ x, ψ x * f₀ x ∂μ ≤ ∫ x, φ x * f₀ x ∂μ := by
  have hint_pos : 0 ≤ ∫ x, (φ x - ψ x) * (f₀ x - ∑ i, k i * f i x) ∂μ :=
    integral_nonneg_of_ae (hthreshold.mono fun x hx ↦
      np_pointwise_nonneg (hψ.nonneg x) (hψ.le_one x) hx)
  have hid := integral_sub_mul_sub_sum μ k hf₀ hf hφ hψ
  have hsum : ∑ i, k i * (∫ x, φ x * f i x ∂μ - ∫ x, ψ x * f i x ∂μ) =
      ∑ i, k i * ∫ x, φ x * f i x ∂μ - ∑ i, k i * ∫ x, ψ x * f i x ∂μ := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- **Neyman–Pearson power comparison.** Given finite measures `P₀` and `P₁` with densities `f₀`
and `f₁` with respect to `μ` and a threshold `k : ℝ`, any test `φ` rejecting `μ`-almost
everywhere on `{k * f₀ < f₁}` and accepting `μ`-almost everywhere on `{f₁ < k * f₀}` maximizes
`∫ ψ dP₁` among all tests `ψ` with `∫ ψ dP₀ ≤ ∫ φ dP₀`. -/
theorem integral_le_of_neyman_pearson (P₀ P₁ μ : Measure X) [IsFiniteMeasure P₀]
    [IsFiniteMeasure P₁] {f₀ f₁ : X → ℝ} (h₀ : HasDensity P₀ μ f₀)
    (h₁ : HasDensity P₁ μ f₁) {k : ℝ} {φ ψ : X → ℝ}
    (hφ : IsStatisticalTest φ) (hψ : IsStatisticalTest ψ)
    (hnp : ∀ᵐ x ∂μ, (k * f₀ x < f₁ x → φ x = 1) ∧ (f₁ x < k * f₀ x → φ x = 0))
    (hsize : ∫ x, ψ x ∂P₀ ≤ ∫ x, φ x ∂P₀) :
    ∫ x, ψ x ∂P₁ ≤ ∫ x, φ x ∂P₁ := by
  by_cases hk : 0 ≤ k
  · rw [hasDensity_integral_mul_eq h₁ ψ, hasDensity_integral_mul_eq h₁ φ]
    refine integral_le_of_generalized_neyman_pearson μ f₁ (fun _ : Unit ↦ f₀)
      (fun _ : Unit ↦ k) h₁.integrable (fun _ ↦ h₀.integrable) φ ψ hφ hψ ?_ ?_
    · simpa only [Finset.univ_unique, Finset.sum_singleton] using hnp
    · simp only [Finset.univ_unique, Finset.sum_singleton, ← hasDensity_integral_mul_eq h₀]
      exact mul_le_mul_of_nonneg_left hsize hk
  · have hφ1 : φ =ᵐ[P₁] fun _ ↦ 1 := by
      filter_upwards [h₁.ae_pos, h₁.absolutelyContinuous h₀.ae_nonneg,
        h₁.absolutelyContinuous hnp] with x hx₁ hx₀ hxnp
      exact hxnp.1 (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (not_le.1 hk).le hx₀) hx₁)
    rw [integral_congr_ae hφ1]
    exact integral_mono (hψ.integrable P₁) (integrable_const 1) hψ.le_one

/-- **The Neyman–Pearson lemma (existence and optimality).** Given a probability measure `P₀`
and a finite measure `P₁` with densities `f₀`, `f₁` with respect to `μ`, and `α ∈ (0, 1)`, there
exist a threshold `k ≥ 0` and a test `φ` of size `α` under `P₀` that rejects `μ`-almost
everywhere on `{k * f₀ < f₁}`, accepts `μ`-almost everywhere on `{f₁ < k * f₀}`, and maximizes
`∫ ψ dP₁` among all tests `ψ` with `∫ ψ dP₀ ≤ α`. -/
theorem exists_neyman_pearson_test (P₀ P₁ μ : Measure X) [IsProbabilityMeasure P₀]
    [IsFiniteMeasure P₁] (f₀ f₁ : X → ℝ) (h₀ : HasDensity P₀ μ f₀)
    (h₁ : HasDensity P₁ μ f₁) (α : ℝ) (hα : α ∈ Ioo 0 1) :
    ∃ k : ℝ, 0 ≤ k ∧ ∃ φ : X → ℝ, IsStatisticalTest φ ∧ ∫ x, φ x ∂P₀ = α ∧
      (∀ᵐ x ∂μ, (k * f₀ x < f₁ x → φ x = 1) ∧ (f₁ x < k * f₀ x → φ x = 0)) ∧
      ∀ ψ, IsStatisticalTest ψ → ∫ x, ψ x ∂P₀ ≤ α → ∫ x, ψ x ∂P₁ ≤ ∫ x, φ x ∂P₁ := by
  let T : X → ℝ := fun x ↦ f₁ x / f₀ x
  have hT : Measurable T := h₁.measurable.div h₀.measurable
  let k : ℝ := (P₀.map T).quantile (1 - α)
  obtain ⟨γ, hγ, hγint⟩ :=
    exists_integral_thresholdTest_quantile_eq (P := P₀) hT.aemeasurable hα
  have hk : 0 ≤ k := by
    have hT_nonneg : ∀ᵐ x ∂P₀, 0 ≤ T x := by
      filter_upwards [h₀.ae_pos, h₀.absolutelyContinuous h₁.ae_nonneg] with x hx₀ hx₁
      exact div_nonneg hx₁ hx₀.le
    have hmap_nonneg : ∀ᵐ y ∂(P₀.map T), y ∈ Ici (0 : ℝ) :=
      (ae_map_iff hT.aemeasurable measurableSet_Ici).2 hT_nonneg
    exact ordConnected_Ici.quantile_mem hmap_nonneg (sub_pos.2 hα.2) (sub_lt_self 1 hα.1)
  let φ : X → ℝ := ratioThresholdTest f₀ f₁ k γ
  have hφ_test : IsStatisticalTest φ :=
    isStatisticalTest_ratioThresholdTest h₀.measurable h₁.measurable k hγ
  have hφ_size : ∫ x, φ x ∂P₀ = α := by
    have hae : φ =ᵐ[P₀] thresholdTest T k γ := by
      filter_upwards [h₀.ae_pos] with x hx
      simp [φ, ratioThresholdTest, T, hx.ne']
    exact (integral_congr_ae hae).trans hγint
  have hnp :
      ∀ᵐ x ∂μ, (k * f₀ x < f₁ x → φ x = 1) ∧ (f₁ x < k * f₀ x → φ x = 0) := by
    filter_upwards [h₀.ae_nonneg, h₁.ae_nonneg] with x hx₀ hx₁
    exact ratioThresholdTest_threshold k γ hx₀ hx₁
  refine ⟨k, hk, φ, hφ_test, hφ_size, hnp, fun ψ hψ hψα ↦ ?_⟩
  exact integral_le_of_neyman_pearson P₀ P₁ μ h₀ h₁ hφ_test hψ hnp (hψα.trans_eq hφ_size.symm)

/-- **The Neyman–Pearson lemma (necessity).** For finite measures `P₀` and `P₁`, every level-`α`
test `ψ` that is at least as powerful under `P₁` as a Neyman–Pearson test `φ` (with threshold
`k ≥ 0` and size `α` under `P₀`) agrees with `φ` `μ`-almost everywhere off `{f₁ = k * f₀}`, and
has size `α` under `P₀` unless its power under `P₁` equals `P₁.real univ` (`1` when `P₁` is a
probability measure). -/
theorem ae_eq_off_boundary_of_most_powerful (P₀ P₁ μ : Measure X) [IsFiniteMeasure P₀]
    [IsFiniteMeasure P₁] (f₀ f₁ : X → ℝ) (h₀ : HasDensity P₀ μ f₀)
    (h₁ : HasDensity P₁ μ f₁) (α : ℝ) (k : ℝ) (hk : 0 ≤ k) (φ : X → ℝ)
    (hφ : IsStatisticalTest φ) (hsize : ∫ x, φ x ∂P₀ = α)
    (hnp : ∀ᵐ x ∂μ, (k * f₀ x < f₁ x → φ x = 1) ∧ (f₁ x < k * f₀ x → φ x = 0))
    (ψ : X → ℝ) (hψ : IsStatisticalTest ψ) (hψα : ∫ x, ψ x ∂P₀ ≤ α)
    (hmp : ∫ x, φ x ∂P₁ ≤ ∫ x, ψ x ∂P₁) :
    (∀ᵐ x ∂μ, f₁ x ≠ k * f₀ x → ψ x = φ x) ∧
      (∫ x, ψ x ∂P₁ < P₁.real univ → ∫ x, ψ x ∂P₀ = α) := by
  have hgnn : ∀ᵐ x ∂μ, 0 ≤ (φ x - ψ x) * (f₁ x - k * f₀ x) :=
    hnp.mono fun x hx ↦ np_pointwise_nonneg (hψ.nonneg x) (hψ.le_one x) hx
  have hint_g : Integrable (fun x ↦ (φ x - ψ x) * (f₁ x - k * f₀ x)) μ :=
    integrable_sub_mul (h₁.integrable.sub (h₀.integrable.const_mul k)) hφ hψ
  have hid : ∫ x, (φ x - ψ x) * (f₁ x - k * f₀ x) ∂μ =
      (∫ x, φ x ∂P₁ - ∫ x, ψ x ∂P₁) - k * (∫ x, φ x ∂P₀ - ∫ x, ψ x ∂P₀) := by
    have hsub := integral_sub_mul_sub_sum μ (fun _ : Unit ↦ k) h₁.integrable
      (fun _ ↦ h₀.integrable) hφ hψ
    simpa only [Finset.univ_unique, Finset.sum_singleton, ← hasDensity_integral_mul_eq h₁,
      ← hasDensity_integral_mul_eq h₀] using hsub
  have hnonneg_int : 0 ≤ ∫ x, (φ x - ψ x) * (f₁ x - k * f₀ x) ∂μ :=
    integral_nonneg_of_ae hgnn
  have hk_term : 0 ≤ k * (∫ x, φ x ∂P₀ - ∫ x, ψ x ∂P₀) :=
    mul_nonneg hk (sub_nonneg.2 (hψα.trans_eq hsize.symm))
  have hint_zero : ∫ x, (φ x - ψ x) * (f₁ x - k * f₀ x) ∂μ = 0 := by
    linarith
  have hae_zero : ∀ᵐ x ∂μ, (φ x - ψ x) * (f₁ x - k * f₀ x) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hgnn hint_g).1 hint_zero
  refine ⟨hae_zero.mono fun x hx hne ↦ ?_, fun hlt ↦ ?_⟩
  · have hsub : φ x - ψ x = 0 := (mul_eq_zero.1 hx).resolve_right (sub_ne_zero.2 hne)
    linarith
  · rcases hk.eq_or_lt with rfl | hk_pos
    · have hφ1 : φ =ᵐ[P₁] fun _ ↦ 1 := by
        filter_upwards [h₁.ae_pos, h₁.absolutelyContinuous hnp] with x hx₁ hxnp
        exact hxnp.1 (by simpa using hx₁)
      have hφ_pow : ∫ x, φ x ∂P₁ = P₁.real univ := by
        rw [integral_congr_ae hφ1, integral_const, smul_eq_mul, mul_one]
      linarith
    · have hk_mul_zero : k * (∫ x, φ x ∂P₀ - ∫ x, ψ x ∂P₀) = 0 := by linarith
      have hdiff : ∫ x, φ x ∂P₀ - ∫ x, ψ x ∂P₀ = 0 :=
        (mul_eq_zero.1 hk_mul_zero).resolve_left hk_pos.ne'
      linarith

/-! ### Sum-of-errors formulation -/

namespace NeymanPearson

variable (P Q : Measure X)

/-- The Neyman–Pearson test of `P` against `Q` at threshold `t⁻¹` with boundary randomization
`η`: reject (`1`) where `(dP / d(P + Q)).toReal = 0` or `t⁻¹ < npLikelihoodRatio P Q x`,
randomize with `η` where `npLikelihoodRatio P Q x = t⁻¹` (with positive denominator), and accept
(`0`) elsewhere. -/
def npTest (t η : ℝ) : X → ℝ := fun x ↦
  if (P.rnDeriv (P + Q) x).toReal = 0 then 1
  else thresholdTest (npLikelihoodRatio P Q) t⁻¹ η x

/-- Unfolding lemma for `TauCeti.NeymanPearson.npTest`. -/
theorem npTest_apply (t η : ℝ) (x : X) :
    npTest P Q t η x =
      if (P.rnDeriv (P + Q) x).toReal = 0 then 1
      else thresholdTest (npLikelihoodRatio P Q) t⁻¹ η x := (rfl)

/-- On `{x | (P.rnDeriv (P + Q) x).toReal = 0}`, `npTest` always rejects (`1`). -/
@[simp]
theorem npTest_of_toReal_rnDeriv_eq_zero {t η : ℝ} {x : X}
    (h : (P.rnDeriv (P + Q) x).toReal = 0) : npTest P Q t η x = 1 := by
  simp [npTest_apply, h]

/-- Where the likelihood ratio strictly exceeds `t⁻¹`, `npTest` rejects (`1`). -/
@[simp]
theorem npTest_of_lt {t η : ℝ} {x : X} (h : t⁻¹ < npLikelihoodRatio P Q x) :
    npTest P Q t η x = 1 := by
  by_cases hp : (P.rnDeriv (P + Q) x).toReal = 0
  · exact npTest_of_toReal_rnDeriv_eq_zero P Q hp
  · simp [npTest_apply, hp, thresholdTest_of_lt h]

/-- On the boundary `npLikelihoodRatio P Q x = t⁻¹` with positive denominator, `npTest`
randomizes with weight `η`. -/
@[simp]
theorem npTest_of_eq {t η : ℝ} {x : X} (hp : (P.rnDeriv (P + Q) x).toReal ≠ 0)
    (h : npLikelihoodRatio P Q x = t⁻¹) : npTest P Q t η x = η := by
  simp [npTest_apply, hp, thresholdTest_of_eq h]

/-- Below the threshold `npLikelihoodRatio P Q x < t⁻¹` with positive denominator, `npTest`
accepts (`0`). -/
@[simp]
theorem npTest_of_gt {t η : ℝ} {x : X} (hp : (P.rnDeriv (P + Q) x).toReal ≠ 0)
    (h : npLikelihoodRatio P Q x < t⁻¹) : npTest P Q t η x = 0 := by
  simp [npTest_apply, hp, thresholdTest_of_gt h]

private lemma npTest_eq_ratioThresholdTest (t η : ℝ) :
    npTest P Q t η = ratioThresholdTest
      (fun x ↦ (P.rnDeriv (P + Q) x).toReal)
      (fun x ↦ (Q.rnDeriv (P + Q) x).toReal) t⁻¹ η := by
  have hlr : npLikelihoodRatio P Q =
      fun x ↦ (Q.rnDeriv (P + Q) x).toReal / (P.rnDeriv (P + Q) x).toReal :=
    funext (npLikelihoodRatio_apply P Q)
  funext x
  simp [npTest_apply, ratioThresholdTest, hlr]

/-- Where `(P.rnDeriv (P + Q) x).toReal < t * (Q.rnDeriv (P + Q) x).toReal`, `npTest` rejects
(`1`). -/
@[simp]
theorem npTest_of_toReal_rnDeriv_lt_mul {t η : ℝ} {x : X}
    (h : (P.rnDeriv (P + Q) x).toReal < t * (Q.rnDeriv (P + Q) x).toReal) :
    npTest P Q t η x = 1 := by
  have ht : 0 < t := by
    by_contra! ht0
    have hmul : t * (Q.rnDeriv (P + Q) x).toReal ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg ht0 ENNReal.toReal_nonneg
    linarith [ENNReal.toReal_nonneg (a := P.rnDeriv (P + Q) x)]
  have h' : t⁻¹ * (P.rnDeriv (P + Q) x).toReal < (Q.rnDeriv (P + Q) x).toReal := by
    rwa [inv_mul_lt_iff₀ ht]
  rw [npTest_eq_ratioThresholdTest]
  exact (ratioThresholdTest_threshold
    (f₀ := fun x ↦ (P.rnDeriv (P + Q) x).toReal)
    (f₁ := fun x ↦ (Q.rnDeriv (P + Q) x).toReal)
    t⁻¹ η ENNReal.toReal_nonneg ENNReal.toReal_nonneg).1 h'

/-- For `t > 0`, where `t * (Q.rnDeriv (P + Q) x).toReal < (P.rnDeriv (P + Q) x).toReal`,
`npTest` accepts (`0`). -/
@[simp]
theorem npTest_of_mul_lt_toReal_rnDeriv {t η : ℝ} {x : X} (ht : 0 < t)
    (h : t * (Q.rnDeriv (P + Q) x).toReal < (P.rnDeriv (P + Q) x).toReal) :
    npTest P Q t η x = 0 := by
  have h' : (Q.rnDeriv (P + Q) x).toReal < t⁻¹ * (P.rnDeriv (P + Q) x).toReal := by
    rwa [lt_inv_mul_iff₀ ht]
  rw [npTest_eq_ratioThresholdTest]
  exact (ratioThresholdTest_threshold
    (f₀ := fun x ↦ (P.rnDeriv (P + Q) x).toReal)
    (f₁ := fun x ↦ (Q.rnDeriv (P + Q) x).toReal)
    t⁻¹ η ENNReal.toReal_nonneg ENNReal.toReal_nonneg).2 h'

/-- `npTest P Q t η` is measurable for every `t` and `η`. -/
@[fun_prop]
theorem measurable_npTest (t η : ℝ) : Measurable (npTest P Q t η) := by
  simp_rw [funext (npTest_apply P Q t η)]
  exact Measurable.ite
    ((P.measurable_rnDeriv (P + Q)).ennreal_toReal (measurableSet_singleton 0))
    measurable_const (measurable_thresholdTest (measurable_npLikelihoodRatio P Q) t⁻¹ η)

/-- For `η ∈ [0, 1]`, `npTest P Q t η` takes values in `[0, 1]`. -/
theorem npTest_mem_Icc {t η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) (x : X) :
    npTest P Q t η x ∈ Icc (0 : ℝ) 1 := by
  rw [npTest_apply]
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact thresholdTest_mem_Icc hη x

/-- For `η ∈ [0, 1]`, `npTest P Q t η` is a statistical test. -/
theorem isStatisticalTest_npTest {t η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) :
    IsStatisticalTest (npTest P Q t η) :=
  .mk (measurable_npTest P Q t η) (npTest_mem_Icc P Q hη)

/-- **The Neyman–Pearson lemma (sum-of-errors form).** For finite measures `P` and `Q`, `t > 0`,
and `η ∈ [0, 1]`, the test `npTest P Q t η` minimizes `npSumError P Q t` over
`{T | IsStatisticalTest T}`. -/
theorem neyman_pearson [IsFiniteMeasure P] [IsFiniteMeasure Q] (t η : ℝ) (ht : 0 < t)
    (hη : η ∈ Icc (0 : ℝ) 1) :
    IsMinOn (npSumError P Q t) {T : X → ℝ | IsStatisticalTest T} (npTest P Q t η) := by
  rw [isMinOn_iff]
  intro T hT
  have hφ_test : IsStatisticalTest (npTest P Q t η) := isStatisticalTest_npTest P Q hη
  let μ := P + Q
  let p : X → ℝ := fun x ↦ (P.rnDeriv μ x).toReal
  let q : X → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
  have hp_dens : HasDensity P μ p :=
    hasDensity_toReal_rnDeriv (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
  have hq_dens : HasDensity Q μ q :=
    hasDensity_toReal_rnDeriv (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))
  have hscore_int : Integrable (fun x ↦ t * q x - p x) μ :=
    (hq_dens.integrable.const_mul t).sub hp_dens.integrable
  have hsum_eq {g : X → ℝ} (hg : IsStatisticalTest g) :
      npSumError P Q t g = t * Q.real univ - ∫ x, g x * (t * q x - p x) ∂μ := by
    have hgp : Integrable (fun x ↦ g x * p x) μ := hg.integrable_mul hp_dens.integrable
    have hgq : Integrable (fun x ↦ g x * (t * q x)) μ :=
      hg.integrable_mul (hq_dens.integrable.const_mul t)
    have hmul : ∫ x, g x * (t * q x - p x) ∂μ =
        t * ∫ x, g x ∂Q - ∫ x, g x ∂P := by
      simp_rw [mul_sub]
      rw [integral_sub hgq hgp, ← hasDensity_integral_mul_eq hp_dens]
      have hqmul : ∫ x, g x * (t * q x) ∂μ = t * ∫ x, g x ∂Q := by
        have heq : (fun x ↦ g x * (t * q x)) = fun x ↦ t * (g x * q x) := funext fun x ↦ by ring
        rw [heq, integral_const_mul, ← hasDensity_integral_mul_eq hq_dens]
      rw [hqmul]
    have hQone : ∫ x, (1 - g x) ∂Q = Q.real univ - ∫ x, g x ∂Q := by
      rw [integral_sub (integrable_const 1) (hg.integrable Q), integral_const, smul_eq_mul,
        mul_one]
    rw [npSumError_apply, hQone, hmul]
    ring
  have hle : ∫ x, T x * (t * q x - p x) ∂μ ≤ ∫ x, npTest P Q t η x * (t * q x - p x) ∂μ := by
    refine integral_le_of_generalized_neyman_pearson μ (fun x ↦ t * q x - p x)
      Empty.elim Empty.elim hscore_int (fun i ↦ i.elim) (npTest P Q t η) T hφ_test hT ?_ ?_
    · refine ae_of_all _ fun x ↦ ?_
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_pos, sub_neg]
      exact ⟨fun h ↦ npTest_of_toReal_rnDeriv_lt_mul P Q h,
        fun h ↦ npTest_of_mul_lt_toReal_rnDeriv P Q ht h⟩
    · simp
  rw [hsum_eq hφ_test, hsum_eq hT]
  exact sub_le_sub_left hle _

end NeymanPearson

end TauCeti
