/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import TauCeti.Statistics.Experiments.Density
public import TauCeti.Statistics.Experiments.Tests
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Probability.Quantile
import TauCeti.Statistics.Testing.Threshold

/-!
# The Neyman–Pearson lemma

For testing a simple null hypothesis `P₀` against a simple alternative `P₁` dominated by a
common measure `μ` with densities `f₀` and `f₁`, a Neyman–Pearson test rejects when `f₁ > k f₀`,
accepts when `f₁ < k f₀`, and randomizes on the boundary `{f₁ = k f₀}` to achieve a prescribed
size `α ∈ (0, 1)`. Such a test exists and maximizes power among all tests of level `α`;
conversely, any most powerful level-`α` test must agree `μ`-almost everywhere with it off
`{f₁ = k f₀}`, and must have size `α` unless its power is `1`.

More generally, with multiple side constraints and signed multipliers `kᵢ`, any test rejecting on
`{f₀ > ∑ kᵢ fᵢ}` and accepting on `{f₀ < ∑ kᵢ fᵢ}` maximizes `∫ ψ f₀ dμ` among tests
satisfying `kᵢ ∫ ψ fᵢ dμ ≤ kᵢ ∫ φ fᵢ dμ`.

In the Bayes / sum-of-errors formulation without a separate reference measure `μ`, for two finite
measures `P` and `Q`, the likelihood ratio `npLikelihoodRatio P Q` is taken with respect to
`P + Q`, and `npTest P Q t η` minimizes the weighted sum of Type I and Type II errors
`npSumError P Q t T = ∫ T dP + t ∫ (1 - T) dQ` among all measurable `[0, 1]`-valued tests.

## Main definitions

* `TauCeti.NeymanPearson.npLikelihoodRatio P Q`: the ratio `(dQ / d(P + Q)) / (dP / d(P + Q))`.
* `TauCeti.NeymanPearson.npTest P Q t η`: the test rejecting where `dP / d(P + Q) = 0` or the
  likelihood ratio exceeds `t⁻¹`, randomizing with weight `η` at `t⁻¹`, and accepting
  otherwise.
* `TauCeti.NeymanPearson.npSumError P Q t T`: the sum of errors `∫ T dP + t ∫ (1 - T) dQ`.

## Main results

* `TauCeti.integral_le_of_generalized_neyman_pearson`: the generalized Neyman–Pearson lemma with
  signed multipliers.
* `TauCeti.exists_neyman_pearson_test`: existence and optimality of a level-`α` Neyman–Pearson
  test for `α ∈ (0, 1)`.
* `TauCeti.ae_eq_of_most_powerful`: necessity of the Neyman–Pearson form on `{f₁ ≠ k f₀}` and
  exact size `α` below unit power.
* `TauCeti.NeymanPearson.neyman_pearson`: `npTest P Q t η` minimizes `npSumError P Q t` over
  measurable `[0, 1]`-valued tests.

## References

* T. S. Ferguson, *Mathematical Statistics: A Decision Theoretic Approach*, Academic Press (1967),
  Neyman–Pearson Lemma (a)–(b), p. 201.
* J. Pfanzagl, *Parametric Statistical Theory*, de Gruyter (1994), Lemma 4.3.3, pp. 133–134, and
  Lemma 4.3.12, p. 135.
* M. J. Schervish, *Theory of Statistics*, Springer (1995), Theorem 3.87 (p. 175), Proposition 3.91
  (p. 178), Lemma 4.45 (p. 234), and Lemma 4.78 (p. 247).
* The `TauCeti.NeymanPearson` sum-of-errors names follow Mathlib pull request #39791.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- Pointwise Neyman–Pearson sign inequality: if `φ` rejects (`1`) when `b < a` and accepts (`0`)
when `a < b`, then `(φ x - ψ x) * (a - b) ≥ 0` for any test `ψ`. -/
private lemma np_pointwise_nonneg {φ ψ : X → ℝ} (hψ : IsStatisticalTest ψ)
    {x : X} {a b : ℝ} (hab : (b < a → φ x = 1) ∧ (a < b → φ x = 0)) :
    0 ≤ (φ x - ψ x) * (a - b) := by
  rcases lt_trichotomy b a with h | h | h
  · exact mul_nonneg (sub_nonneg.2 ((hψ.le_one x).trans_eq (hab.1 h).symm)) (sub_pos.2 h).le
  · simp [h]
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.2 ((hab.2 h).symm ▸ hψ.nonneg x)) (sub_neg.2 h).le

/-! ### The generalized and constrained Neyman–Pearson lemmas -/

/-- **Generalized Neyman–Pearson lemma.** If a test `φ` rejects where `f₀ > ∑ kᵢ fᵢ` and
accepts where `f₀ < ∑ kᵢ fᵢ` almost everywhere with respect to `μ`, then `∫ ψ f₀ dμ ≤ ∫ φ f₀ dμ`
for every test `ψ` satisfying the signed moment constraints `kᵢ ∫ ψ fᵢ dμ ≤ kᵢ ∫ φ fᵢ dμ`. -/
theorem integral_le_of_generalized_neyman_pearson {ι : Type*} [Fintype ι] (μ : Measure X)
    (f₀ : X → ℝ) (f : ι → X → ℝ) (k : ι → ℝ) (hf₀ : Integrable f₀ μ)
    (hf : ∀ i, Integrable (f i) μ) (φ ψ : X → ℝ) (hφ : IsStatisticalTest φ)
    (hψ : IsStatisticalTest ψ)
    (hthreshold : ∀ᵐ x ∂μ, ((∑ i, k i * f i x) < f₀ x → φ x = 1) ∧
      (f₀ x < ∑ i, k i * f i x → φ x = 0))
    (hconstraints : ∀ i, k i * ∫ x, ψ x * f i x ∂μ ≤ k i * ∫ x, φ x * f i x ∂μ) :
    ∫ x, ψ x * f₀ x ∂μ ≤ ∫ x, φ x * f₀ x ∂μ := by
  have hint_pos : 0 ≤ ∫ x, (φ x - ψ x) * (f₀ x - ∑ i, k i * f i x) ∂μ :=
    integral_nonneg_of_ae (hthreshold.mono fun x hx ↦ np_pointwise_nonneg hψ hx)
  have hrew (x : X) : (φ x - ψ x) * (f₀ x - ∑ i, k i * f i x) =
      (φ x * f₀ x - ψ x * f₀ x) - ∑ i, (k i * (φ x * f i x) - k i * (ψ x * f i x)) := by
    have hsum : (φ x - ψ x) * ∑ i, k i * f i x =
        ∑ i, (k i * (φ x * f i x) - k i * (ψ x * f i x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith
  have hi₀ : Integrable (fun x ↦ φ x * f₀ x - ψ x * f₀ x) μ :=
    (hφ.integrable_mul hf₀).sub (hψ.integrable_mul hf₀)
  have hii (i : ι) : Integrable (fun x ↦ k i * (φ x * f i x) - k i * (ψ x * f i x)) μ :=
    ((hφ.integrable_mul (hf i)).const_mul (k i)).sub
      ((hψ.integrable_mul (hf i)).const_mul (k i))
  have hid : ∫ x, (φ x - ψ x) * (f₀ x - ∑ i, k i * f i x) ∂μ =
      (∫ x, φ x * f₀ x ∂μ - ∫ x, ψ x * f₀ x ∂μ) -
        ∑ i, (k i * ∫ x, φ x * f i x ∂μ - k i * ∫ x, ψ x * f i x ∂μ) := by
    simp_rw [hrew]
    rw [integral_sub (f := fun x ↦ φ x * f₀ x - ψ x * f₀ x)
        (g := fun x ↦ ∑ i, (k i * (φ x * f i x) - k i * (ψ x * f i x)))
        hi₀ (integrable_finsetSum _ fun i _ ↦ hii i),
      integral_sub (hφ.integrable_mul hf₀) (hψ.integrable_mul hf₀),
      integral_finsetSum _ fun i _ ↦ hii i]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sub ((hφ.integrable_mul (hf i)).const_mul (k i))
      ((hψ.integrable_mul (hf i)).const_mul (k i)),
      integral_const_mul, integral_const_mul]
  have hsum_nonneg :
      0 ≤ ∑ i, (k i * ∫ x, φ x * f i x ∂μ - k i * ∫ x, ψ x * f i x ∂μ) :=
    Finset.sum_nonneg fun i _ ↦ sub_nonneg.2 (hconstraints i)
  linarith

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
  let φ : X → ℝ := fun x ↦ if f₀ x = 0 then 1 else thresholdTest T k γ x
  have hφ_test : IsStatisticalTest φ := by
    refine .mk (Measurable.ite (h₀.measurable (measurableSet_singleton 0)) measurable_const
      (isStatisticalTest_thresholdTest hT k hγ).measurable) fun x ↦ ?_
    by_cases hx : f₀ x = 0
    · simp [φ, hx]
    · simp [φ, hx, (isStatisticalTest_thresholdTest hT k hγ).mem_Icc x]
  have hφ_size : ∫ x, φ x ∂P₀ = α := by
    have hae : φ =ᵐ[P₀] thresholdTest T k γ := by
      filter_upwards [h₀.ae_pos] with x hx
      simp [φ, hx.ne']
    exact (integral_congr_ae hae).trans hγint
  have hnp :
      ∀ᵐ x ∂μ, (k * f₀ x < f₁ x → φ x = 1) ∧ (f₁ x < k * f₀ x → φ x = 0) := by
    filter_upwards [h₀.ae_nonneg, h₁.ae_nonneg] with x hx₀ hx₁
    by_cases h0 : f₀ x = 0
    · refine ⟨fun _ ↦ by simp [φ, h0], fun hlt ↦ ?_⟩
      simp only [h0, mul_zero] at hlt
      exact absurd hlt hx₁.not_gt
    · have hx₀pos : 0 < f₀ x := lt_of_le_of_ne hx₀ (Ne.symm h0)
      refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_⟩
      · have hTgt : k < T x := (lt_div_iff₀ hx₀pos).2 hgt
        simp [φ, h0, thresholdTest_of_lt hTgt γ]
      · have hTlt : T x < k := (div_lt_iff₀ hx₀pos).2 hlt
        simp [φ, h0, thresholdTest_of_gt hTlt γ]
  refine ⟨k, hk, φ, hφ_test, hφ_size, hnp, fun ψ hψ hψα ↦ ?_⟩
  have hP₁_eq (g : X → ℝ) : ∫ x, g x ∂P₁ = ∫ x, g x * f₁ x ∂μ := by
    rw [h₁.integral_eq]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  have hP₀_eq (g : X → ℝ) : ∫ x, g x ∂P₀ = ∫ x, g x * f₀ x ∂μ := by
    rw [h₀.integral_eq]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  rw [hP₁_eq ψ, hP₁_eq φ]
  refine integral_le_of_generalized_neyman_pearson μ f₁ (fun _ : Unit ↦ f₀)
    (fun _ : Unit ↦ k) h₁.integrable (fun _ ↦ h₀.integrable) φ ψ hφ_test hψ ?_ fun _ ↦ ?_
  · simpa only [Finset.univ_unique, Finset.sum_singleton] using hnp
  · rw [← hP₀_eq ψ, ← hP₀_eq φ, hφ_size]
    exact mul_le_mul_of_nonneg_left hψα hk

/-- **The Neyman–Pearson lemma (necessity).** Every level-`α` test `ψ` that is at least as
powerful under `P₁` as a Neyman–Pearson test `φ` (with threshold `k ≥ 0` and size `α` under
`P₀`) agrees with `φ` `μ`-almost everywhere off `{f₁ = k * f₀}`, and has size `α` under `P₀`
unless its power under `P₁` is `1`. -/
theorem ae_eq_of_most_powerful (P₀ P₁ μ : Measure X) [IsFiniteMeasure P₀]
    [IsProbabilityMeasure P₁] (f₀ f₁ : X → ℝ) (h₀ : HasDensity P₀ μ f₀)
    (h₁ : HasDensity P₁ μ f₁) (α : ℝ) (k : ℝ) (hk : 0 ≤ k) (φ : X → ℝ)
    (hφ : IsStatisticalTest φ) (hsize : ∫ x, φ x ∂P₀ = α)
    (hnp : ∀ᵐ x ∂μ, (k * f₀ x < f₁ x → φ x = 1) ∧ (f₁ x < k * f₀ x → φ x = 0))
    (ψ : X → ℝ) (hψ : IsStatisticalTest ψ) (hψα : ∫ x, ψ x ∂P₀ ≤ α)
    (hmp : ∫ x, φ x ∂P₁ ≤ ∫ x, ψ x ∂P₁) :
    (∀ᵐ x ∂μ, f₁ x ≠ k * f₀ x → ψ x = φ x) ∧
      (∫ x, ψ x ∂P₁ < 1 → ∫ x, ψ x ∂P₀ = α) := by
  have hgnn : ∀ᵐ x ∂μ, 0 ≤ (φ x - ψ x) * (f₁ x - k * f₀ x) :=
    hnp.mono fun x hx ↦ np_pointwise_nonneg hψ hx
  have hrew (x : X) : (φ x - ψ x) * (f₁ x - k * f₀ x) =
      (f₁ x * φ x - f₁ x * ψ x) - k * (f₀ x * φ x - f₀ x * ψ x) := by
    ring
  have hf₁φ : Integrable (fun x ↦ f₁ x * φ x) μ := by
    simpa [mul_comm] using hφ.integrable_mul h₁.integrable
  have hf₁ψ : Integrable (fun x ↦ f₁ x * ψ x) μ := by
    simpa [mul_comm] using hψ.integrable_mul h₁.integrable
  have hf₀φ : Integrable (fun x ↦ f₀ x * φ x) μ := by
    simpa [mul_comm] using hφ.integrable_mul h₀.integrable
  have hf₀ψ : Integrable (fun x ↦ f₀ x * ψ x) μ := by
    simpa [mul_comm] using hψ.integrable_mul h₀.integrable
  have hint_g : Integrable (fun x ↦ (φ x - ψ x) * (f₁ x - k * f₀ x)) μ := by
    simp_rw [hrew]
    exact (hf₁φ.sub hf₁ψ).sub ((hf₀φ.sub hf₀ψ).const_mul k)
  have hid : ∫ x, (φ x - ψ x) * (f₁ x - k * f₀ x) ∂μ =
      (∫ x, φ x ∂P₁ - ∫ x, ψ x ∂P₁) -
        k * (∫ x, φ x ∂P₀ - ∫ x, ψ x ∂P₀) := by
    simp_rw [hrew, h₁.integral_eq, h₀.integral_eq, smul_eq_mul]
    rw [integral_sub (f := fun x ↦ f₁ x * φ x - f₁ x * ψ x)
        (g := fun x ↦ k * (f₀ x * φ x - f₀ x * ψ x))
        (hf₁φ.sub hf₁ψ) ((hf₀φ.sub hf₀ψ).const_mul k),
      integral_sub hf₁φ hf₁ψ, integral_const_mul, integral_sub hf₀φ hf₀ψ]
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
      have hφ_pow : ∫ x, φ x ∂P₁ = 1 := by
        rw [integral_congr_ae hφ1]
        simp
      linarith
    · have hk_mul_zero : k * (∫ x, φ x ∂P₀ - ∫ x, ψ x ∂P₀) = 0 := by linarith
      have hdiff : ∫ x, φ x ∂P₀ - ∫ x, ψ x ∂P₀ = 0 :=
        (mul_eq_zero.1 hk_mul_zero).resolve_left hk_pos.ne'
      linarith

/-! ### Sum-of-errors formulation -/

namespace NeymanPearson

variable (P Q : Measure X)

/-- The likelihood ratio `(dQ / d(P + Q)) / (dP / d(P + Q))` of `Q` against `P` with respect to
`P + Q`. Where `dP / d(P + Q) = 0`, division in `ℝ` returns `0`. -/
def npLikelihoodRatio : X → ℝ := fun x ↦
  (Q.rnDeriv (P + Q) x).toReal / (P.rnDeriv (P + Q) x).toReal

theorem npLikelihoodRatio_apply (x : X) :
    npLikelihoodRatio P Q x = (Q.rnDeriv (P + Q) x).toReal / (P.rnDeriv (P + Q) x).toReal := (rfl)

@[fun_prop]
theorem measurable_npLikelihoodRatio : Measurable (npLikelihoodRatio P Q) :=
  (Q.measurable_rnDeriv (P + Q)).ennreal_toReal.div
    (P.measurable_rnDeriv (P + Q)).ennreal_toReal

theorem npLikelihoodRatio_nonneg (x : X) : 0 ≤ npLikelihoodRatio P Q x :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- For a σ-finite measure `P`, the likelihood ratio `npLikelihoodRatio P P` equals `1`
`P`-almost everywhere. -/
theorem npLikelihoodRatio_self [SigmaFinite P] : npLikelihoodRatio P P =ᵐ[P] 1 := by
  have hP_ac : P ≪ P + P := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hpos : ∀ᵐ x ∂P, 0 < P.rnDeriv (P + P) x := Measure.rnDeriv_pos hP_ac
  have hlt : ∀ᵐ x ∂P, P.rnDeriv (P + P) x < ⊤ := hP_ac (P.rnDeriv_lt_top (P + P))
  filter_upwards [hpos, hlt] with x hx_pos hx_lt
  have hne : (P.rnDeriv (P + P) x).toReal ≠ 0 :=
    (ENNReal.toReal_pos hx_pos.ne' hx_lt.ne).ne'
  simp [npLikelihoodRatio_apply, hne]

/-- The Neyman–Pearson test of `P` against `Q` at threshold `t⁻¹` with boundary randomization
`η`: reject (`1`) where `(dP / d(P + Q)).toReal = 0` or `t⁻¹ < npLikelihoodRatio P Q x`,
randomize with `η` where `npLikelihoodRatio P Q x = t⁻¹` (with positive denominator), and accept
(`0`) elsewhere. -/
def npTest (t η : ℝ) : X → ℝ := fun x ↦
  if (P.rnDeriv (P + Q) x).toReal = 0 then 1
  else if t⁻¹ < npLikelihoodRatio P Q x then 1
  else if npLikelihoodRatio P Q x = t⁻¹ then η else 0

theorem npTest_apply (t η : ℝ) (x : X) :
    npTest P Q t η x =
      if (P.rnDeriv (P + Q) x).toReal = 0 then 1
      else if t⁻¹ < npLikelihoodRatio P Q x then 1
      else if npLikelihoodRatio P Q x = t⁻¹ then η else 0 := (rfl)

@[simp]
theorem npTest_of_rnDeriv_eq_zero {t η : ℝ} {x : X}
    (h : (P.rnDeriv (P + Q) x).toReal = 0) : npTest P Q t η x = 1 := by
  simp [npTest_apply, h]

@[simp]
theorem npTest_of_lt {t η : ℝ} {x : X} (hp : (P.rnDeriv (P + Q) x).toReal ≠ 0)
    (h : t⁻¹ < npLikelihoodRatio P Q x) : npTest P Q t η x = 1 := by
  simp [npTest_apply, hp, h]

@[simp]
theorem npTest_of_eq {t η : ℝ} {x : X} (hp : (P.rnDeriv (P + Q) x).toReal ≠ 0)
    (h : npLikelihoodRatio P Q x = t⁻¹) : npTest P Q t η x = η := by
  simp [npTest_apply, hp, h]

@[simp]
theorem npTest_of_gt {t η : ℝ} {x : X} (hp : (P.rnDeriv (P + Q) x).toReal ≠ 0)
    (h : npLikelihoodRatio P Q x < t⁻¹) : npTest P Q t η x = 0 := by
  simp [npTest_apply, hp, h.not_gt, h.ne]

@[fun_prop]
theorem measurable_npTest (t η : ℝ) : Measurable (npTest P Q t η) := by
  simp_rw [funext (npTest_apply P Q t η)]
  refine Measurable.ite
    (((P.measurable_rnDeriv (P + Q)).ennreal_toReal) (measurableSet_singleton 0))
    measurable_const
    (Measurable.ite ((measurable_npLikelihoodRatio P Q) measurableSet_Ioi) measurable_const
      (Measurable.ite ((measurable_npLikelihoodRatio P Q) (measurableSet_singleton t⁻¹))
        measurable_const measurable_const))

theorem npTest_mem_Icc {t η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) (x : X) :
    npTest P Q t η x ∈ Icc (0 : ℝ) 1 := by
  simp only [npTest_apply]
  split_ifs
  exacts [⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, hη, ⟨le_rfl, zero_le_one⟩]

theorem isStatisticalTest_npTest {t η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) :
    IsStatisticalTest (npTest P Q t η) :=
  .mk (measurable_npTest P Q t η) (npTest_mem_Icc P Q hη)

/-- The weighted sum of errors `∫ T dP + t ∫ (1 - T) dQ` for a test `T`. -/
def npSumError (t : ℝ) (T : X → ℝ) : ℝ := ∫ x, T x ∂P + t * ∫ x, (1 - T x) ∂Q

theorem npSumError_apply (t : ℝ) (T : X → ℝ) :
    npSumError P Q t T = ∫ x, T x ∂P + t * ∫ x, (1 - T x) ∂Q := (rfl)

@[simp]
theorem npSumError_const (t c : ℝ) :
    npSumError P Q t (fun _ ↦ c) = P.real univ * c + t * (Q.real univ * (1 - c)) := by
  simp [npSumError_apply]

@[simp]
theorem npSumError_zero (t : ℝ) :
    npSumError P Q t 0 = t * Q.real univ := by
  simp [npSumError_apply]

@[simp]
theorem npSumError_one (t : ℝ) :
    npSumError P Q t 1 = P.real univ := by
  simp [npSumError_apply]

private lemma npTest_pointwise_nonneg {t η : ℝ} (ht : 0 < t) {T : X → ℝ}
    (hT0 : ∀ x, 0 ≤ T x) (hT1 : ∀ x, T x ≤ 1) (x : X) :
    0 ≤ ((P.rnDeriv (P + Q) x).toReal - t * (Q.rnDeriv (P + Q) x).toReal) *
      (T x - npTest P Q t η x) := by
  set p := (P.rnDeriv (P + Q) x).toReal
  set q := (Q.rnDeriv (P + Q) x).toReal
  by_cases hp0 : p = 0
  · have hφ1 : npTest P Q t η x = 1 := npTest_of_rnDeriv_eq_zero P Q hp0
    have hqnn : 0 ≤ q := ENNReal.toReal_nonneg
    rw [hp0, hφ1]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [mul_nonneg ht.le hqnn])
      (sub_nonpos.2 (hT1 x))
  · have hppos : 0 < p := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
    rcases lt_trichotomy t⁻¹ (npLikelihoodRatio P Q x) with hlt | heq | hgt
    · have hφ1 : npTest P Q t η x = 1 := npTest_of_lt P Q hp0 hlt
      have hlt' : p < t * q := by
        rw [npLikelihoodRatio_apply, inv_eq_one_div, div_lt_div_iff₀ ht hppos] at hlt
        linarith
      rw [hφ1]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hlt'.le) (sub_nonpos.2 (hT1 x))
    · have heq' : p = t * q := by
        have : q / p = t⁻¹ := by simpa [npLikelihoodRatio_apply] using heq.symm
        field_simp [hppos.ne', ht.ne'] at this
        linarith
      simp [heq']
    · have hφ0 : npTest P Q t η x = 0 := npTest_of_gt P Q hp0 hgt
      have hgt' : t * q < p := by
        rw [npLikelihoodRatio_apply, inv_eq_one_div, div_lt_div_iff₀ hppos ht] at hgt
        linarith
      rw [hφ0]
      exact mul_nonneg (sub_nonneg.2 hgt'.le) (sub_nonneg.2 (hT0 x))

/-- **The Neyman–Pearson lemma (sum-of-errors form).** For finite measures `P` and `Q`, `t > 0`,
and `η ∈ [0, 1]`, the test `npTest P Q t η` minimizes `npSumError P Q t` over all measurable
`[0, 1]`-valued tests. -/
theorem neyman_pearson [IsFiniteMeasure P] [IsFiniteMeasure Q] (t η : ℝ) (ht : 0 < t)
    (hη : η ∈ Icc (0 : ℝ) 1) :
    IsMinOn (npSumError P Q t)
      {T : X → ℝ | Measurable T ∧ (∀ x, 0 ≤ T x) ∧ ∀ x, T x ≤ 1} (npTest P Q t η) := by
  intro T hT
  have hT_test : IsStatisticalTest T := .mk hT.1 fun x ↦ ⟨hT.2.1 x, hT.2.2 x⟩
  have hφ_test : IsStatisticalTest (npTest P Q t η) := isStatisticalTest_npTest P Q hη
  let μ := P + Q
  let p : X → ℝ := fun x ↦ (P.rnDeriv μ x).toReal
  let q : X → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
  have hp_dens : HasDensity P μ p :=
    hasDensity_toReal_rnDeriv (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
  have hq_dens : HasDensity Q μ q :=
    hasDensity_toReal_rnDeriv (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))
  have hp_int (g : X → ℝ) (hg : IsStatisticalTest g) : Integrable (fun x ↦ p x * g x) μ := by
    simpa [mul_comm] using hg.integrable_mul hp_dens.integrable
  have hq_int (g : X → ℝ) (hg : IsStatisticalTest g) :
      Integrable (fun x ↦ q x * (1 - g x)) μ := by
    simpa [mul_comm] using hg.one_sub.integrable_mul hq_dens.integrable
  have hrew (x : X) :
      (p x - t * q x) * (T x - npTest P Q t η x) =
        (p x * T x - p x * npTest P Q t η x) +
          t * (q x * (1 - T x) - q x * (1 - npTest P Q t η x)) := by
    ring
  have hdiff :
      npSumError P Q t T - npSumError P Q t (npTest P Q t η) =
        ∫ x, (p x - t * q x) * (T x - npTest P Q t η x) ∂μ := by
    have hsubp : ∫ x, p x * T x ∂μ - ∫ x, p x * npTest P Q t η x ∂μ =
        ∫ x, (p x * T x - p x * npTest P Q t η x) ∂μ :=
      (integral_sub (hp_int T hT_test) (hp_int _ hφ_test)).symm
    have hsubq : t * (∫ x, q x * (1 - T x) ∂μ - ∫ x, q x * (1 - npTest P Q t η x) ∂μ) =
        ∫ x, t * (q x * (1 - T x) - q x * (1 - npTest P Q t η x)) ∂μ := by
      rw [← integral_sub (hq_int T hT_test) (hq_int _ hφ_test), ← integral_const_mul]
    have hsum : ∫ x, (p x * T x - p x * npTest P Q t η x) ∂μ +
          ∫ x, t * (q x * (1 - T x) - q x * (1 - npTest P Q t η x)) ∂μ =
        ∫ x, (p x - t * q x) * (T x - npTest P Q t η x) ∂μ := by
      rw [← integral_add (f := fun x ↦ p x * T x - p x * npTest P Q t η x)
          (g := fun x ↦ t * (q x * (1 - T x) - q x * (1 - npTest P Q t η x)))
          ((hp_int T hT_test).sub (hp_int _ hφ_test))
          (((hq_int T hT_test).sub (hq_int _ hφ_test)).const_mul t)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ (hrew x).symm)
    rw [npSumError_apply, npSumError_apply, hp_dens.integral_eq, hp_dens.integral_eq,
      hq_dens.integral_eq, hq_dens.integral_eq]
    simp only [smul_eq_mul]
    linarith
  have hpos_int : 0 ≤ ∫ x, (p x - t * q x) * (T x - npTest P Q t η x) ∂μ :=
    integral_nonneg (npTest_pointwise_nonneg P Q ht hT.2.1 hT.2.2)
  exact sub_nonneg.1 (hdiff ▸ hpos_int)

/-- Convenient form of `TauCeti.NeymanPearson.neyman_pearson` for
`TauCeti.IsStatisticalTest`. -/
theorem npSumError_le_of_isStatisticalTest [IsFiniteMeasure P] [IsFiniteMeasure Q] {t η : ℝ}
    (ht : 0 < t) (hη : η ∈ Icc (0 : ℝ) 1) {T : X → ℝ} (hT : IsStatisticalTest T) :
    npSumError P Q t (npTest P Q t η) ≤ npSumError P Q t T :=
  neyman_pearson P Q t η ht hη ⟨hT.measurable, hT.nonneg, hT.le_one⟩

end NeymanPearson

end TauCeti
