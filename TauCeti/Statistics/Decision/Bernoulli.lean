/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Statistics.Decision.Criteria
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.BetaBinomial.Posterior
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.PoissonBinomial.Count
import TauCeti.Probability.Moments.Variance

/-!
# Bayes, admissible, and minimax estimation of a Bernoulli proportion

Consider estimating an unknown success probability `p ∈ [0, 1]` under squared-error loss
`(a - p)²` from either a binomial count `X ~ Bin(n, p)` or `n` independent Bernoulli trials
`Ber(true, false, p)`.

For a `Beta(a, b)` prior with positive shape parameters `a, b > 0`, pushed onto the unit interval
`I` via `Set.projIcc 0 1 zero_le_one`, the Bayes risk of any estimator decomposes cleanly into the
Bayes risk of the posterior-mean shrinkage rule `k ↦ (k + a) / (n + a + b)` plus a nonnegative
weighted sum of squared deviations from it (`TauCeti.integral_binomial_sub_sq_betaMeasure`).
Every coefficient in that sum is strictly positive, so `k ↦ (k + a) / (n + a + b)` is the unique
Bayes estimator on `{0, …, n}`, and is therefore admissible
(`TauCeti.isAdmissibleRisk_binomial_add_div`).

For `n > 0`, choosing the symmetric prior `Beta(√n / 2, √n / 2)` yields the rule
`k ↦ (k + √n / 2) / (n + √n)`, whose squared-error risk is constant in `p` and equal to
`1 / (4 * (1 + √n)²)`. By `TauCeti.IsMinimaxRule.of_isBayesRule_of_risk_le`, this rule is minimax
and `Beta(√n / 2, √n / 2)` is a least favorable prior (`TauCeti.isMinimaxRule_binomial_sqrt`).

The exact variance decomposition for randomized rules
(`TauCeti.risk_binomial_eq_add_integral_variance`)
and the exact Pythagorean fiberwise decomposition over the success count for independent Bernoulli
samples (`TauCeti.integral_pi_bernoulliMeasure_sub_sq_eq_add`) transfer all three conclusions—Bayes
optimality, admissibility, and minimaxity—to randomized rules with actions in `[0, 1]` and to
arbitrary estimators of `n` independent Bernoulli trials.

## Main results

* `TauCeti.integral_affine_sub_sq_binomial`: closed-form squared-error risk of an affine
  estimator `k ↦ c * k + d` under `Bin(n, p)`.
* `TauCeti.integral_add_div_sub_sq_binomial`: closed-form squared-error risk of the shrinkage
  estimator `k ↦ (k + a) / (n + a + b)` under `Bin(n, p)`.
* `TauCeti.integral_sqrt_div_sub_sq_binomial`: for `n ≠ 0`, `k ↦ (k + √n / 2) / (n + √n)` has
  constant squared-error risk `1 / (4 * (1 + √n)²)`.
* `TauCeti.integral_binomial_sub_sq_betaMeasure`: exact excess Bayes risk identity under a
  `Beta(a, b)` prior.
* `TauCeti.isBayesRule_binomial_beta`, `TauCeti.eq_add_div_of_isBayesRule_binomial_beta`,
  `TauCeti.isAdmissibleRisk_binomial_add_div`, and `TauCeti.isMinimaxRule_binomial_sqrt`:
  Bayes optimality, uniqueness, admissibility, and minimaxity for deterministic estimators of a
  binomial count.
* `TauCeti.risk_binomial_eq_add_integral_variance`, `TauCeti.isBayesRule_risk_binomial_beta`,
  `TauCeti.isAdmissibleRisk_risk_binomial_add_div`, and `TauCeti.isMinimaxRule_risk_binomial_sqrt`:
  the same for randomized rules with actions in `[0, 1]`.
* `TauCeti.integral_pi_bernoulliMeasure_sub_sq_eq_add`,
  `TauCeti.isBayesRule_pi_bernoulliMeasure_beta`,
  `TauCeti.eq_add_div_of_isBayesRule_pi_bernoulliMeasure_beta`,
  `TauCeti.isAdmissibleRisk_pi_bernoulliMeasure_add_div`, and
  `TauCeti.isMinimaxRule_pi_bernoulliMeasure_sqrt`: the same for `n` independent Bernoulli trials.

## References

* T. S. Ferguson, *Mathematical Statistics: A Decision Theoretic Approach*, Academic Press (1967),
  §2.11, pp. 90–92.
* J. O. Berger, *Statistical Decision Theory and Bayesian Analysis*, 2nd ed., Springer (1985),
  §5.3.2, pp. 350–351.
* G. Casella and R. L. Berger, *Statistical Inference*, 2nd ed., CRC Press (2024), §7.3.4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Set
open Real (sqrt sq_sqrt)
open scoped unitInterval ENNReal ProbabilityTheory

namespace TauCeti

open TauCeti.Probability

/-! ### Private helpers -/

private theorem ae_mem_Ioo_map_projIcc_betaMeasure {a b : ℝ} :
    ∀ᵐ p ∂((betaMeasure a b).map (Set.projIcc (0 : ℝ) 1 zero_le_one)), p.val ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_map_iff continuous_projIcc.measurable.aemeasurable
    (continuous_subtypeVal.measurable measurableSet_Ioo)]
  filter_upwards [ae_mem_Ioo_betaMeasure a b] with x hx
  simpa [Set.projIcc_of_mem zero_le_one ⟨hx.1.le, hx.2.le⟩] using hx

private theorem betaBinomialWeight_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n k : ℕ}
    (hk : k ≤ n) : 0 < (n.choose k : ℝ) * beta (a + k) (b + (n - k : ℕ)) / beta a b := by
  have : (0 : ℝ) < n.choose k := Nat.cast_pos.2 (Nat.choose_pos hk)
  have := beta_pos ha hb
  have := beta_pos (show 0 < a + k by positivity) (show 0 < b + (n - k : ℕ) by positivity)
  positivity

/-- Splitting a Bayes-risk comparison `∫ (R_base r + rem) ≤ ∫ R_base δ₀` when `δ₀` is Bayes for
`R_base` and `rem ≥ 0` shows that `r` is Bayes for `R_base` and `∫ rem = 0`. -/
private theorem isBayesRule_and_rem_eq_zero {D₀ : Type*} {R_base : D₀ → I → ℝ} {π : Measure I}
    {δ₀ r : D₀} {rem : I → ℝ} (hδ₀ : IsBayesRule R_base π δ₀)
    (hr : Integrable (R_base r) π) (hrem : Integrable rem π) (hrem_nonneg : ∀ p, 0 ≤ rem p)
    (hle : ∫ p, (R_base r p + rem p) ∂π ≤ ∫ p, R_base δ₀ p ∂π) :
    IsBayesRule R_base π r ∧ ∫ p, rem p ∂π = 0 := by
  rw [integral_add hr hrem] at hle
  have hge := hδ₀.integral_le r hr
  have hrem_int_nonneg : 0 ≤ ∫ p, rem p ∂π := integral_nonneg hrem_nonneg
  refine ⟨⟨hr, fun δ hδ ↦ ?_⟩, le_antisymm (by linarith) hrem_int_nonneg⟩
  exact (show ∫ p, R_base r p ∂π ≤ ∫ p, R_base δ₀ p ∂π by linarith).trans (hδ₀.integral_le δ hδ)

/-- A Bayes rule for a probability prior `π` on `I` whose risk is identically `c` is minimax, and
`π` is least favorable with Bayes risk `c`. -/
private theorem isMinimaxRule_of_isBayesRule_const {D : Type*} {R : D → I → ℝ} {π : Measure I}
    [IsProbabilityMeasure π] {δ₀ : D} {c : ℝ} (hbayes : IsBayesRule R π δ₀)
    (hint : ∀ δ, Integrable (R δ) π) (hconst : ∀ p : I, R δ₀ p = c) :
    IsMinimaxRule R δ₀ ∧
      ∀ (π' : Measure I) [IsProbabilityMeasure π'],
        ∀ δ', IsBayesRule R π' δ' → ∫ p, R δ' p ∂π' ≤ c := by
  have hint_eq : ∫ p, R δ₀ p ∂π = c := by simp [hconst]
  obtain ⟨hmin, hlf⟩ := IsMinimaxRule.of_isBayesRule_of_risk_le hbayes
    (fun δ _ ↦ hint δ) (fun p ↦ by rw [hconst p, hint_eq])
  refine ⟨hmin, fun π' _ δ' hδ' ↦ ?_⟩
  have hδ₀' : Integrable (R δ₀) π' := by
    have heq : R δ₀ = fun _ ↦ c := funext hconst
    rw [heq]
    exact integrable_const c
  simpa only [hint_eq] using hlf π' hδ₀' δ' hδ'

/-! ### Squared-error risk of affine and shrinkage estimators -/

/-- Closed-form squared-error risk of an affine estimator `k ↦ c * k + d` of a binomial
proportion `p` from `Bin(n, p)`. -/
theorem integral_affine_sub_sq_binomial (n : ℕ) (c d : ℝ) (p : I) :
    ∫ k, (c * (k : ℝ) + d - p) ^ 2 ∂Bin(n, p) =
      c ^ 2 * ((p : ℝ) * (1 - p) * n) + (c * ((p : ℝ) * n) + d - p) ^ 2 := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hmem : MemLp (fun k : ℕ ↦ c * (k : ℝ) + d) 2 Bin(n, p) :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2
      (integrable_binomial _)
  have hmean : ∫ k, (c * (k : ℝ) + d) ∂Bin(n, p) = c * ((p : ℝ) * n) + d := by
    rw [integral_add (integrable_binomial _) (integrable_const d), integral_const_mul,
      integral_const, probReal_univ, one_smul, integral_of_hasLaw_binomial hcast]
  have hvar : Var[fun k : ℕ ↦ c * (k : ℝ) + d; Bin(n, p)] = c ^ 2 * ((p : ℝ) * (1 - p) * n) := by
    rw [variance_add_const Measurable.of_discrete.aestronglyMeasurable d, variance_const_mul,
      variance_of_hasLaw_binomial hcast]
  rw [integral_sub_sq_eq_variance_add hmem (p : ℝ), hvar, hmean]

/-- Closed-form squared-error risk of the shrinkage estimator `k ↦ (k + a) / (n + a + b)` under
`Bin(n, p)` whenever `n + a + b ≠ 0`. -/
theorem integral_add_div_sub_sq_binomial (n : ℕ) {a b : ℝ} (hab : (n : ℝ) + a + b ≠ 0) (p : I) :
    ∫ k, (((k : ℝ) + a) / (n + a + b) - p) ^ 2 ∂Bin(n, p) =
      ((p : ℝ) * (1 - p) * n + (a - (a + b) * p) ^ 2) / (n + a + b) ^ 2 := by
  have h := integral_affine_sub_sq_binomial n ((n : ℝ) + a + b)⁻¹ (a / (n + a + b)) p
  have heq : (fun k : ℕ ↦ (((k : ℝ) + a) / (n + a + b) - p) ^ 2) =
      fun k : ℕ ↦ (((n : ℝ) + a + b)⁻¹ * k + a / (n + a + b) - p) ^ 2 :=
    funext fun k ↦ by congr 1; field_simp
  rw [heq, h]
  field_simp
  ring

/-- For `n ≠ 0`, the shrinkage estimator `k ↦ (k + √n / 2) / (n + √n)` has constant
squared-error risk `1 / (4 * (1 + √n) ^ 2)` across all success probabilities `p ∈ [0, 1]`. -/
theorem integral_sqrt_div_sub_sq_binomial {n : ℕ} (hn : n ≠ 0) (p : I) :
    ∫ k, (((k : ℝ) + √n / 2) / (n + √n) - p) ^ 2 ∂Bin(n, p) =
      1 / (4 * (1 + √n) ^ 2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hsq : √n ^ 2 = n := sq_sqrt hn'.le
  have h := integral_add_div_sub_sq_binomial n (a := √n / 2) (b := √n / 2) (by positivity) p
  rw [show (n : ℝ) + √n / 2 + √n / 2 = n + √n by ring] at h
  rw [h, div_eq_div_iff (pow_ne_zero 2 (by positivity)) (by positivity)]
  have hnum : (p : ℝ) * (1 - p) * n + (√n / 2 - (√n / 2 + √n / 2) * p) ^ 2 = n / 4 := by
    have : (√n / 2 - (√n / 2 + √n / 2) * p) ^ 2 = √n ^ 2 * (1 / 2 - p) ^ 2 := by ring
    rw [this, hsq]
    ring
  have hden : ((n : ℝ) + √n) ^ 2 = n * (1 + √n) ^ 2 := by
    calc ((n : ℝ) + √n) ^ 2 = (√n ^ 2 + √n) ^ 2 := by rw [hsq]
      _ = √n ^ 2 * (1 + √n) ^ 2 := by ring
      _ = n * (1 + √n) ^ 2 := by rw [hsq]
  rw [hnum, hden]
  ring

/-! ### Bayes, admissible, and minimax estimation for binomial counts -/

/-- The squared-error risk of any deterministic estimator of a binomial proportion is continuous
on the unit interval. -/
theorem continuous_integral_sub_sq_binomial (n : ℕ) (δ : ℕ → ℝ) :
    Continuous fun p : I ↦ ∫ k, (δ k - (p : ℝ)) ^ 2 ∂Bin(n, p) := by
  have h : (fun p : I ↦ ∫ k, (δ k - (p : ℝ)) ^ 2 ∂Bin(n, p)) =
      fun p : I ↦ ∑ k ∈ Finset.Iic n,
        (n.choose k * (p : ℝ) ^ k * (1 - p) ^ (n - k)) * (δ k - p) ^ 2 :=
    funext fun p ↦ by
      simpa only [smul_eq_mul] using integral_binomial (n := n) (p := p) fun k ↦ (δ k - (p : ℝ)) ^ 2
  rw [h]
  fun_prop

private theorem integrable_integral_sub_sq_binomial (n : ℕ) (δ : ℕ → ℝ) (π : Measure I)
    [IsFiniteMeasure π] :
    Integrable (fun p : I ↦ ∫ k, (δ k - (p : ℝ)) ^ 2 ∂Bin(n, p)) π :=
  (continuous_integral_sub_sq_binomial n δ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- For a single count `k ≤ n`, integrating `Bin(n, p) {k} * (d - p)²` against `Beta(a, b)`
equals the beta-binomial marginal weight times the posterior variance plus the squared deviation
from the posterior mean `(k + a) / (n + a + b)`. -/
private theorem integral_binomial_term_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {n k : ℕ} (hk : k ≤ n) (d : ℝ) :
    ∫ p : ℝ, (n.choose k * p ^ k * (1 - p) ^ (n - k)) * (d - p) ^ 2 ∂betaMeasure a b =
      (n.choose k * beta (a + k) (b + (n - k : ℕ)) / beta a b) *
        (Var[id; betaMeasure (a + k) (b + (n - k : ℕ))] +
          (d - ((k : ℝ) + a) / (n + a + b)) ^ 2) := by
  have hak : 0 < a + k := by positivity
  have hbk : 0 < b + (n - k : ℕ) := by positivity
  have := isProbabilityMeasureBeta hak hbk
  have hmeas : Measurable fun p : ℝ ↦ Bin(n, Set.projIcc 0 1 zero_le_one p) {k} := by
    have heq : (fun p : ℝ ↦ Bin(n, Set.projIcc 0 1 zero_le_one p) {k}) =
        fun p : ℝ ↦ ENNReal.ofReal (n.choose k * (Set.projIcc 0 1 zero_le_one p : ℝ) ^ k *
          (1 - (Set.projIcc 0 1 zero_le_one p : ℝ)) ^ (n - k)) :=
      funext fun p ↦ binomial_singleton n k _
    rw [heq]
    fun_prop
  have hint : ∫ p : ℝ, (n.choose k * p ^ k * (1 - p) ^ (n - k)) * (d - p) ^ 2 ∂betaMeasure a b =
      ∫ p : ℝ, (d - p) ^ 2
        ∂(betaMeasure a b).withDensity (fun p ↦ Bin(n, Set.projIcc 0 1 zero_le_one p) {k}) := by
    rw [integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Icc_betaMeasure a b] with p hp
    rw [smul_eq_mul, ← measureReal_def, binomial_real_singleton,
      Set.projIcc_of_mem zero_le_one hp]
  rw [hint, withDensity_binomial_betaMeasure ha hb n k, integral_smul_measure,
    ENNReal.toReal_ofReal (betaBinomialWeight_pos ha hb hk).le, smul_eq_mul]
  congr 1
  have hmem : MemLp id 2 (betaMeasure (a + k) (b + (n - k : ℕ))) :=
    memLp_of_bounded (ae_mem_Icc_betaMeasure _ _) measurable_id.aestronglyMeasurable 2
  have hsq : (fun p : ℝ ↦ (d - p) ^ 2) = fun p : ℝ ↦ (id p - d) ^ 2 :=
    funext fun p ↦ by simp only [id_eq]; ring
  rw [hsq, integral_sub_sq_eq_variance_add hmem d]
  simp only [id_eq, integral_id_betaMeasure hak hbk]
  have hsum : a + (k : ℝ) + (b + ((n - k : ℕ) : ℝ)) = (n : ℝ) + a + b := by
    have hk' : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hk
    linarith
  rw [hsum]
  ring

/-- **Exact excess Bayes risk identity** for estimating a binomial proportion under a `Beta(a, b)`
prior. The Bayes risk of any estimator `δ : ℕ → ℝ` exceeds that of the posterior mean
`k ↦ (k + a) / (n + a + b)` by a strictly positively weighted sum of squared deviations on
`{0, …, n}`. -/
theorem integral_binomial_sub_sq_betaMeasure (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (δ : ℕ → ℝ) :
    let π := (betaMeasure a b).map (Set.projIcc (0 : ℝ) 1 zero_le_one)
    ∫ p : I, (∫ k, (δ k - (p : ℝ)) ^ 2 ∂Bin(n, p)) ∂π =
      ∫ p : I, (∫ k, (((k : ℝ) + a) / (n + a + b) - p) ^ 2 ∂Bin(n, p)) ∂π +
        ∑ k ∈ Finset.Iic n,
          (n.choose k * beta (a + k) (b + (n - k : ℕ)) / beta a b) *
            (δ k - ((k : ℝ) + a) / (n + a + b)) ^ 2 := by
  intro π
  have := isProbabilityMeasureBeta ha hb
  have hdecom (η : ℕ → ℝ) :
      ∫ p : I, (∫ k, (η k - (p : ℝ)) ^ 2 ∂Bin(n, p)) ∂π =
        ∑ k ∈ Finset.Iic n,
          (n.choose k * beta (a + k) (b + (n - k : ℕ)) / beta a b) *
            (Var[id; betaMeasure (a + k) (b + (n - k : ℕ))] +
              (η k - ((k : ℝ) + a) / (n + a + b)) ^ 2) := by
    rw [integral_map continuous_projIcc.measurable.aemeasurable
      (continuous_integral_sub_sq_binomial n η).aestronglyMeasurable]
    have hcongr : (fun p : ℝ ↦ ∫ k, (η k - (Set.projIcc 0 1 zero_le_one p : ℝ)) ^ 2
        ∂Bin(n, Set.projIcc 0 1 zero_le_one p)) =ᵐ[betaMeasure a b]
        fun p : ℝ ↦ ∑ k ∈ Finset.Iic n,
          (n.choose k * p ^ k * (1 - p) ^ (n - k)) * (η k - p) ^ 2 := by
      filter_upwards [ae_mem_Icc_betaMeasure a b] with p hp
      rw [integral_binomial]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_eq_mul, Set.projIcc_of_mem zero_le_one hp]
    rw [integral_congr_ae hcongr, integral_finsetSum]
    · exact Finset.sum_congr rfl fun k hk ↦
        integral_binomial_term_betaMeasure ha hb (Finset.mem_Iic.1 hk) (η k)
    · intro k _
      have hf : Continuous fun p : ℝ ↦ (n.choose k * p ^ k * (1 - p) ^ (n - k)) * (η k - p) ^ 2 :=
        by fun_prop
      obtain ⟨C, hC⟩ :=
        isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hf.continuousOn
      exact Integrable.of_bound hf.aestronglyMeasurable C
        ((ae_mem_Icc_betaMeasure a b).mono fun x hx ↦ hC x hx)
  rw [hdecom δ, hdecom (fun k ↦ ((k : ℝ) + a) / (n + a + b))]
  simp only [sub_self, sq, mul_zero, add_zero, mul_add, Finset.sum_add_distrib]

/-- For positive shape parameters `a, b > 0`, the posterior mean `k ↦ (k + a) / (n + a + b)` is a
Bayes estimator of the binomial proportion under squared-error loss and the `Beta(a, b)` prior on
`[0, 1]`. -/
theorem isBayesRule_binomial_beta (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsBayesRule (fun (δ : ℕ → ℝ) (p : I) ↦ ∫ k, (δ k - (p : ℝ)) ^ 2 ∂Bin(n, p))
      ((betaMeasure a b).map (Set.projIcc (0 : ℝ) 1 zero_le_one))
      (fun k ↦ ((k : ℝ) + a) / (n + a + b)) := by
  have := isProbabilityMeasureBeta ha hb
  refine ⟨integrable_integral_sub_sq_binomial n _ _, fun δ _ ↦ ?_⟩
  rw [integral_binomial_sub_sq_betaMeasure n ha hb δ]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun k hk ↦
    mul_nonneg (betaBinomialWeight_pos ha hb (Finset.mem_Iic.1 hk)).le (sq_nonneg _))

/-- Every Bayes estimator of a binomial proportion under squared-error loss and a `Beta(a, b)`
prior (`a, b > 0`) agrees with `k ↦ (k + a) / (n + a + b)` on `{0, …, n}`. -/
theorem eq_add_div_of_isBayesRule_binomial_beta (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {δ : ℕ → ℝ}
    (hδ : IsBayesRule (fun (δ : ℕ → ℝ) (p : I) ↦ ∫ k, (δ k - (p : ℝ)) ^ 2 ∂Bin(n, p))
      ((betaMeasure a b).map (Set.projIcc (0 : ℝ) 1 zero_le_one)) δ) :
    ∀ k ≤ n, δ k = ((k : ℝ) + a) / (n + a + b) := by
  have := isProbabilityMeasureBeta ha hb
  have hle := hδ.integral_le (fun k ↦ ((k : ℝ) + a) / (n + a + b))
    (integrable_integral_sub_sq_binomial n _ _)
  rw [integral_binomial_sub_sq_betaMeasure n ha hb δ] at hle
  have hnonneg : ∀ k ∈ Finset.Iic n,
      0 ≤ (n.choose k * beta (a + k) (b + (n - k : ℕ)) / beta a b) *
        (δ k - ((k : ℝ) + a) / (n + a + b)) ^ 2 := fun k hk ↦
    mul_nonneg (betaBinomialWeight_pos ha hb (Finset.mem_Iic.1 hk)).le (sq_nonneg _)
  have hsum_zero : ∑ k ∈ Finset.Iic n,
      (n.choose k * beta (a + k) (b + (n - k : ℕ)) / beta a b) *
        (δ k - ((k : ℝ) + a) / (n + a + b)) ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg hnonneg)
  intro k hk
  have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum_zero k (Finset.mem_Iic.2 hk)
  have hsq0 := (mul_eq_zero.1 hk0).resolve_left (betaBinomialWeight_pos ha hb hk).ne'
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq0)

/-- For positive shape parameters `a, b > 0`, the Bayes estimator `k ↦ (k + a) / (n + a + b)` is
admissible for estimating a binomial proportion under squared-error loss. -/
theorem isAdmissibleRisk_binomial_add_div (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsAdmissibleRisk (fun (δ : ℕ → ℝ) (p : I) ↦ ∫ k, (δ k - (p : ℝ)) ^ 2 ∂Bin(n, p))
      (fun k ↦ ((k : ℝ) + a) / (n + a + b)) := by
  have := isProbabilityMeasureBeta ha hb
  refine (isBayesRule_binomial_beta n ha hb).isAdmissibleRisk_of_unique
    (fun δ _ ↦ integrable_integral_sub_sq_binomial n δ _) fun δ hδ ↦ funext fun p ↦ ?_
  have heq := eq_add_div_of_isBayesRule_binomial_beta n ha hb hδ
  refine integral_congr_ae ?_
  filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(n, p)))] with k hk
  rw [heq k hk]

/-- **Minimax estimation of a binomial proportion.** For `n ≠ 0`, the constant-risk estimator
`k ↦ (k + √n / 2) / (n + √n)` is minimax under squared-error loss, with minimax risk
`1 / (4 * (1 + √n) ^ 2)`. Moreover, `Beta(√n / 2, √n / 2)` is least favorable: every Bayes rule
for any probability prior on `[0, 1]` has Bayes risk at most `1 / (4 * (1 + √n) ^ 2)`. -/
theorem isMinimaxRule_binomial_sqrt {n : ℕ} (hn : n ≠ 0) :
    let R : (ℕ → ℝ) → I → ℝ := fun δ p ↦ ∫ k, (δ k - (p : ℝ)) ^ 2 ∂Bin(n, p)
    let δ₀ : ℕ → ℝ := fun k ↦ ((k : ℝ) + √n / 2) / (n + √n)
    IsMinimaxRule R δ₀ ∧
      ∀ (π' : Measure I) [IsProbabilityMeasure π'],
        ∀ δ', IsBayesRule R π' δ' → ∫ p, R δ' p ∂π' ≤ 1 / (4 * (1 + √n) ^ 2) := by
  intro R δ₀
  have hpos : 0 < √n / 2 := by
    have : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    positivity
  have := isProbabilityMeasureBeta hpos hpos
  have halg : (fun k : ℕ ↦ ((k : ℝ) + √n / 2) / (n + √n / 2 + √n / 2)) = δ₀ :=
    funext fun k ↦ by simp only [δ₀]; ring
  exact isMinimaxRule_of_isBayesRule_const (halg ▸ isBayesRule_binomial_beta n hpos hpos)
    (fun δ ↦ integrable_integral_sub_sq_binomial n δ _) (integral_sqrt_div_sub_sq_binomial hn)

/-! ### Randomized rules with actions in `[0, 1]` -/

/-- Exact variance decomposition of the squared-error risk of a randomized rule on `Bin(n, p)`:
its risk equals the risk of its deterministic conditional mean `k ↦ ∫ x, x ∂κ k` plus the
expected conditional variance. -/
theorem risk_binomial_eq_add_integral_variance (n : ℕ) (κ : Kernel ℕ ℝ) [IsMarkovKernel κ]
    (hκ : ∀ k ≤ n, MemLp id 2 (κ k)) (p : I) :
    risk (binomial n) (fun (p : I) (x : ℝ) ↦ (x - p) ^ 2) κ p =
      (∫ k, ((∫ x, x ∂κ k) - (p : ℝ)) ^ 2 ∂Bin(n, p)) + ∫ k, Var[id; κ k] ∂Bin(n, p) := by
  have hint_sq (k : ℕ) (hk : k ≤ n) : Integrable (fun x : ℝ ↦ (x - (p : ℝ)) ^ 2) (κ k) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).1 ((hκ k hk).sub (memLp_const (p : ℝ)))
  have hbind : Integrable (fun x : ℝ ↦ (x - (p : ℝ)) ^ 2) (κ ∘ₘ Bin(n, p)) := by
    have hcomp_sum : ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ n) →
        Integrable (fun x : ℝ ↦ (x - (p : ℝ)) ^ 2)
          (κ ∘ₘ ∑ k ∈ s, ENNReal.ofReal ((n.choose k) * (p : ℝ) ^ k * (1 - p) ^ (n - k)) •
            Measure.dirac k) := by
      classical
      intro s
      refine Finset.induction_on s (by simp) fun k s hks ih hs ↦ ?_
      rw [Finset.sum_insert hks, Measure.comp_add, Measure.comp_smul,
        Measure.dirac_bind κ.measurable]
      exact ((hint_sq k (hs k (Finset.mem_insert_self _ _))).smul_measure
        ENNReal.ofReal_ne_top).add_measure
        (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
    rw [binomial_eq_sum_dirac]
    exact hcomp_sum (Finset.Iic n) fun k hk ↦ Finset.mem_Iic.1 hk
  rw [risk_eq_integral_integral hbind,
    ← integral_add (integrable_binomial _) (integrable_binomial _)]
  refine integral_congr_ae ?_
  filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(n, p)))] with k hk
  simpa only [id_eq, add_comm] using integral_sub_sq_eq_variance_add (hκ k hk) (p : ℝ)

private theorem risk_binomial_unitInterval_eq_add_variance (n : ℕ) (κ : Kernel ℕ I)
    [IsMarkovKernel κ] (p : I) :
    risk (binomial n) (fun p a : I ↦ ((a : ℝ) - p) ^ 2) κ p =
      (∫ k, ((∫ a : I, (a : ℝ) ∂κ k) - (p : ℝ)) ^ 2 ∂Bin(n, p)) +
        ∫ k, Var[id; (κ.map (Subtype.val : I → ℝ)) k] ∂Bin(n, p) := by
  have : IsMarkovKernel (κ.map (Subtype.val : I → ℝ)) :=
    Kernel.IsMarkovKernel.map κ continuous_subtypeVal.measurable
  have hmem (k : ℕ) : MemLp id 2 ((κ.map (Subtype.val : I → ℝ)) k) := by
    refine memLp_of_bounded (a := 0) (b := 1) ?_ measurable_id.aestronglyMeasurable 2
    rw [Kernel.map_apply _ continuous_subtypeVal.measurable]
    exact (ae_map_iff continuous_subtypeVal.measurable.aemeasurable measurableSet_Icc).2
      (ae_of_all _ fun a ↦ a.property)
  have hr : risk (binomial n) (fun p a : I ↦ ((a : ℝ) - p) ^ 2) κ p =
      risk (binomial n) (fun (p : I) (x : ℝ) ↦ (x - p) ^ 2)
        (κ.map (Subtype.val : I → ℝ)) p := by
    rw [risk_def, risk_def, ← Measure.map_comp _ _ continuous_subtypeVal.measurable,
      integral_map continuous_subtypeVal.measurable.aemeasurable (by fun_prop)]
  rw [hr, risk_binomial_eq_add_integral_variance n _ (fun k _ ↦ hmem k) p]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
  dsimp only
  congr 2
  rw [Kernel.map_apply _ continuous_subtypeVal.measurable]
  exact integral_map (f := fun x : ℝ ↦ x) continuous_subtypeVal.measurable.aemeasurable
    continuous_id.measurable.aestronglyMeasurable

private theorem integrable_integral_variance_binomial (n : ℕ) (κ : Kernel ℕ I)
    (π : Measure I) [IsFiniteMeasure π] :
    Integrable (fun p : I ↦ ∫ k, Var[id; (κ.map (Subtype.val : I → ℝ)) k] ∂Bin(n, p)) π := by
  have hcont : Continuous fun p : I ↦ ∫ k, Var[id; (κ.map (Subtype.val : I → ℝ)) k] ∂Bin(n, p) := by
    have heq : (fun p : I ↦ ∫ k, Var[id; (κ.map (Subtype.val : I → ℝ)) k] ∂Bin(n, p)) =
        fun p : I ↦ ∑ k ∈ Finset.Iic n, (n.choose k * (p : ℝ) ^ k * (1 - p) ^ (n - k)) *
          Var[id; (κ.map (Subtype.val : I → ℝ)) k] :=
      funext fun p ↦ by
        simpa only [smul_eq_mul] using integral_binomial (n := n) (p := p)
          (fun k ↦ Var[id; (κ.map (Subtype.val : I → ℝ)) k])
    rw [heq]
    fun_prop
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integrable_risk_binomial_unitInterval (n : ℕ) (κ : Kernel ℕ I) [IsMarkovKernel κ]
    (π : Measure I) [IsFiniteMeasure π] :
    Integrable (risk (binomial n) (fun p d : I ↦ ((d : ℝ) - p) ^ 2) κ) π := by
  have heq : risk (binomial n) (fun p d : I ↦ ((d : ℝ) - p) ^ 2) κ =
      (fun p : I ↦ ∫ k, ((∫ d : I, (d : ℝ) ∂κ k) - (p : ℝ)) ^ 2 ∂Bin(n, p)) +
        fun p : I ↦ ∫ k, Var[id; (κ.map (Subtype.val : I → ℝ)) k] ∂Bin(n, p) :=
    funext (risk_binomial_unitInterval_eq_add_variance n κ)
  rw [heq]
  exact (integrable_integral_sub_sq_binomial n _ π).add
    (integrable_integral_variance_binomial n κ π)

private theorem risk_binomial_projIcc_add_div (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : I) :
    risk (binomial n) (fun p d : I ↦ ((d : ℝ) - p) ^ 2)
        (Kernel.deterministic
          (fun k ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (((k : ℝ) + a) / (n + a + b))) .of_discrete)
        p =
      ∫ k, (((k : ℝ) + a) / (n + a + b) - p) ^ 2 ∂Bin(n, p) := by
  rw [risk_def, Measure.deterministic_comp_eq_map,
    integral_map Measurable.of_discrete.aemeasurable (by fun_prop)]
  refine integral_congr_ae ?_
  filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(n, p)))] with k hk
  have hmem : ((k : ℝ) + a) / (n + a + b) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
    have hk' : (k : ℝ) ≤ n := Nat.cast_le.2 hk
    linarith
  rw [Set.projIcc_of_mem zero_le_one hmem]

/-- For a `Beta(a, b)` prior (`a, b > 0`), the deterministic posterior-mean rule
`k ↦ (k + a) / (n + a + b)` is a Bayes rule among all randomized rules with actions in `[0, 1]`. -/
theorem isBayesRule_risk_binomial_beta (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let δ₀ : {κ : Kernel ℕ I // IsMarkovKernel κ} :=
      ⟨Kernel.deterministic
        (fun k ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (((k : ℝ) + a) / (n + a + b))) .of_discrete,
        inferInstance⟩
    IsBayesRule (fun κ : {κ : Kernel ℕ I // IsMarkovKernel κ} ↦
        risk (binomial n) (fun p d : I ↦ ((d : ℝ) - p) ^ 2) κ.val)
      ((betaMeasure a b).map (Set.projIcc (0 : ℝ) 1 zero_le_one)) δ₀ := by
  intro δ₀
  have := isProbabilityMeasureBeta ha hb
  refine ⟨integrable_risk_binomial_unitInterval n δ₀.val _, fun ⟨κ, hκ⟩ hκi ↦ ?_⟩
  simp_rw [δ₀, risk_binomial_projIcc_add_div n ha hb]
  refine ((isBayesRule_binomial_beta n ha hb).integral_le
    (fun k ↦ ∫ d : I, (d : ℝ) ∂κ k) (integrable_integral_sub_sq_binomial n _ _)).trans ?_
  refine integral_mono (integrable_integral_sub_sq_binomial n _ _) hκi fun p ↦ ?_
  rw [risk_binomial_unitInterval_eq_add_variance n κ p]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ variance_nonneg _ _)

private theorem variance_eq_zero_of_integral_variance_eq_zero {n : ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (κ : Kernel ℕ I)
    (hzero : ∫ q : I, ∫ k, Var[id; (κ.map (Subtype.val : I → ℝ)) k] ∂Bin(n, q)
      ∂((betaMeasure a b).map (Set.projIcc (0 : ℝ) 1 zero_le_one)) = 0)
    {k : ℕ} (hk : k ≤ n) : Var[id; (κ.map (Subtype.val : I → ℝ)) k] = 0 := by
  have := isProbabilityMeasureBeta ha hb
  have hvar_ae := (integral_eq_zero_iff_of_nonneg
    (fun _ ↦ integral_nonneg fun _ ↦ variance_nonneg _ _)
    (integrable_integral_variance_binomial n κ _)).1 hzero
  obtain ⟨q, hq_var, hq_ioo⟩ := (hvar_ae.and ae_mem_Ioo_map_projIcc_betaMeasure).exists
  dsimp only [Pi.zero_apply] at hq_var
  rw [integral_binomial] at hq_var
  have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg binomial_nonneg (variance_nonneg _ _)).1
    (by simpa only [smul_eq_mul] using hq_var) k (Finset.mem_Iic.2 hk)
  have hcoeff : 0 < (n.choose k : ℝ) * (q : ℝ) ^ k * (1 - q) ^ (n - k) := by
    have : (0 : ℝ) < n.choose k := Nat.cast_pos.2 (Nat.choose_pos hk)
    have hq0 : (0 : ℝ) < q := hq_ioo.1
    have hq1 : (0 : ℝ) < 1 - q := sub_pos.2 hq_ioo.2
    positivity
  exact (mul_eq_zero.1 hsum0).resolve_left hcoeff.ne'

/-- For `a, b > 0`, the deterministic posterior-mean rule `k ↦ (k + a) / (n + a + b)` is
admissible among all randomized rules with actions in `[0, 1]`. -/
theorem isAdmissibleRisk_risk_binomial_add_div (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let δ₀ : {κ : Kernel ℕ I // IsMarkovKernel κ} :=
      ⟨Kernel.deterministic
        (fun k ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (((k : ℝ) + a) / (n + a + b))) .of_discrete,
        inferInstance⟩
    IsAdmissibleRisk (fun κ : {κ : Kernel ℕ I // IsMarkovKernel κ} ↦
        risk (binomial n) (fun p d : I ↦ ((d : ℝ) - p) ^ 2) κ.val) δ₀ := by
  intro δ₀
  set π := (betaMeasure a b).map (Set.projIcc (0 : ℝ) 1 zero_le_one)
  have := isProbabilityMeasureBeta ha hb
  refine (isBayesRule_risk_binomial_beta n ha hb).isAdmissibleRisk_of_unique
    (fun κ _ ↦ let _ := κ.property; integrable_risk_binomial_unitInterval n κ.val π)
    fun ⟨κ, hκ⟩ hBayes ↦ funext fun p ↦ ?_
  have hle : ∫ q, ((∫ k, ((∫ d : I, (d : ℝ) ∂κ k) - (q : ℝ)) ^ 2 ∂Bin(n, q)) +
      ∫ k, Var[id; (κ.map (Subtype.val : I → ℝ)) k] ∂Bin(n, q)) ∂π ≤
      ∫ q, ∫ k, (((k : ℝ) + a) / (n + a + b) - q) ^ 2 ∂Bin(n, q) ∂π := by
    simpa only [δ₀, risk_binomial_projIcc_add_div n ha hb,
      risk_binomial_unitInterval_eq_add_variance n κ] using
      hBayes.integral_le δ₀ (integrable_risk_binomial_unitInterval n δ₀.val π)
  obtain ⟨hmean_bayes, hvar_zero⟩ := isBayesRule_and_rem_eq_zero
    (isBayesRule_binomial_beta n ha hb)
    (integrable_integral_sub_sq_binomial n _ π)
    (integrable_integral_variance_binomial n κ π)
    (fun _ ↦ integral_nonneg fun _ ↦ variance_nonneg _ _) hle
  have hmean_eq := eq_add_div_of_isBayesRule_binomial_beta n ha hb hmean_bayes
  rw [risk_binomial_unitInterval_eq_add_variance n κ p, risk_binomial_projIcc_add_div n ha hb p]
  have hv0 : ∫ k, Var[id; (κ.map (Subtype.val : I → ℝ)) k] ∂Bin(n, p) = 0 :=
    integral_eq_zero_of_ae <|
      (ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(n, p)))).mono fun k hk ↦
        variance_eq_zero_of_integral_variance_eq_zero ha hb κ hvar_zero hk
  rw [hv0, add_zero]
  refine integral_congr_ae ?_
  filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(n, p)))] with k hk
  rw [hmean_eq k hk]

/-- **Minimax estimation among randomized rules.** For `n ≠ 0`, the deterministic shrinkage rule
`k ↦ (k + √n / 2) / (n + √n)` is minimax among all Markov kernels `κ : Kernel ℕ I` under
squared-error loss, and `Beta(√n / 2, √n / 2)` is least favorable. -/
theorem isMinimaxRule_risk_binomial_sqrt {n : ℕ} (hn : n ≠ 0) :
    let R : {κ : Kernel ℕ I // IsMarkovKernel κ} → I → ℝ :=
      fun κ ↦ risk (binomial n) (fun p d : I ↦ ((d : ℝ) - p) ^ 2) κ.val
    let δ₀ : {κ : Kernel ℕ I // IsMarkovKernel κ} :=
      ⟨Kernel.deterministic
        (fun k ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (((k : ℝ) + √n / 2) / (n + √n))) .of_discrete,
        inferInstance⟩
    IsMinimaxRule R δ₀ ∧
      ∀ (π' : Measure I) [IsProbabilityMeasure π'],
        ∀ δ', IsBayesRule R π' δ' → ∫ p, R δ' p ∂π' ≤ 1 / (4 * (1 + √n) ^ 2) := by
  intro R δ₀
  have hpos : 0 < √n / 2 := by
    have : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    positivity
  have := isProbabilityMeasureBeta hpos hpos
  have halg : (fun k : ℕ ↦ Set.projIcc (0 : ℝ) 1 zero_le_one
      (((k : ℝ) + √n / 2) / (n + √n / 2 + √n / 2))) =
      fun k : ℕ ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (((k : ℝ) + √n / 2) / (n + √n)) :=
    funext fun k ↦ by congr 1; ring
  refine isMinimaxRule_of_isBayesRule_const
    (by simpa only [δ₀, halg] using isBayesRule_risk_binomial_beta n hpos hpos)
    (fun κ ↦ let _ := κ.property; integrable_risk_binomial_unitInterval n κ.val _) fun p ↦ ?_
  have hr := risk_binomial_projIcc_add_div n hpos hpos p
  simp only [show (n : ℝ) + √n / 2 + √n / 2 = n + √n by ring] at hr
  exact hr.trans (integral_sqrt_div_sub_sq_binomial hn p)

/-! ### Independent Bernoulli trials -/

private theorem map_card_filter_pi_bernoulliMeasure {ι : Type*} [Fintype ι] (p : I) :
    (Measure.pi fun _ : ι ↦ Ber(true, false, p)).map (fun x ↦ #{i | x i = true}) =
      Bin(Fintype.card ι, p) := by
  have h := Probability.hasLaw_card_filter_mem_pi (fun _ : ι ↦ Ber(true, false, p))
    (s := fun _ ↦ ({true} : Set Bool)) (fun _ ↦ (measurableSet_singleton _).nullMeasurableSet)
  have hp : Ber(true, false, p).real {true} = p := by simp
  simpa only [hp, Subtype.coe_eta, Probability.poissonBinomialMeasure_const,
    Set.mem_singleton_iff] using h.map_eq

private theorem measureReal_pi_bernoulliMeasure_singleton_eq_pow {ι : Type*} [Fintype ι]
    (p : I) (x : ι → Bool) :
    (Measure.pi fun _ : ι ↦ Ber(true, false, p)).real {x} =
      (p : ℝ) ^ #{i | x i = true} * (1 - p) ^ (Fintype.card ι - #{i | x i = true}) := by
  rw [measureReal_pi_bernoulliMeasure_singleton, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const]
  have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i ↦ x i = true)
  rw [Finset.card_univ] at hsum
  have hsub : #{i | ¬x i = true} = Fintype.card ι - #{i | x i = true} := by omega
  rw [hsub]

/-- On the fiber `F_k = {x : ι → Bool | #{i | x i = true} = k}` (`k ≤ card ι`), the weighted
squared-error sum splits into the binomial weight times `(r k - p)²` plus the weighted within-fiber
squared deviation from the fiber average `r k`. -/
private theorem fiber_pi_bernoulliMeasure_sub_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : (ι → Bool) → ℝ) (p : I) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    let S (x : ι → Bool) : ℕ := #{i | x i = true}
    let F : Finset (ι → Bool) := univ.filter fun x ↦ S x = k
    let r : ℝ := (((Fintype.card ι).choose k : ℝ))⁻¹ * ∑ x ∈ F, δ x
    ∑ x ∈ F, (p : ℝ) ^ S x * (1 - p) ^ (Fintype.card ι - S x) * (δ x - p) ^ 2 =
      ((Fintype.card ι).choose k * (p : ℝ) ^ k * (1 - p) ^ (Fintype.card ι - k)) * (r - p) ^ 2 +
        ∑ x ∈ F, (p : ℝ) ^ S x * (1 - p) ^ (Fintype.card ι - S x) * (δ x - r) ^ 2 := by
  intro S F r
  set n := Fintype.card ι
  -- Evaluating the law of `S` at `p = 1/2` gives `#F = n.choose k`.
  have hF_card : (#F : ℝ) = n.choose k := by
    let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hbin := congrArg (fun μ : Measure ℕ ↦ μ.real {k})
      (map_card_filter_pi_bernoulliMeasure (ι := ι) half)
    rw [map_measureReal_apply Measurable.of_discrete (measurableSet_singleton k),
      binomial_real_singleton,
      show (fun x : ι → Bool ↦ S x) ⁻¹' {k} = (F : Set (ι → Bool)) by ext x; simp [F, S],
      ← sum_measureReal_singleton F] at hbin
    have hpow (m : ℕ) (hm : m ≤ n) :
        (1 / 2 : ℝ) ^ m * (1 - 1 / 2) ^ (n - m) = (1 / 2 : ℝ) ^ n := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_of_le hm]
    have hhalf (x : ι → Bool) (_ : x ∈ F) :
        (Measure.pi fun _ : ι ↦ Ber(true, false, half)).real {x} = (1 / 2 : ℝ) ^ n := by
      rw [measureReal_pi_bernoulliMeasure_singleton_eq_pow]
      exact hpow _ (Finset.card_filter_le _ _)
    rw [Finset.sum_congr rfl hhalf, Finset.sum_const, nsmul_eq_mul] at hbin
    simp only [half, mul_assoc] at hbin
    rw [show (1 / 2 : ℝ) ^ k * (1 - 1 / 2) ^ (Fintype.card ι - k) = (1 / 2 : ℝ) ^ n from
      hpow k hk] at hbin
    exact mul_right_cancel₀ (by positivity : (1 / 2 : ℝ) ^ n ≠ 0) hbin
  have hck : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk).ne'
  have hsum_dev : ∑ x ∈ F, (δ x - r) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hF_card]
    simp only [r]
    rw [← mul_assoc, mul_inv_cancel₀ hck, one_mul, sub_self]
  have hsplit : ∑ x ∈ F, (δ x - (p : ℝ)) ^ 2 =
      (n.choose k : ℝ) * (r - p) ^ 2 + ∑ x ∈ F, (δ x - r) ^ 2 := by
    have hterm (x : ι → Bool) :
        (δ x - (p : ℝ)) ^ 2 = (r - p) ^ 2 + 2 * (r - p) * (δ x - r) + (δ x - r) ^ 2 := by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_dev, mul_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, hF_card]
  have hpull (f : (ι → Bool) → ℝ) :
      ∑ x ∈ F, (p : ℝ) ^ S x * (1 - p) ^ (n - S x) * f x =
        (p : ℝ) ^ k * (1 - p) ^ (n - k) * ∑ x ∈ F, f x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.1 hx).2]
  rw [hpull, hpull, hsplit]
  ring

/-- Exact Pythagorean fiberwise decomposition of the squared-error risk of an estimator
`δ : (ι → Bool) → ℝ` over the sufficient success count `S(x) = #{i | x i = true}`: the risk
equals the binomial risk of the fiberwise average `r` plus the expected within-fiber squared
deviation from `r ∘ S`. -/
theorem integral_pi_bernoulliMeasure_sub_sq_eq_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : (ι → Bool) → ℝ) (p : I) :
    let S (x : ι → Bool) : ℕ := #{i | x i = true}
    let r (k : ℕ) : ℝ :=
      (((Fintype.card ι).choose k : ℝ))⁻¹ * ∑ x ∈ univ.filter (fun x ↦ S x = k), δ x
    ∫ x, (δ x - (p : ℝ)) ^ 2 ∂(Measure.pi fun _ : ι ↦ Ber(true, false, p)) =
      (∫ k, (r k - (p : ℝ)) ^ 2 ∂Bin(Fintype.card ι, p)) +
        ∫ x, (δ x - r (S x)) ^ 2 ∂(Measure.pi fun _ : ι ↦ Ber(true, false, p)) := by
  intro S r
  rw [integral_binomial, integral_fintype Integrable.of_finite,
    integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul, measureReal_pi_bernoulliMeasure_singleton_eq_pow]
  have hmaps : ∀ x ∈ (univ : Finset (ι → Bool)), S x ∈ Finset.Iic (Fintype.card ι) := fun x _ ↦
    Finset.mem_Iic.2 (Finset.card_filter_le _ _)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps,
    ← Finset.sum_fiberwise_of_maps_to (g := S) (t := Finset.Iic (Fintype.card ι)) hmaps,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [fiber_pi_bernoulliMeasure_sub_sq_eq δ p (Finset.mem_Iic.1 hk)]
  congr 1
  exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.1 hx).2]

/-- The squared-error risk of any estimator of `n` independent Bernoulli trials is continuous on
the unit interval. -/
theorem continuous_integral_pi_bernoulliMeasure_sub_sq {ι : Type*} [Fintype ι]
    (δ : (ι → Bool) → ℝ) :
    Continuous fun p : I ↦
      ∫ x, (δ x - (p : ℝ)) ^ 2 ∂(Measure.pi fun _ : ι ↦ Ber(true, false, p)) := by
  classical
  have heq : (fun p : I ↦
      ∫ x, (δ x - (p : ℝ)) ^ 2 ∂(Measure.pi fun _ : ι ↦ Ber(true, false, p))) =
      fun p : I ↦ ∑ x : ι → Bool,
        ((p : ℝ) ^ #{i | x i = true} * (1 - p) ^ (Fintype.card ι - #{i | x i = true})) *
          (δ x - p) ^ 2 := by
    funext p
    rw [integral_fintype Integrable.of_finite]
    simp_rw [smul_eq_mul, measureReal_pi_bernoulliMeasure_singleton_eq_pow]
  rw [heq]
  fun_prop

private theorem integrable_integral_pi_bernoulliMeasure_sub_sq {ι : Type*} [Fintype ι]
    (δ : (ι → Bool) → ℝ) (π : Measure I) [IsFiniteMeasure π] :
    Integrable (fun p : I ↦
      ∫ x, (δ x - (p : ℝ)) ^ 2 ∂(Measure.pi fun _ : ι ↦ Ber(true, false, p))) π :=
  (continuous_integral_pi_bernoulliMeasure_sub_sq δ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- For positive shape parameters `a, b > 0`, the posterior-mean shrinkage estimator
`x ↦ (#{i | x i = true} + a) / (card ι + a + b)` is a Bayes estimator of the Bernoulli proportion
from independent trials under squared-error loss and the `Beta(a, b)` prior on `[0, 1]`. -/
theorem isBayesRule_pi_bernoulliMeasure_beta {ι : Type*} [Fintype ι] {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    IsBayesRule (fun (δ : (ι → Bool) → ℝ) (p : I) ↦
        ∫ x, (δ x - (p : ℝ)) ^ 2 ∂(Measure.pi fun _ : ι ↦ Ber(true, false, p)))
      ((betaMeasure a b).map (Set.projIcc (0 : ℝ) 1 zero_le_one))
      (fun x ↦ ((#{i | x i = true} : ℝ) + a) / (Fintype.card ι + a + b)) := by
  classical
  set π := (betaMeasure a b).map (Set.projIcc (0 : ℝ) 1 zero_le_one)
  have := isProbabilityMeasureBeta ha hb
  have hrisk_eq (p : I) :
      ∫ x, (((#{i | x i = true} : ℝ) + a) / (Fintype.card ι + a + b) - p) ^ 2
        ∂(Measure.pi fun _ : ι ↦ Ber(true, false, p)) =
      ∫ k, (((k : ℝ) + a) / (Fintype.card ι + a + b) - p) ^ 2 ∂Bin(Fintype.card ι, p) := by
    rw [← map_card_filter_pi_bernoulliMeasure p, integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  refine ⟨integrable_integral_pi_bernoulliMeasure_sub_sq _ π, fun δ _ ↦ ?_⟩
  simp_rw [hrisk_eq]
  set r : ℕ → ℝ := fun k ↦
    (((Fintype.card ι).choose k : ℝ))⁻¹ *
      ∑ x ∈ univ.filter (fun x : ι → Bool ↦ #{i | x i = true} = k), δ x
  refine ((isBayesRule_binomial_beta (Fintype.card ι) ha hb).integral_le r
    (integrable_integral_sub_sq_binomial _ r π)).trans ?_
  refine integral_mono (integrable_integral_sub_sq_binomial _ r π)
    (integrable_integral_pi_bernoulliMeasure_sub_sq δ π) fun p ↦ ?_
  rw [integral_pi_bernoulliMeasure_sub_sq_eq_add δ p]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

private theorem eq_comp_of_integral_pi_bernoulliMeasure_sub_sq_eq_zero {ι : Type*} [Fintype ι]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {δ : (ι → Bool) → ℝ} {r : ℕ → ℝ}
    (hzero : ∫ p : I, ∫ x, (δ x - r #{i | x i = true}) ^ 2
        ∂(Measure.pi fun _ : ι ↦ Ber(true, false, p))
        ∂((betaMeasure a b).map (Set.projIcc (0 : ℝ) 1 zero_le_one)) = 0)
    (hint : Integrable (fun p : I ↦ ∫ x, (δ x - r #{i | x i = true}) ^ 2
        ∂(Measure.pi fun _ : ι ↦ Ber(true, false, p)))
        ((betaMeasure a b).map (Set.projIcc (0 : ℝ) 1 zero_le_one))) :
    ∀ x : ι → Bool, δ x = r #{i | x i = true} := by
  classical
  have := isProbabilityMeasureBeta ha hb
  have hrem_ae := (integral_eq_zero_iff_of_nonneg
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hint).1 hzero
  obtain ⟨p, hp_zero, hp_ioo⟩ := (hrem_ae.and ae_mem_Ioo_map_projIcc_betaMeasure).exists
  dsimp only [Pi.zero_apply] at hp_zero
  rw [integral_fintype Integrable.of_finite] at hp_zero
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
    mul_nonneg measureReal_nonneg (sq_nonneg _)).1
    (by simpa only [smul_eq_mul] using hp_zero)
  intro x
  have hpos : 0 < (Measure.pi fun _ : ι ↦ Ber(true, false, p)).real {x} := by
    rw [measureReal_pi_bernoulliMeasure_singleton]
    refine Finset.prod_pos fun i _ ↦ ?_
    cases x i
    · exact sub_pos.2 hp_ioo.2
    · exact hp_ioo.1
  have hsq0 := (mul_eq_zero.1 (hterm0 x (Finset.mem_univ x))).resolve_left hpos.ne'
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq0)

/-- Every Bayes estimator of a Bernoulli proportion from `n` independent trials under
squared-error loss and a `Beta(a, b)` prior (`a, b > 0`) equals
`x ↦ (#{i | x i = true} + a) / (card ι + a + b)` at every sample outcome. -/
theorem eq_add_div_of_isBayesRule_pi_bernoulliMeasure_beta {ι : Type*} [Fintype ι] {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {δ : (ι → Bool) → ℝ}
    (hδ : IsBayesRule (fun (δ : (ι → Bool) → ℝ) (p : I) ↦
        ∫ x, (δ x - (p : ℝ)) ^ 2 ∂(Measure.pi fun _ : ι ↦ Ber(true, false, p)))
      ((betaMeasure a b).map (Set.projIcc (0 : ℝ) 1 zero_le_one)) δ) :
    δ = fun x ↦ ((#{i | x i = true} : ℝ) + a) / (Fintype.card ι + a + b) := by
  classical
  set n := Fintype.card ι
  set π := (betaMeasure a b).map (Set.projIcc (0 : ℝ) 1 zero_le_one)
  have := isProbabilityMeasureBeta ha hb
  set r : ℕ → ℝ := fun k ↦
    ((n.choose k : ℝ))⁻¹ * ∑ x ∈ univ.filter (fun x : ι → Bool ↦ #{i | x i = true} = k), δ x
  have hrem_int : Integrable (fun p : I ↦
      ∫ x, (δ x - r #{i | x i = true}) ^ 2 ∂(Measure.pi fun _ : ι ↦ Ber(true, false, p))) π := by
    have heq : (fun p : I ↦
        ∫ x, (δ x - r #{i | x i = true}) ^ 2 ∂(Measure.pi fun _ : ι ↦ Ber(true, false, p))) =
        (fun p : I ↦ ∫ x, (δ x - (p : ℝ)) ^ 2 ∂(Measure.pi fun _ : ι ↦ Ber(true, false, p))) -
          fun p : I ↦ ∫ k, (r k - (p : ℝ)) ^ 2 ∂Bin(n, p) :=
      funext fun p ↦ by
        simp only [Pi.sub_apply]
        linarith [integral_pi_bernoulliMeasure_sub_sq_eq_add δ p]
    rw [heq]
    exact (integrable_integral_pi_bernoulliMeasure_sub_sq δ π).sub
      (integrable_integral_sub_sq_binomial n r π)
  have hle : ∫ p : I, ((∫ k, (r k - (p : ℝ)) ^ 2 ∂Bin(n, p)) +
      ∫ x, (δ x - r #{i | x i = true}) ^ 2 ∂(Measure.pi fun _ : ι ↦ Ber(true, false, p))) ∂π ≤
      ∫ p : I, ∫ k, (((k : ℝ) + a) / (n + a + b) - p) ^ 2 ∂Bin(n, p) ∂π := by
    have h0 := hδ.integral_le (fun x ↦ ((#{i | x i = true} : ℝ) + a) / (n + a + b))
      (integrable_integral_pi_bernoulliMeasure_sub_sq _ π)
    simp_rw [integral_pi_bernoulliMeasure_sub_sq_eq_add δ] at h0
    refine h0.trans_eq (integral_congr_ae (ae_of_all _ fun p ↦ ?_))
    dsimp only [n]
    rw [← map_card_filter_pi_bernoulliMeasure p, integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  obtain ⟨hr_bayes, hrem_zero⟩ := isBayesRule_and_rem_eq_zero
    (isBayesRule_binomial_beta n ha hb) (integrable_integral_sub_sq_binomial n r π) hrem_int
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hle
  have hr_eq := eq_add_div_of_isBayesRule_binomial_beta n ha hb hr_bayes
  have hfiber := eq_comp_of_integral_pi_bernoulliMeasure_sub_sq_eq_zero ha hb hrem_zero hrem_int
  funext x
  rw [hfiber x, hr_eq _ (Finset.card_filter_le _ _)]

/-- For positive shape parameters `a, b > 0`, the Bayes estimator
`x ↦ (#{i | x i = true} + a) / (card ι + a + b)` is admissible for estimating a Bernoulli
proportion from independent trials under squared-error loss. -/
theorem isAdmissibleRisk_pi_bernoulliMeasure_add_div {ι : Type*} [Fintype ι] {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IsAdmissibleRisk (fun (δ : (ι → Bool) → ℝ) (p : I) ↦
        ∫ x, (δ x - (p : ℝ)) ^ 2 ∂(Measure.pi fun _ : ι ↦ Ber(true, false, p)))
      (fun x ↦ ((#{i | x i = true} : ℝ) + a) / (Fintype.card ι + a + b)) := by
  have := isProbabilityMeasureBeta ha hb
  refine (isBayesRule_pi_bernoulliMeasure_beta (ι := ι) ha hb).isAdmissibleRisk_of_unique
    (fun δ _ ↦ integrable_integral_pi_bernoulliMeasure_sub_sq δ _) fun δ hδ ↦ ?_
  rw [eq_add_div_of_isBayesRule_pi_bernoulliMeasure_beta ha hb hδ]

/-- **Minimax estimation of a Bernoulli proportion from `n` independent trials.** For a nonempty
finite sample indexed by `ι` of cardinality `n`, the constant-risk estimator
`x ↦ (#{i | x i = true} + √n / 2) / (n + √n)` is minimax under squared-error loss with minimax
risk `1 / (4 * (1 + √n) ^ 2)`, and `Beta(√n / 2, √n / 2)` is a least favorable prior. -/
theorem isMinimaxRule_pi_bernoulliMeasure_sqrt {ι : Type*} [Fintype ι] [Nonempty ι] :
    let R : ((ι → Bool) → ℝ) → I → ℝ := fun δ p ↦
      ∫ x, (δ x - (p : ℝ)) ^ 2 ∂(Measure.pi fun _ : ι ↦ Ber(true, false, p))
    let δ₀ : (ι → Bool) → ℝ := fun x ↦
      ((#{i | x i = true} : ℝ) + √(Fintype.card ι) / 2) / (Fintype.card ι + √(Fintype.card ι))
    IsMinimaxRule R δ₀ ∧
      ∀ (π' : Measure I) [IsProbabilityMeasure π'],
        ∀ δ', IsBayesRule R π' δ' → ∫ p, R δ' p ∂π' ≤ 1 / (4 * (1 + √(Fintype.card ι)) ^ 2) := by
  intro R δ₀
  set n := Fintype.card ι
  have hn : n ≠ 0 := Fintype.card_ne_zero
  have hpos : 0 < √n / 2 := by
    have : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    positivity
  have := isProbabilityMeasureBeta hpos hpos
  have halg : (fun x : ι → Bool ↦
      ((#{i | x i = true} : ℝ) + √n / 2) / (n + √n / 2 + √n / 2)) = δ₀ :=
    funext fun x ↦ by simp only [δ₀, n]; ring
  refine isMinimaxRule_of_isBayesRule_const
    (halg ▸ isBayesRule_pi_bernoulliMeasure_beta (ι := ι) hpos hpos)
    (fun δ ↦ integrable_integral_pi_bernoulliMeasure_sub_sq δ _) fun p ↦ ?_
  rw [← integral_sqrt_div_sub_sq_binomial hn p, ← map_card_filter_pi_bernoulliMeasure p,
    integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]

end TauCeti
