/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.Moments.Covariance.Sum
import TauCeti.Probability.Moments.Covariance.WeightedSum
import TauCeti.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure
import TauCeti.Topology.UnitInterval.Half

/-!
# Variance of an ensemble average

For `B ≥ 1` square-integrable predictions with common variance `σ²` and pairwise covariance
`ρ σ²`, the variance of the average is `σ² (ρ + (1 - ρ) / B)`. The proof specializes the
finite-set formula `TauCeti.variance_average_of_eq`. The upper and lower bounds also allow
unequal variances and covariances.

* `TauCeti.variance_ensembleAverage` gives the identity. With `B ≥ 2` the variance is at
  least `ρ σ²`, without a separate assumption that `ρ ≤ 1`.
* For `B ≥ 2` and `σ ≠ 0`, `TauCeti.correlation_mem_Icc_of_equicorrelated` bounds `ρ` between
  `-1 / (B - 1)` and `1`. By `TauCeti.variance_ensembleAverage_eq_zero_iff` the lower endpoint
  is exactly the case of zero variance.
* `TauCeti.variance_ensembleAverage_anti` and `TauCeti.tendsto_variance_ensembleAverage`
  give monotonicity for positive sizes and the limiting variance of an infinite sequence.
* `TauCeti.integral_ensembleAverage_sub_sq` combines the formula with the bias term.

## References

* L. Breiman, *Bagging predictors*, Machine Learning 24 (1996), 123–140.
* L. Breiman, *Random forests*, Machine Learning 45 (2001), 5–32.
* T. Hastie, R. Tibshirani and J. Friedman, *The Elements of Statistical Learning*, 2nd ed.,
  Springer, 2009, Section 15.2, equation (15.1), p. 588.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

namespace TauCeti

section EnsembleAverage

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Variance of an ensemble average.** For `B ≥ 1` square-integrable predictions on a finite
measure space with common variance `σ²` and common pairwise covariance `ρ σ²`, the average
`(∑ i, f i) / B` has variance `σ² (ρ + (1 - ρ) / B) = ρ σ² + (1 - ρ) σ² / B`. -/
theorem variance_ensembleAverage (μ : Measure Ω) [IsFiniteMeasure μ] {B : ℕ} (hB : 0 < B)
    (f : Fin B → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) (σ ρ : ℝ)
    (hvar : ∀ i, variance (f i) μ = σ ^ 2)
    (hcov : ∀ i j, i ≠ j → covariance (f i) (f j) μ = ρ * σ ^ 2) :
    variance (fun ω ↦ (∑ i, f i ω) / B) μ = σ ^ 2 * (ρ + (1 - ρ) / B) := by
  have : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  have h := variance_average_of_eq (s := (Finset.univ : Finset (Fin B))) Finset.univ_nonempty
    f (fun i _ ↦ hf i) (fun i _ ↦ hvar i) (fun i _ j _ hij ↦ hcov i j hij)
  simp only [Finset.card_univ, Fintype.card_fin] at h; rw [h]; ring

/-- **Variance upper bound for an ensemble average.** For `B ≥ 1` predictions with variances at
most `σ²` and pairwise covariances at most `ρ σ²`, the average variance is at most
`σ² (ρ + (1 - ρ) / B)`. -/
theorem variance_ensembleAverage_le (μ : Measure Ω) [IsFiniteMeasure μ] {B : ℕ} (hB : 0 < B)
    (f : Fin B → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) (σ ρ : ℝ)
    (hvar : ∀ i, variance (f i) μ ≤ σ ^ 2)
    (hcov : ∀ i j, i ≠ j → covariance (f i) (f j) μ ≤ ρ * σ ^ 2) :
    variance (fun ω ↦ (∑ i, f i ω) / B) μ ≤ σ ^ 2 * (ρ + (1 - ρ) / B) := by
  have : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  have h := variance_average_le (s := (Finset.univ : Finset (Fin B))) Finset.univ_nonempty
    f (fun i _ ↦ hf i) (fun i _ ↦ hvar i) (fun i _ j _ hij ↦ hcov i j hij)
  simp only [Finset.card_univ, Fintype.card_fin] at h; exact h.trans_eq (by ring)

/-- **Feasibility bounds on the pairwise correlation.** When `B ≥ 2` predictions have common
nonzero variance `σ²` and pairwise covariance `ρ σ²`, necessarily `-1 / (B - 1) ≤ ρ ≤ 1`. -/
theorem correlation_mem_Icc_of_equicorrelated (μ : Measure Ω) [IsFiniteMeasure μ]
    {B : ℕ} (hB : 2 ≤ B)
    (f : Fin B → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) {σ ρ : ℝ} (hσ : σ ≠ 0)
    (hvar : ∀ i, variance (f i) μ = σ ^ 2)
    (hcov : ∀ i j, i ≠ j → covariance (f i) (f j) μ = ρ * σ ^ 2) :
    ρ ∈ Set.Icc (-(1 : ℝ) / ((B : ℝ) - 1)) 1 := by
  have h := covariance_mem_Icc_of_equicorrelated
    (s := (univ : Finset (Fin B))) (by simpa using hB)
    f (fun i _ ↦ hf i) (fun i _ ↦ hvar i) (fun i _ j _ hij ↦ hcov i j hij)
  simp only [card_univ, Fintype.card_fin] at h
  refine ⟨(mul_le_mul_iff_left₀ (sq_pos_of_ne_zero hσ)).mp ?_,
    (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero hσ)).mp ?_⟩
  · simpa only [div_mul_eq_mul_div₀, neg_mul, one_mul] using h.left
  · simpa only [one_mul] using h.right

/-- **Zero variance characterization.** For `B ≥ 2` predictions with common nonzero variance `σ²`
and pairwise covariance `ρ σ²`, the ensemble variance is `0` iff `ρ = -1 / (B - 1)`. -/
theorem variance_ensembleAverage_eq_zero_iff (μ : Measure Ω) [IsFiniteMeasure μ] {B : ℕ}
    (hB : 2 ≤ B) (f : Fin B → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) {σ ρ : ℝ} (hσ : σ ≠ 0)
    (hvar : ∀ i, variance (f i) μ = σ ^ 2)
    (hcov : ∀ i j, i ≠ j → covariance (f i) (f j) μ = ρ * σ ^ 2) :
    variance (fun ω ↦ (∑ i, f i ω) / B) μ = 0 ↔ ρ = -(1 : ℝ) / ((B : ℝ) - 1) := by
  have h := variance_average_eq_zero_iff (s := (univ : Finset (Fin B))) (by simpa using hB)
    f (fun i _ ↦ hf i) (fun i _ ↦ hvar i) (fun i _ j _ hij ↦ hcov i j hij)
  conv_rhs => rw [← mul_left_inj' (pow_ne_zero 2 hσ)]
  simpa only [card_univ, Fintype.card_fin, div_mul_eq_mul_div₀, neg_mul, one_mul] using h

/-- **Uncorrelated ensemble average (`ρ = 0`).** Averaging `B` pairwise uncorrelated
predictions of common variance `σ²` divides the variance by `B`. -/
theorem variance_ensembleAverage_of_covariance_eq_zero (μ : Measure Ω) [IsFiniteMeasure μ]
    {B : ℕ} (f : Fin B → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) (σ : ℝ)
    (hvar : ∀ i, variance (f i) μ = σ ^ 2)
    (hcov : ∀ i j, i ≠ j → covariance (f i) (f j) μ = 0) :
    variance (fun ω ↦ (∑ i, f i ω) / B) μ = σ ^ 2 / B := by
  simp_rw [div_eq_inv_mul, Finset.mul_sum]
  rw [Probability.variance_weighted_coordinate_sum_of_covariance_eq_zero
    (s := Finset.univ) (X := f) (P := μ) (fun _ ↦ (B : ℝ)⁻¹)
    (fun i _ ↦ hf i) (fun _ _ _ _ hij ↦ hcov _ _ hij)]
  simp only [hvar, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_pow, ← div_eq_mul_inv, sq, div_self_mul_self']

/-- **Pairwise independent ensemble average.** Averaging `B` pairwise independent
square-integrable predictions of common variance `σ²` divides the variance by `B`, with no
finiteness assumption on `μ`. -/
theorem variance_ensembleAverage_of_pairwise_indepFun (μ : Measure Ω) {B : ℕ}
    (f : Fin B → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) (hind : Pairwise fun i j ↦ f i ⟂ᵢ[μ] f j)
    (σ : ℝ) (hvar : ∀ i, variance (f i) μ = σ ^ 2) :
    variance (fun ω ↦ (∑ i, f i ω) / B) μ = σ ^ 2 / B := by
  simp_rw [div_eq_inv_mul, Finset.mul_sum]
  rw [Probability.variance_weighted_coordinate_sum (s := Finset.univ) (X := f) (P := μ)
    (fun _ ↦ (B : ℝ)⁻¹) (fun i _ ↦ hf i) (hind.set_pairwise _)]
  simp only [hvar, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_pow, ← div_eq_mul_inv, sq, div_self_mul_self']

/-- **Perfectly correlated ensemble (`ρ = 1`).** If all `B ≥ 1` predictions share variance `σ²`
and pairwise covariance `σ²`, averaging gives no variance reduction. -/
theorem variance_ensembleAverage_of_covariance_eq_variance (μ : Measure Ω)
    [IsFiniteMeasure μ] {B : ℕ}
    (hB : 0 < B) (f : Fin B → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) (σ : ℝ)
    (hvar : ∀ i, variance (f i) μ = σ ^ 2)
    (hcov : ∀ i j, i ≠ j → covariance (f i) (f j) μ = σ ^ 2) :
    variance (fun ω ↦ (∑ i, f i ω) / B) μ = σ ^ 2 := by
  rw [variance_ensembleAverage μ hB f hf σ 1 hvar (fun i j hij ↦ by rw [one_mul, hcov i j hij])]
  ring

/-- **Weak variance reduction.** Averaging `B` square-integrable predictions of variance at
most `σ²` yields variance at most `σ²`, regardless of correlations. -/
theorem variance_ensembleAverage_le_sq (μ : Measure Ω) [IsFiniteMeasure μ] {B : ℕ}
    (f : Fin B → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) (σ : ℝ)
    (hvar : ∀ i, variance (f i) μ ≤ σ ^ 2) :
    variance (fun ω ↦ (∑ i, f i ω) / B) μ ≤ σ ^ 2 := by
  rcases B.eq_zero_or_pos with rfl | hB
  · simp only [univ_eq_empty, sum_empty, CharP.cast_eq_zero, div_zero]
    exact (variance_zero μ).trans_le (sq_nonneg σ)
  have hcov : ∀ i j, i ≠ j → covariance (f i) (f j) μ ≤ 1 * σ ^ 2 := fun i j _ ↦ by
    linarith [(le_abs_self _).trans (abs_covariance_le_add_variance (hf i) (hf j)),
      hvar i, hvar j]
  simpa using variance_ensembleAverage_le μ hB f hf σ 1 hvar hcov

/-- **Strict variance reduction.** Averaging `B ≥ 2` predictions with variances at most `σ²`
(`σ ≠ 0`) and pairwise covariances at most `ρ σ²` (`ρ < 1`) strictly reduces variance below `σ²`. -/
theorem variance_ensembleAverage_lt_sq (μ : Measure Ω) [IsFiniteMeasure μ] {B : ℕ} (hB : 2 ≤ B)
    (f : Fin B → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) {σ ρ : ℝ} (hσ : σ ≠ 0) (hρ : ρ < 1)
    (hvar : ∀ i, variance (f i) μ ≤ σ ^ 2)
    (hcov : ∀ i j, i ≠ j → covariance (f i) (f j) μ ≤ ρ * σ ^ 2) :
    variance (fun ω ↦ (∑ i, f i ω) / B) μ < σ ^ 2 := by
  have hle := variance_ensembleAverage_le μ (by omega) f hf σ ρ hvar hcov
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hdiv : (1 - ρ) / B < 1 - ρ := (div_lt_iff₀ (by positivity)).2 (by nlinarith)
  exact hle.trans_lt (by nlinarith)

/-- If the variances are at least `σ²` and the pairwise covariances are at least
`ρ σ²` with `ρ ≤ 1`, the variance of a nonempty average is at least `ρ σ²`. -/
theorem mul_sq_le_variance_ensembleAverage (μ : Measure Ω) [IsFiniteMeasure μ] {B : ℕ}
    (hB : 0 < B) (f : Fin B → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) {σ ρ : ℝ} (hρ : ρ ≤ 1)
    (hvar : ∀ i, σ ^ 2 ≤ variance (f i) μ)
    (hcov : ∀ i j, i ≠ j → ρ * σ ^ 2 ≤ covariance (f i) (f j) μ) :
    ρ * σ ^ 2 ≤ variance (fun ω ↦ (∑ i, f i ω) / B) μ := by
  have : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  have h := le_variance_average (s := (univ : Finset (Fin B))) univ_nonempty f (fun i _ ↦ hf i)
    (fun i _ ↦ (mul_le_of_le_one_left (sq_nonneg σ) hρ).trans (hvar i))
    (fun i _ j _ hij ↦ hcov i j hij)
  simpa only [card_univ, Fintype.card_fin] using h

/-- With at least two predictions of variance `σ²`, the lower covariance bound `ρ σ²`
also bounds the variance of the average, without assuming `ρ ≤ 1`. -/
theorem mul_sq_le_variance_ensembleAverage_of_two_le (μ : Measure Ω) [IsFiniteMeasure μ] {B : ℕ}
    (hB : 2 ≤ B) (f : Fin B → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) (σ ρ : ℝ)
    (hvar : ∀ i, variance (f i) μ = σ ^ 2)
    (hcov : ∀ i j, i ≠ j → ρ * σ ^ 2 ≤ covariance (f i) (f j) μ) :
    ρ * σ ^ 2 ≤ variance (fun ω ↦ (∑ i, f i ω) / B) μ := by
  have : Nonempty (Fin B) := ⟨⟨0, by omega⟩⟩
  have hl : ρ * σ ^ 2 ≤ σ ^ 2 := by
    let i : Fin B := ⟨0, by omega⟩
    let j : Fin B := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j]
    have hh := (hcov i j hij).trans
      ((le_abs_self _).trans (abs_covariance_le_add_variance (hf i) (hf j)))
    linarith [hvar i, hvar j]
  have h := le_variance_average (s := (univ : Finset (Fin B))) univ_nonempty f (fun i _ ↦ hf i)
    (fun i _ ↦ hl.trans_eq (hvar i).symm) (fun i _ j _ hij ↦ hcov i j hij)
  simpa only [card_univ, Fintype.card_fin] using h

/-- If each variance is at least `σ² > 0` and each pairwise covariance is at least `ρ σ²`
for `ρ < 1`, a nonempty average has variance strictly above `ρ σ²`. -/
theorem mul_sq_lt_variance_ensembleAverage (μ : Measure Ω) [IsFiniteMeasure μ] {B : ℕ}
    (hB : 0 < B) (f : Fin B → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) {σ ρ : ℝ} (hσ : σ ≠ 0)
    (hρ : ρ < 1) (hvar : ∀ i, σ ^ 2 ≤ variance (f i) μ)
    (hcov : ∀ i j, i ≠ j → ρ * σ ^ 2 ≤ covariance (f i) (f j) μ) :
    ρ * σ ^ 2 < variance (fun ω ↦ (∑ i, f i ω) / B) μ := by
  have : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  have h := lt_variance_average (s := (univ : Finset (Fin B))) univ_nonempty f (fun i _ ↦ hf i)
    (fun i _ ↦ (mul_lt_of_lt_one_left (sq_pos_of_ne_zero hσ) hρ).trans_le (hvar i))
    (fun i _ j _ hij ↦ hcov i j hij)
  simpa only [card_univ, Fintype.card_fin] using h

/-- **Monotonicity in ensemble size.** Adding members to an equicorrelated sequence never
increases the ensemble average variance. -/
theorem variance_ensembleAverage_anti (μ : Measure Ω) [IsFiniteMeasure μ] (f : ℕ → Ω → ℝ)
    (hf : ∀ i, MemLp (f i) 2 μ) (σ ρ : ℝ) (hvar : ∀ i, variance (f i) μ = σ ^ 2)
    (hcov : ∀ i j, i ≠ j → covariance (f i) (f j) μ = ρ * σ ^ 2) {B₁ B₂ : ℕ}
    (hB₁ : 0 < B₁) (hle : B₁ ≤ B₂) :
    variance (fun ω ↦ (∑ i : Fin B₂, f i ω) / B₂) μ ≤
      variance (fun ω ↦ (∑ i : Fin B₁, f i ω) / B₁) μ := by
  have hval : ∀ n, 0 < n → variance (fun ω ↦ (∑ i : Fin n, f i ω) / n) μ =
      ρ * σ ^ 2 + (σ ^ 2 - ρ * σ ^ 2) * (n : ℝ)⁻¹ := fun n hn ↦ by
    rw [variance_ensembleAverage μ hn (fun i : Fin n ↦ f i) (fun i ↦ hf i) σ ρ
      (fun i ↦ hvar i) (fun i j hij ↦ hcov i j (Fin.val_ne_of_ne hij))]; ring
  have hcv : ρ * σ ^ 2 ≤ σ ^ 2 := by
    rw [← hcov 0 1 zero_ne_one]
    linarith [(le_abs_self _).trans (abs_covariance_le_add_variance (hf 0) (hf 1)),
      hvar 0, hvar 1]
  have hinv : (B₂ : ℝ)⁻¹ ≤ (B₁ : ℝ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.2 hB₁) (by exact_mod_cast hle)
  rw [hval B₂ (lt_of_lt_of_le hB₁ hle), hval B₁ hB₁]
  linarith [mul_le_mul_of_nonneg_left hinv (sub_nonneg.2 hcv)]

/-- **Asymptotic variance floor as `B → ∞`.** For a sequence of equicorrelated predictions with
common variance `σ²` and pairwise covariance `ρ σ²`, the `B`-term average variance converges to
`ρ σ²`. -/
theorem tendsto_variance_ensembleAverage (μ : Measure Ω) [IsFiniteMeasure μ] (f : ℕ → Ω → ℝ)
    (hf : ∀ i, MemLp (f i) 2 μ) (σ ρ : ℝ) (hvar : ∀ i, variance (f i) μ = σ ^ 2)
    (hcov : ∀ i j, i ≠ j → covariance (f i) (f j) μ = ρ * σ ^ 2) :
    Tendsto (fun B : ℕ ↦ variance (fun ω ↦ (∑ i : Fin B, f i ω) / B) μ)
      atTop (𝓝 (ρ * σ ^ 2)) := by
  have hsum : Tendsto (fun B : ℕ ↦ σ ^ 2 * (ρ + (1 - ρ) / (B : ℝ))) atTop
      (𝓝 (σ ^ 2 * (ρ + 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
  refine (show Tendsto _ atTop (𝓝 (ρ * σ ^ 2)) by simpa [add_zero, mul_comm] using hsum).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with B hB
  exact (variance_ensembleAverage μ hB (fun i : Fin B ↦ f i) (fun i ↦ hf i) σ ρ
    (fun i ↦ hvar i) (fun i j hij ↦ hcov i j (Fin.val_ne_of_ne hij))).symm

/-- **Nonnegativity of infinite equicorrelation.** An infinite sequence of equicorrelated
predictions on a finite measure space necessarily has `0 ≤ ρ σ²`. -/
theorem mul_sq_nonneg_of_equicorrelated (μ : Measure Ω) [IsFiniteMeasure μ] (f : ℕ → Ω → ℝ)
    (hf : ∀ i, MemLp (f i) 2 μ) (σ ρ : ℝ) (hvar : ∀ i, variance (f i) μ = σ ^ 2)
    (hcov : ∀ i j, i ≠ j → covariance (f i) (f j) μ = ρ * σ ^ 2) : 0 ≤ ρ * σ ^ 2 :=
  ge_of_tendsto (tendsto_variance_ensembleAverage μ f hf σ ρ hvar hcov)
    (Eventually.of_forall fun _ ↦ variance_nonneg _ _)

end EnsembleAverage

/-! ### Mean preservation and bagging bias–variance decomposition -/

section BiasVariance

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Mean preservation under ensemble averaging.** Averaging `B ≥ 1` integrable predictions with
common expectation `m` preserves `m`. -/
theorem integral_ensembleAverage (μ : Measure Ω) {B : ℕ} (hB : 0 < B) (f : Fin B → Ω → ℝ)
    (hf : ∀ i, Integrable (f i) μ) {m : ℝ} (hmean : ∀ i, ∫ ω, f i ω ∂μ = m) :
    ∫ ω, (∑ i, f i ω) / B ∂μ = m := by
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
  rw [integral_div, integral_finsetSum Finset.univ fun i _ ↦ hf i]
  simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- **Bias–variance MSE decomposition of an ensemble average.** On a probability space, `B ≥ 1`
predictions with mean `m`, variance `σ²`, and pairwise covariance `ρ σ²` have average MSE
`σ² (ρ + (1 - ρ) / B) + (m - c)²` against a target `c`. -/
theorem integral_ensembleAverage_sub_sq (μ : Measure Ω) [IsProbabilityMeasure μ] {B : ℕ}
    (hB : 0 < B) (f : Fin B → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) (m σ ρ c : ℝ)
    (hmean : ∀ i, ∫ ω, f i ω ∂μ = m) (hvar : ∀ i, variance (f i) μ = σ ^ 2)
    (hcov : ∀ i j, i ≠ j → covariance (f i) (f j) μ = ρ * σ ^ 2) :
    ∫ ω, ((∑ i, f i ω) / B - c) ^ 2 ∂μ = σ ^ 2 * (ρ + (1 - ρ) / B) + (m - c) ^ 2 := by
  have hfbar : MemLp (fun ω ↦ (∑ i, f i ω) / B) 2 μ := by
    simpa only [div_eq_inv_mul] using
      (memLp_finsetSum Finset.univ fun i _ ↦ hf i).const_mul (B : ℝ)⁻¹
  rw [integral_sub_sq_eq_variance_add hfbar c, variance_ensembleAverage μ hB f hf σ ρ hvar hcov,
    integral_ensembleAverage μ hB f (fun i ↦ (hf i).integrable one_le_two) hmean]

end BiasVariance

/-! ### Concrete checks and sharpness counterexamples -/

section Checks

private noncomputable def factorBasis (B : ℕ) (k : Fin (B + 1)) : Bool × Fin (B + 1) → ℝ :=
  fun p ↦ if p.snd = k then (if p.fst then Real.sqrt (B + 1 : ℝ) else -Real.sqrt (B + 1 : ℝ))
    else 0

private lemma cov_factorBasis (B : ℕ) (k l : Fin (B + 1)) :
    cov[factorBasis B k, factorBasis B l; uniformOn Set.univ] = if k = l then 1 else 0 := by
  have hint : ∀ m, ∫ p, factorBasis B m p ∂uniformOn Set.univ = 0 := fun m ↦ by
    rw [Probability.integral_uniformOn_univ]
    simp [factorBasis, Fintype.sum_prod_type]
  rw [covariance, hint k, hint l]
  simp only [sub_zero, Probability.integral_uniformOn_univ, smul_eq_mul,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  by_cases hkl : k = l
  · subst hkl
    have hsum : ∑ p : Bool × Fin (B + 1), factorBasis B k p * factorBasis B k p =
        2 * ((B : ℝ) + 1) := by
      rw [Fintype.sum_prod_type]
      simp [factorBasis, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (B : ℝ) + 1)]; ring
    rw [hsum]; simp only [ite_true]; push_cast; field_simp
  · have hzero : ∀ p : Bool × Fin (B + 1), factorBasis B k p * factorBasis B l p = 0 := fun p ↦ by
      simp only [factorBasis]; split_ifs with h1 h2 <;> simp_all
    simp [hzero, hkl]

private noncomputable def commonFactor (B : ℕ) (v ρ : ℝ) (i : Fin B) :
    Bool × Fin (B + 1) → ℝ :=
  (fun p ↦ Real.sqrt (ρ * v) * factorBasis B (Fin.last B) p) +
    (fun p ↦ Real.sqrt ((1 - ρ) * v) * factorBasis B i.castSucc p)

private lemma commonFactor_var_cov {B : ℕ} {v ρ : ℝ} (hv : 0 ≤ v) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (∀ i, MemLp (commonFactor B v ρ i) 2 (uniformOn Set.univ)) ∧
      (∀ i, Var[commonFactor B v ρ i; uniformOn Set.univ] = v) ∧
      (∀ i j, i ≠ j → cov[commonFactor B v ρ i, commonFactor B v ρ j; uniformOn Set.univ] =
        ρ * v) := by
  have hlp : ∀ k, MemLp (factorBasis B k) 2 (uniformOn Set.univ) := fun _ ↦ .of_discrete
  have hmem : ∀ i, MemLp (commonFactor B v ρ i) 2 (uniformOn Set.univ) := fun i ↦
    ((hlp (Fin.last B)).const_mul _).add ((hlp i.castSucc).const_mul _)
  have hcov_all : ∀ i j : Fin B,
      cov[commonFactor B v ρ i, commonFactor B v ρ j; uniformOn Set.univ] =
        ρ * v + (if i = j then (1 - ρ) * v else 0) := fun i j ↦ by
    have h0 := (hlp (Fin.last B)).const_mul (Real.sqrt (ρ * v))
    have hi := (hlp i.castSucc).const_mul (Real.sqrt ((1 - ρ) * v))
    have hj := (hlp j.castSucc).const_mul (Real.sqrt ((1 - ρ) * v))
    rw [commonFactor, commonFactor, covariance_add_left h0 hi (h0.add hj),
      covariance_add_right h0 h0 hj, covariance_add_right hi h0 hj]
    simp only [covariance_const_mul_left, covariance_const_mul_right, cov_factorBasis,
      Fin.castSucc_ne_last, Ne.symm (Fin.castSucc_ne_last _), Fin.castSucc_inj, ite_true, ite_false,
      mul_zero, zero_add, add_zero, mul_one, Real.mul_self_sqrt (mul_nonneg hρ0 hv)]
    split_ifs with hij <;> simp [Real.mul_self_sqrt (mul_nonneg (sub_nonneg.2 hρ1) hv)]
  refine ⟨hmem, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [← covariance_self (hmem i).aemeasurable, hcov_all i i]; simp only [ite_true]; ring
  · rw [hcov_all i j, ite_eq_right_iff.2 (fun h ↦ (hij h).elim), add_zero]

/-- Concrete check: `B = 2`, `σ² = 2`, `ρ = 0.3` gives `1.3 = 13 / 10`, and `B = 5`, `σ² = 2`,
`ρ = 0.3` gives `0.88 = 22 / 25`. -/
example :
    Var[fun p ↦ (∑ i : Fin 2, commonFactor 2 2 (3 / 10) i p) / (2 : ℕ); uniformOn Set.univ] =
        13 / 10 ∧
      Var[fun p ↦ (∑ i : Fin 5, commonFactor 5 2 (3 / 10) i p) / (5 : ℕ); uniformOn Set.univ] =
        22 / 25 := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcalc : ∀ B, 0 < B →
      Var[fun p ↦ (∑ i : Fin B, commonFactor B 2 (3 / 10) i p) / B; uniformOn Set.univ] =
        2 * (3 / 10 + (1 - 3 / 10) / B) := fun B hB ↦ by
    obtain ⟨hmem, hvar, hcov⟩ := commonFactor_var_cov (B := B) (v := 2) (ρ := 3 / 10)
      (by norm_num) (by norm_num) (by norm_num)
    rw [variance_ensembleAverage (uniformOn Set.univ) hB _ hmem (Real.sqrt 2) (3 / 10)
      (fun i ↦ by rw [hvar i, hsq]) (fun i j hij ↦ by rw [hcov i j hij, hsq]), hsq]
  rw [hcalc 2 (by decide), hcalc 5 (by decide)]; norm_num

/-- Concrete check (`ρ = 1`): identically correlated predictors with `v = σ²` and `ρ = 1` have
common variance `σ²` and pairwise covariance `σ²`, giving no variance reduction (sharpness of
`ρ < 1` in `TauCeti.variance_ensembleAverage_lt_sq`). -/
example (B : ℕ) (hB : 0 < B) (σ : ℝ) :
    let μ := uniformOn (Set.univ : Set (Bool × Fin (B + 1)))
    let f := commonFactor B (σ ^ 2) 1
    IsProbabilityMeasure μ ∧ (∀ i, Var[f i; μ] = σ ^ 2) ∧
      (∀ i j, i ≠ j → cov[f i, f j; μ] = 1 * σ ^ 2) ∧
      Var[fun p ↦ (∑ i, f i p) / B; μ] = σ ^ 2 := by
  intro μ f
  have hprob : IsProbabilityMeasure μ := by unfold μ; infer_instance
  obtain ⟨hmem, hvar, hcov⟩ := commonFactor_var_cov (B := B) (sq_nonneg σ) zero_le_one le_rfl
  refine ⟨hprob, hvar, hcov,
    variance_ensembleAverage_of_covariance_eq_variance μ hB f hmem σ hvar
      fun i j hij ↦ by rw [hcov i j hij, one_mul]⟩

/-- Concrete check (`ρ = -1 / (B - 1)`): indicators `f i ω = 1{ω = i}` under the uniform law on
`Fin B` (`B ≥ 2`) attain `ρ = -1 / (B - 1)` with positive variance and zero ensemble variance. -/
example (B : ℕ) (hB : 2 ≤ B) :
    let μ := uniformOn (Set.univ : Set (Fin B))
    let f : Fin B → Fin B → ℝ := fun i ↦ ({i} : Set (Fin B)).indicator 1
    let v : ℝ := ((B : ℝ) - 1) / (B : ℝ) ^ 2
    IsProbabilityMeasure μ ∧ 0 < v ∧ (∀ i, Var[f i; μ] = v) ∧
      (∀ i j, i ≠ j → cov[f i, f j; μ] = (-(1 : ℝ) / ((B : ℝ) - 1)) * v) ∧
      Var[fun ω ↦ (∑ i, f i ω) / B; μ] = 0 := by
  intro μ f v
  have : NeZero B := ⟨by omega⟩
  have hprob : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hBpos : 0 < B := by omega
  have hd : 0 < (B : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < B))
  have hvar : ∀ i, Var[f i; μ] = v := fun i ↦ by
    rw [variance_indicator_one (measurableSet_singleton i)]
    simp only [μ, Probability.uniformOn_univ_real_singleton, Fintype.card_fin, v]
    field_simp
  have hcov_ne : ∀ i j, i ≠ j → cov[f i, f j; μ] = (-(1 : ℝ) / ((B : ℝ) - 1)) * v := by
    intro i j hij
    have he : ({i} : Set (Fin B)) ∩ {j} = ∅ := Set.disjoint_singleton.mpr hij |>.inter_eq
    rw [covariance_indicator_one (measurableSet_singleton i).nullMeasurableSet
      (measurableSet_singleton j).nullMeasurableSet, he]
    simp only [μ, Probability.uniformOn_univ_real_singleton, Fintype.card_fin, measureReal_empty, v]
    field_simp
    simp
  refine ⟨hprob, by positivity, hvar, hcov_ne, ?_⟩
  rw [variance_ensembleAverage μ hBpos f (fun _ ↦ .of_discrete) (Real.sqrt v)
    (-(1 : ℝ) / ((B : ℝ) - 1)) (fun i ↦ by rw [hvar i, Real.sq_sqrt (by positivity)])
    (fun i j hij ↦ by rw [hcov_ne i j hij, Real.sq_sqrt (by positivity)])]; field_simp; ring

/-- Sharpness of `hB : 0 < B` in `TauCeti.variance_ensembleAverage`: at `B = 0` on `dirac ()`,
all other hypotheses hold vacuously for `σ = 1, ρ = 1`, yet `Var = 0 ≠ 1`. -/
example :
    let μ : Measure Unit := Measure.dirac ()
    let f : Fin 0 → Unit → ℝ := Fin.elim0
    IsProbabilityMeasure μ ∧ (∀ i, MemLp (f i) 2 μ) ∧ (∀ i, Var[f i; μ] = (1 : ℝ) ^ 2) ∧
      (∀ i j, i ≠ j → cov[f i, f j; μ] = 1 * (1 : ℝ) ^ 2) ∧
      Var[fun ω ↦ (∑ i, f i ω) / (0 : ℕ); μ] ≠ (1 : ℝ) ^ 2 * (1 + (1 - 1) / (0 : ℕ)) :=
  ⟨inferInstance, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩

private lemma indicator_singleton_count_spec (k : ℕ) (c : ℝ) :
    let g : ℕ → ℝ := Set.indicator {k} fun _ ↦ c
    Integrable g Measure.count ∧ MemLp g 2 Measure.count ∧ ∫ n, g n ∂Measure.count = c := by
  intro g
  refine ⟨(integrable_indicator_iff (measurableSet_singleton k)).2 (integrableOn_const (by simp)),
    memLp_indicator_const 2 (measurableSet_singleton k).nullMeasurableSet c (.inr (by simp)), ?_⟩
  rw [integral_indicator_const c (measurableSet_singleton k)]; simp [Measure.real]

private lemma count_counterexample_var_cov :
    let f0 : ℕ → ℝ := Set.indicator {0} fun _ ↦ 1
    let f1 : ℕ → ℝ := Set.indicator {1} fun _ ↦ -1
    Var[f0; Measure.count] = 0 ∧ Var[f1; Measure.count] = 0 ∧ cov[f0, f1; Measure.count] = 0 := by
  intro f0 f1
  obtain ⟨_, _, hint0⟩ := indicator_singleton_count_spec 0 1
  obtain ⟨_, _, hint1⟩ := indicator_singleton_count_spec 1 (-1)
  have hinf : ¬IsFiniteMeasure (Measure.count : Measure ℕ) :=
    not_isFiniteMeasure_iff.mpr (Measure.count_apply_infinite Set.infinite_univ)
  have h0 : ∫ n, f0 n ∂Measure.count ≠ 0 := hint0.trans_ne one_ne_zero
  have h1 : ∫ n, f1 n ∂Measure.count ≠ 0 := hint1.trans_ne (by norm_num)
  rw [← covariance_self (by fun_prop), ← covariance_self (by fun_prop)]
  exact ⟨covariance_eq_zero_of_not_isFiniteMeasure hinf h0 h0,
    covariance_eq_zero_of_not_isFiniteMeasure hinf h1 h1,
    covariance_eq_zero_of_not_isFiniteMeasure hinf h0 h1⟩

private lemma cov_fin_two_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f0 f1 : Ω → ℝ} (h : cov[f0, f1; μ] = 0) :
    ∀ i j : Fin 2, i ≠ j → cov[![f0, f1] i, ![f0, f1] j; μ] = 0 * (0 : ℝ) ^ 2 :=
  Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h ↦ (h rfl).elim, fun _ ↦ by simpa using h⟩,
    Fin.forall_fin_two.2 ⟨fun _ ↦ by simpa [covariance_comm] using h, fun h ↦ (h rfl).elim⟩⟩

/-- Sharpness of `[IsFiniteMeasure μ]` in `TauCeti.variance_ensembleAverage`: on `(ℕ, count)`,
`f 0 = 1_{0}` and `f 1 = -1_{1}` are square-integrable with `Var[f i] = 0` and
`cov[f 0, f 1] = 0`, yet `(f 0 + f 1) / 2` has mean `0` and variance `1 / 2 ≠ 0`. -/
example :
    let f0 : ℕ → ℝ := Set.indicator {0} fun _ ↦ 1
    let f1 : ℕ → ℝ := Set.indicator {1} fun _ ↦ -1
    let f : Fin 2 → ℕ → ℝ := ![f0, f1]
    (∀ i, MemLp (f i) 2 Measure.count) ∧ (∀ i, Var[f i; Measure.count] = (0 : ℝ) ^ 2) ∧
      (∀ i j, i ≠ j → cov[f i, f j; Measure.count] = 0 * (0 : ℝ) ^ 2) ∧
      Var[fun n ↦ (∑ i, f i n) / (2 : ℕ); Measure.count] ≠
        (0 : ℝ) ^ 2 * (0 + (1 - 0) / (2 : ℕ)) := by
  intro f0 f1 f
  obtain ⟨hi0, hm0, hint0⟩ := indicator_singleton_count_spec 0 1
  obtain ⟨hi1, hm1, hint1⟩ := indicator_singleton_count_spec 1 (-1)
  obtain ⟨hvar0, hvar1, hcov01⟩ := count_counterexample_var_cov
  refine ⟨Fin.forall_fin_two.2 ⟨hm0, hm1⟩,
    Fin.forall_fin_two.2 ⟨by simpa [f, f0] using hvar0, by simpa [f, f1] using hvar1⟩,
    cov_fin_two_zero hcov01, ?_⟩
  have hmean_avg : ∫ n, (∑ i, f i n) / (2 : ℕ) ∂Measure.count = 0 := by
    rw [integral_div,
      integral_finsetSum Finset.univ (Fin.forall_fin_two.2 ⟨fun _ ↦ hi0, fun _ ↦ hi1⟩),
      Fin.sum_univ_two]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hint0, hint1]; norm_num
  have havg_sq : (fun n ↦ ((∑ i, f i n) / (2 : ℕ)) ^ 2) =
      Set.indicator ({0, 1} : Set ℕ) fun _ ↦ (1 / 4 : ℝ) := by
    ext n; rw [Fin.sum_univ_two]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, f0, f1, Set.indicator_apply,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases n with _ | _ | n <;> norm_num
  rw [variance_of_integral_eq_zero (by fun_prop) hmean_avg, havg_sq,
    integral_indicator_const _ (MeasurableSet.insert (measurableSet_singleton 1) 0)]
  simp [Measure.real, Measure.count_apply, Set.encard_pair (by decide : (0 : ℕ) ≠ 1)]

private lemma geometric_counterexample_var_cov :
    let μ := geometricMeasure unitInterval.half
    let f0 : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
    let f1 : ℕ → ℝ := fun n ↦ (if n = 0 then 1 else 0) - (2 : ℝ) ^ n
    Var[f0; μ] = 0 ∧ Var[f1; μ] = 0 ∧ cov[f0, f1; μ] = 0 := by
  intro μ f0 f1
  have hnot0 : ¬ Integrable f0 μ := by
    unfold μ f0
    rw [Probability.integrable_pow_geometricMeasure_iff unitInterval.half_ne_zero]
    norm_num [unitInterval.coe_half]
  have hh : Integrable (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) μ :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun n ↦ by split_ifs <;> norm_num)
  have hnot1 : ¬ Integrable f1 μ := fun h1 ↦ hnot0 <| (hh.sub h1).congr <|
    ae_of_all _ fun n ↦ by simp only [Pi.sub_apply, f1, f0]; ring
  have hn0 : ¬ MemLp f0 2 μ := fun h ↦ hnot0 (h.integrable one_le_two)
  refine ⟨variance_of_not_memLp (by fun_prop) hn0,
    variance_of_not_memLp (by fun_prop) fun h ↦ hnot1 (h.integrable one_le_two), ?_⟩
  rw [covariance, integral_undef hnot0, integral_undef hnot1]
  simp only [sub_zero]
  apply integral_undef
  intro hint
  apply hn0
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ((hh.sub hint).congr (ae_of_all _ ?_))
  intro n
  by_cases hn : n = 0 <;> simp [f0, f1, hn, sq]

/-- Sharpness of `hf : ∀ i, MemLp (f i) 2 μ` in `TauCeti.variance_ensembleAverage`: under
the geometric law of parameter `1/2`, `f 0 n = 2 ^ n` and `f 1 n = 1{n = 0} - 2 ^ n` fail
square-integrability, have
`Var[f i] = 0` and `cov[f 0, f 1] = 0`, yet `(f 0 + f 1) / 2` has variance `1 / 16 ≠ 0`. -/
example :
    let μ := geometricMeasure unitInterval.half
    let f0 : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
    let f1 : ℕ → ℝ := fun n ↦ (if n = 0 then 1 else 0) - (2 : ℝ) ^ n
    let f : Fin 2 → ℕ → ℝ := ![f0, f1]
    IsProbabilityMeasure μ ∧ (∀ i, Var[f i; μ] = (0 : ℝ) ^ 2) ∧
      (∀ i j, i ≠ j → cov[f i, f j; μ] = 0 * (0 : ℝ) ^ 2) ∧
      Var[fun n ↦ (∑ i, f i n) / (2 : ℕ); μ] ≠
        (0 : ℝ) ^ 2 * (0 + (1 - 0) / (2 : ℕ)) := by
  intro μ f0 f1 f
  obtain ⟨hvar0, hvar1, hcov01⟩ := geometric_counterexample_var_cov
  refine ⟨by unfold μ; infer_instance,
    Fin.forall_fin_two.2 ⟨by simpa [f, f0] using hvar0, by simpa [f, f1] using hvar1⟩,
    cov_fin_two_zero hcov01, ?_⟩
  have havg : (fun n ↦ (∑ i, f i n) / (2 : ℕ)) =
      fun n ↦ (1 / 2 : ℝ) * ({0} : Set ℕ).indicator 1 n := by
    ext n
    simp only [Fin.sum_univ_two, f, Matrix.cons_val_zero, Matrix.cons_val_one, f0, f1,
      Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
    split_ifs <;> push_cast <;> ring
  rw [havg, variance_const_mul, variance_indicator_one (measurableSet_singleton 0)]
  unfold μ
  rw [geometricMeasure_real_singleton unitInterval.half_ne_zero]
  norm_num [unitInterval.coe_half]

/-- Sharpness of `[IsProbabilityMeasure μ]` in `TauCeti.integral_ensembleAverage_sub_sq`: for
`μ = 2 • dirac ()`, `B = 1`, `f 0 _ = 0`, `m = σ = ρ = 0`, `c = 1`, the MSE is `2 ≠ 1`. -/
example :
    let μ : Measure Unit := (2 : ℝ≥0∞) • Measure.dirac ()
    let f : Fin 1 → Unit → ℝ := fun _ _ ↦ 0
    IsFiniteMeasure μ ∧ (∀ i, MemLp (f i) 2 μ) ∧ (∀ i, ∫ ω, f i ω ∂μ = 0) ∧
      (∀ i, Var[f i; μ] = (0 : ℝ) ^ 2) ∧
      (∀ i j, i ≠ j → cov[f i, f j; μ] = 0 * (0 : ℝ) ^ 2) ∧
      ∫ ω, ((∑ i, f i ω) / (1 : ℕ) - 1) ^ 2 ∂μ ≠
        (0 : ℝ) ^ 2 * (0 + (1 - 0) / (1 : ℕ)) + (0 - 1) ^ 2 := by
  intro μ f
  refine ⟨⟨by simp [μ]⟩, fun _ ↦ MemLp.zero, fun _ ↦ by simp [f],
    fun _ ↦ by simp only [f, zero_pow two_ne_zero]; exact variance_zero μ,
    fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, by simp [μ, f]⟩

end Checks

end TauCeti
