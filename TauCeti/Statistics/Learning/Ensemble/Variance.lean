/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Variance of an ensemble average

Averaging `B ≥ 1` square-integrable real predictions `f₀, …, f_{B-1}` with common variance `σ²`
and common pairwise covariance `ρ σ²` yields an ensemble predictor with variance

`Var[(∑ i, f i) / B] = σ² (ρ + (1 - ρ) / B) = ρ σ² + (1 - ρ) σ² / B`.

Expanding a weighted ensemble `∑ i ∈ s, w i * f i` into diagonal variances and off-diagonal
pairwise covariances yields `c (∑ w i)² + (v - c) ∑ w i²`, its upper bound for nonnegative weights,
the Krogh–Vedelsby ambiguity decomposition for affine weights, optimality of uniform averaging, and
the uniform ensemble variance identity `σ² (ρ + (1 - ρ) / B)`. Corollaries include the correlation
bounds `-1 / (B - 1) ≤ ρ ≤ 1`, zero-variance characterization, uncorrelated (`σ² / B`), pairwise
independent, and perfectly correlated (`σ²`) regimes, weak and strict variance reduction, monotone
decrease in `B`, convergence to the correlation floor `ρ σ²` as `B → ∞` (forcing `0 ≤ ρ σ²`), and
the bagging bias–variance MSE decomposition.

The variance identities need only `IsFiniteMeasure μ`, the pairwise independent identity needs no
finiteness assumption on `μ`, and the bias–variance MSE identity needs `IsProbabilityMeasure μ`.

## Main results

* `TauCeti.variance_weightedEnsemble`, `TauCeti.variance_weightedEnsemble_of_eq`,
  `TauCeti.variance_weightedEnsemble_le`, `TauCeti.variance_weightedEnsemble_add_ambiguity`,
  `TauCeti.variance_weightedEnsemble_le_sum_variance`: weighted covariance expansion, equicorrelated
  identity and upper bound, ambiguity decomposition, and convexity of variance under averaging.
* `TauCeti.variance_average_eq`, `TauCeti.variance_average_of_eq`, `TauCeti.variance_average_le`,
  `TauCeti.variance_weightedEnsemble_sub_average`,
  `TauCeti.variance_average_le_variance_weightedEnsemble`: uniform `Finset` averages and optimality.
* `TauCeti.variance_ensembleAverage`, `TauCeti.variance_ensembleAverage_le`,
  `TauCeti.rho_mem_Icc_of_equicorrelated`, `TauCeti.variance_ensembleAverage_eq_zero_iff`:
  headline identity `σ² (ρ + (1 - ρ) / B)`, upper bound, correlation interval, and zero variance.
* `TauCeti.variance_ensembleAverage_of_covariance_eq_zero`,
  `TauCeti.variance_ensembleAverage_of_pairwise_indepFun`,
  `TauCeti.variance_ensembleAverage_of_cov_eq_var`: uncorrelated, independent, and `ρ = 1` regimes.
* `TauCeti.variance_ensembleAverage_le_sq`, `TauCeti.variance_ensembleAverage_lt_sq`,
  `TauCeti.mul_sq_le_variance_ensembleAverage`, `TauCeti.mul_sq_lt_variance_ensembleAverage`,
  `TauCeti.variance_ensembleAverage_antitone`, `TauCeti.tendsto_variance_ensembleAverage`,
  `TauCeti.nonneg_mul_sq_of_nat_equicorrelated`: reduction, correlation floor, and `B → ∞` limit.
* `TauCeti.integral_ensembleAverage`, `TauCeti.integral_ensembleAverage_sub_sq`: mean preservation
  and bias–variance MSE decomposition for bagging.

## References

* L. Breiman, *Bagging predictors*, Machine Learning 24 (1996), 123–140.
* L. Breiman, *Random forests*, Machine Learning 45 (2001), 5–32.
* T. Hastie, R. Tibshirani and J. Friedman, *The Elements of Statistical Learning*, 2nd ed.,
  Springer, 2009, Section 15.2, equation (15.1), p. 588.
* A. Krogh and J. Vedelsby, *Neural network ensembles, cross validation, and active learning*,
  Advances in Neural Information Processing Systems 7 (1994), 231–238.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

namespace TauCeti

/-! ### Private algebraic helpers -/

private lemma sum_eq_diag_add_offDiag {ι : Type*} (s : Finset ι) (g : ι → ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, g i j = (∑ i ∈ s, g i i) + ∑ p ∈ s.offDiag, g p.fst p.snd := by
  classical
  rw [← Finset.sum_product', ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag s)]
  simp [Finset.diag]

private lemma sum_offDiag_mul {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    ∑ p ∈ s.offDiag, w p.fst * w p.snd = (∑ i ∈ s, w i) ^ 2 - ∑ i ∈ s, w i ^ 2 := by
  have hsq : (∑ i ∈ s, w i) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, w i * w j := by rw [sq, Finset.sum_mul_sum]
  have hsplit := sum_eq_diag_add_offDiag s (fun i j ↦ w i * w j)
  have hdiag : ∑ i ∈ s, w i * w i = ∑ i ∈ s, w i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq (w i)).symm
  linarith

private lemma sum_sub_inv_card_sq {ι : Type*} {s : Finset ι} {w : ι → ℝ} (hs : s.Nonempty)
    (hw1 : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, (w i - (s.card : ℝ)⁻¹) ^ 2 = (∑ i ∈ s, w i ^ 2) - (s.card : ℝ)⁻¹ := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.card_ne_zero
  rw [Finset.sum_congr rfl fun i _ ↦ show (w i - (s.card : ℝ)⁻¹) ^ 2 =
      w i ^ 2 - 2 * (s.card : ℝ)⁻¹ * w i + ((s.card : ℝ)⁻¹) ^ 2 by ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, hw1]
  field_simp; ring

private lemma weighted_sq_add_sub_sq {ι : Type*} {s : Finset ι} {w x : ι → ℝ}
    (hw1 : ∑ i ∈ s, w i = 1) :
    (∑ j ∈ s, w j * x j) ^ 2 + ∑ i ∈ s, w i * (x i - ∑ j ∈ s, w j * x j) ^ 2 =
      ∑ i ∈ s, w i * x i ^ 2 := by
  set xbar := ∑ j ∈ s, w j * x j
  rw [Finset.sum_congr rfl fun i _ ↦ show w i * (x i - xbar) ^ 2 =
      w i * x i ^ 2 - 2 * xbar * (w i * x i) + w i * xbar ^ 2 by ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw1]
  ring

private lemma average_eq_weightedSum {Ω ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    (fun ω ↦ (∑ i ∈ s, f i ω) / (s.card : ℝ)) = fun ω ↦ ∑ i ∈ s, (s.card : ℝ)⁻¹ * f i ω := by
  ext ω; rw [div_eq_inv_mul, Finset.mul_sum]

private lemma nonempty_of_sum_eq_one {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw1 : ∑ i ∈ s, w i = 1) : s.Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hw1

private lemma cov_le_var_of_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) {v : ℝ}
    (hXv : Var[X; μ] = v) (hYv : Var[Y; μ] = v) : cov[X, Y; μ] ≤ v := by
  linarith [variance_sub hX hY, variance_nonneg (X - Y) μ]

/-! ### Weighted ensemble variance decompositions -/

section Weighted

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Covariance expansion of a weighted ensemble.** The variance of `∑ i ∈ s, w i * f i` splits
into the weighted sum of member variances and the sum of weighted off-diagonal covariances. -/
theorem variance_weightedEnsemble [IsFiniteMeasure μ] {s : Finset ι} (w : ι → ℝ)
    (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    Var[fun ω ↦ ∑ i ∈ s, w i * f i ω; μ] =
      ∑ i ∈ s, w i ^ 2 * Var[f i; μ] +
        ∑ p ∈ s.offDiag, w p.fst * w p.snd * cov[f p.fst, f p.snd; μ] := by
  rw [variance_fun_sum' fun i hi ↦ (hf i hi).const_mul (w i),
    sum_eq_diag_add_offDiag s fun i j ↦ cov[fun ω ↦ w i * f i ω, fun ω ↦ w j * f j ω; μ]]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ ?_) (Finset.sum_congr rfl fun p _ ↦ ?_)
  · rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_self (hf i hi).aemeasurable]; ring
  · rw [covariance_const_mul_left, covariance_const_mul_right]; ring

/-- **Variance of a weighted equicorrelated ensemble.** Predictors with common variance `v` and
common pairwise covariance `c` satisfy
`Var[∑ i ∈ s, w i * f i] = c * (∑ i ∈ s, w i) ^ 2 + (v - c) * ∑ i ∈ s, w i ^ 2`. -/
theorem variance_weightedEnsemble_of_eq [IsFiniteMeasure μ] {s : Finset ι} (w : ι → ℝ)
    (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) {v c : ℝ}
    (hvar : ∀ i ∈ s, Var[f i; μ] = v)
    (hcov : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov[f i, f j; μ] = c) :
    Var[fun ω ↦ ∑ i ∈ s, w i * f i ω; μ] =
      c * (∑ i ∈ s, w i) ^ 2 + (v - c) * ∑ i ∈ s, w i ^ 2 := by
  rw [variance_weightedEnsemble w f hf]
  have h1 : ∑ i ∈ s, w i ^ 2 * Var[f i; μ] = (∑ i ∈ s, w i ^ 2) * v := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi ↦ by rw [hvar i hi]
  have h2 : ∑ p ∈ s.offDiag, w p.fst * w p.snd * cov[f p.fst, f p.snd; μ] =
      (∑ p ∈ s.offDiag, w p.fst * w p.snd) * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp ↦ by
      obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.1 hp; rw [hcov p.fst h1 p.snd h2 hne]
  rw [h1, h2, sum_offDiag_mul]; ring

/-- **Variance upper bound for a weighted ensemble.** For nonnegative weights `w` and predictors
with variances at most `v` and pairwise covariances at most `c`,
`Var[∑ i ∈ s, w i * f i] ≤ c * (∑ i ∈ s, w i) ^ 2 + (v - c) * ∑ i ∈ s, w i ^ 2`. -/
theorem variance_weightedEnsemble_le [IsFiniteMeasure μ] {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) {v c : ℝ}
    (hvar : ∀ i ∈ s, Var[f i; μ] ≤ v)
    (hcov : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov[f i, f j; μ] ≤ c) :
    Var[fun ω ↦ ∑ i ∈ s, w i * f i ω; μ] ≤
      c * (∑ i ∈ s, w i) ^ 2 + (v - c) * ∑ i ∈ s, w i ^ 2 := by
  rw [variance_weightedEnsemble w f hf]
  refine (add_le_add
    ((Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (hvar i hi) (sq_nonneg _)).trans_eq (Finset.sum_mul _ _ _).symm)
    ((Finset.sum_le_sum fun p hp ↦ by
      obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.1 hp
      exact mul_le_mul_of_nonneg_left (hcov p.fst h1 p.snd h2 hne)
        (mul_nonneg (hw p.fst h1) (hw p.snd h2))).trans_eq (Finset.sum_mul _ _ _).symm)).trans_eq ?_
  rw [sum_offDiag_mul]; ring

/-- **Ensemble variance ambiguity decomposition.** For affine weights (`∑ i ∈ s, w i = 1`), the
variance of the weighted ensemble plus the weighted average of member-to-ensemble disagreement
variances equals the weighted average of member variances. -/
theorem variance_weightedEnsemble_add_ambiguity [IsFiniteMeasure μ] {s : Finset ι} {w : ι → ℝ}
    (hw1 : ∑ i ∈ s, w i = 1) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    Var[fun ω ↦ ∑ i ∈ s, w i * f i ω; μ] +
        ∑ i ∈ s, w i * Var[fun ω ↦ f i ω - ∑ j ∈ s, w j * f j ω; μ] =
      ∑ i ∈ s, w i * Var[f i; μ] := by
  set fbar : Ω → ℝ := fun ω ↦ ∑ j ∈ s, w j * f j ω
  have hbar_lp : MemLp fbar 2 μ := memLp_finsetSum s fun j hj ↦ (hf j hj).const_mul (w j)
  have hint_f : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ (hf i hi).integrable one_le_two
  have hmean_bar : ∫ ω, fbar ω ∂μ = ∑ j ∈ s, w j * ∫ ω, f j ω ∂μ := by
    rw [integral_finsetSum s fun j hj ↦ (hint_f j hj).const_mul (w j)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  set X : ι → Ω → ℝ := fun i ω ↦ f i ω - ∫ ω', f i ω' ∂μ
  set Xbar : Ω → ℝ := fun ω ↦ fbar ω - ∫ ω', fbar ω' ∂μ
  have hXbar_eq : ∀ ω, Xbar ω = ∑ j ∈ s, w j * X j ω := fun ω ↦ by
    simp only [Xbar, X, fbar, hmean_bar, mul_sub, Finset.sum_sub_distrib]
  have hX_sq : ∀ i ∈ s, Integrable (fun ω ↦ w i * X i ω ^ 2) μ := fun i hi ↦
    ((hf i hi).sub (memLp_const _)).integrable_sq.const_mul _
  have hdiff_sq : ∀ i ∈ s, Integrable (fun ω ↦ w i * (X i ω - Xbar ω) ^ 2) μ := fun i hi ↦
    (((hf i hi).sub (memLp_const _)).sub (hbar_lp.sub (memLp_const _))).integrable_sq.const_mul _
  have hXbar_sq : Integrable (fun ω ↦ Xbar ω ^ 2) μ := (hbar_lp.sub (memLp_const _)).integrable_sq
  have hint_eq : ∫ ω, (Xbar ω ^ 2 + ∑ i ∈ s, w i * (X i ω - Xbar ω) ^ 2) ∂μ =
      ∫ ω, ∑ i ∈ s, w i * X i ω ^ 2 ∂μ :=
    integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only; rw [hXbar_eq ω]; exact weighted_sq_add_sub_sq hw1)
  rw [integral_add hXbar_sq (integrable_finsetSum s hdiff_sq),
    integral_finsetSum s hdiff_sq, integral_finsetSum s hX_sq] at hint_eq
  have h1 : ∑ i ∈ s, w i * Var[fun ω ↦ f i ω - fbar ω; μ] =
      ∑ i ∈ s, ∫ ω, w i * (X i ω - Xbar ω) ^ 2 ∂μ :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [variance_eq_integral (X := fun ω ↦ f i ω - fbar ω)
        ((hf i hi).sub hbar_lp).aemeasurable, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [X, Xbar, integral_sub (hint_f i hi) (hbar_lp.integrable one_le_two)]; ring
  have h2 : ∑ i ∈ s, w i * Var[f i; μ] = ∑ i ∈ s, ∫ ω, w i * X i ω ^ 2 ∂μ :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [variance_eq_integral (hf i hi).aemeasurable, ← integral_const_mul]
  rw [variance_eq_integral hbar_lp.aemeasurable, h1, h2]; exact hint_eq

/-- **Convex averaging never increases variance.** For nonnegative weights summing to `1`, the
variance of the weighted ensemble is at most the weighted average of member variances. -/
theorem variance_weightedEnsemble_le_sum_variance [IsFiniteMeasure μ] {s : Finset ι} {w : ι → ℝ}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    Var[fun ω ↦ ∑ i ∈ s, w i * f i ω; μ] ≤ ∑ i ∈ s, w i * Var[f i; μ] := by
  linarith [variance_weightedEnsemble_add_ambiguity hw1 f hf,
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw0 i hi)
      (variance_nonneg (fun ω ↦ f i ω - ∑ j ∈ s, w j * f j ω) μ)]

end Weighted

/-! ### Uniform ensemble averages on a finite index set -/

section Average

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Diagonal and off-diagonal decomposition of a uniform ensemble average.** For any finite
index set `s` (including `∅`), `Var[(∑ i ∈ s, f i) / s.card]` equals the sum of member variances
and off-diagonal covariances divided by `s.card ^ 2`. -/
theorem variance_average_eq [IsFiniteMeasure μ] {s : Finset ι} (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    Var[fun ω ↦ (∑ i ∈ s, f i ω) / s.card; μ] =
      ((∑ i ∈ s, Var[f i; μ]) + ∑ p ∈ s.offDiag, cov[f p.fst, f p.snd; μ]) /
        (s.card : ℝ) ^ 2 := by
  rw [average_eq_weightedSum, variance_weightedEnsemble (fun _ ↦ (s.card : ℝ)⁻¹) f hf,
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- **Variance of a uniform equicorrelated average.** A nonempty finite family with common
variance `v` and pairwise covariance `c` has average variance `c + (v - c) / s.card`. -/
theorem variance_average_of_eq [IsFiniteMeasure μ] {s : Finset ι} (hs : s.Nonempty)
    (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) {v c : ℝ}
    (hvar : ∀ i ∈ s, Var[f i; μ] = v)
    (hcov : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov[f i, f j; μ] = c) :
    Var[fun ω ↦ (∑ i ∈ s, f i ω) / s.card; μ] = c + (v - c) / s.card := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.card_ne_zero
  rw [average_eq_weightedSum,
    variance_weightedEnsemble_of_eq (fun _ ↦ (s.card : ℝ)⁻¹) f hf hvar hcov]
  simp only [Finset.sum_const, nsmul_eq_mul]; field_simp

/-- **Upper bound for a uniform ensemble average.** A nonempty finite family with variances at most
`v` and pairwise covariances at most `c` has average variance at most `c + (v - c) / s.card`. -/
theorem variance_average_le [IsFiniteMeasure μ] {s : Finset ι} (hs : s.Nonempty)
    (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) {v c : ℝ}
    (hvar : ∀ i ∈ s, Var[f i; μ] ≤ v)
    (hcov : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov[f i, f j; μ] ≤ c) :
    Var[fun ω ↦ (∑ i ∈ s, f i ω) / s.card; μ] ≤ c + (v - c) / s.card := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.card_ne_zero
  rw [average_eq_weightedSum]
  refine (variance_weightedEnsemble_le (fun _ _ ↦ inv_nonneg.2 (Nat.cast_nonneg _)) f hf
    hvar hcov).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul]; field_simp

/-- **Excess variance of nonuniform affine weights.** For equicorrelated predictors, any affine
combination (`∑ i ∈ s, w i = 1`) exceeds the variance of the uniform average by
`(v - c) * ∑ i ∈ s, (w i - (s.card : ℝ)⁻¹) ^ 2`. -/
theorem variance_weightedEnsemble_sub_average [IsFiniteMeasure μ] {s : Finset ι} {w : ι → ℝ}
    (hw1 : ∑ i ∈ s, w i = 1) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) {v c : ℝ}
    (hvar : ∀ i ∈ s, Var[f i; μ] = v)
    (hcov : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov[f i, f j; μ] = c) :
    Var[fun ω ↦ ∑ i ∈ s, w i * f i ω; μ] - Var[fun ω ↦ (∑ i ∈ s, f i ω) / s.card; μ] =
      (v - c) * ∑ i ∈ s, (w i - (s.card : ℝ)⁻¹) ^ 2 := by
  have hs := nonempty_of_sum_eq_one hw1
  rw [variance_weightedEnsemble_of_eq w f hf hvar hcov,
    variance_average_of_eq hs f hf hvar hcov, hw1, sum_sub_inv_card_sq hs hw1]
  ring

/-- **Optimality of uniform averaging.** Among all affine combinations (`∑ i ∈ s, w i = 1`) of
equicorrelated predictors on a finite measure space, uniform averaging minimizes the variance. -/
theorem variance_average_le_variance_weightedEnsemble [IsFiniteMeasure μ] {s : Finset ι}
    {w : ι → ℝ} (hw1 : ∑ i ∈ s, w i = 1) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ)
    {v c : ℝ} (hvar : ∀ i ∈ s, Var[f i; μ] = v)
    (hcov : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov[f i, f j; μ] = c) :
    Var[fun ω ↦ (∑ i ∈ s, f i ω) / s.card; μ] ≤ Var[fun ω ↦ ∑ i ∈ s, w i * f i ω; μ] := by
  have hdiff := variance_weightedEnsemble_sub_average hw1 f hf hvar hcov
  have hnonneg : 0 ≤ (v - c) * ∑ i ∈ s, (w i - (s.card : ℝ)⁻¹) ^ 2 := by
    by_cases hcard : 2 ≤ s.card
    · obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < s.card)
      have hcv : c ≤ v := by
        rw [← hcov i hi j hj hne]
        exact cov_le_var_of_eq (hf i hi) (hf j hj) (hvar i hi) (hvar j hj)
      exact mul_nonneg (sub_nonneg.2 hcv) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1
        (by have := (nonempty_of_sum_eq_one hw1).card_pos; omega : s.card = 1)
      simp only [Finset.sum_singleton] at hw1; simp [hw1]
  linarith

end Average

/-! ### Ensemble average variance on `Fin B`, correlation bounds, and `B → ∞` limit -/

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
theorem rho_mem_Icc_of_equicorrelated (μ : Measure Ω) [IsFiniteMeasure μ] {B : ℕ} (hB : 2 ≤ B)
    (f : Fin B → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) {σ ρ : ℝ} (hσ : σ ≠ 0)
    (hvar : ∀ i, variance (f i) μ = σ ^ 2)
    (hcov : ∀ i j, i ≠ j → covariance (f i) (f j) μ = ρ * σ ^ 2) :
    -(1 : ℝ) / ((B : ℝ) - 1) ≤ ρ ∧ ρ ≤ 1 := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hB1 : (0 : ℝ) < (B : ℝ) - 1 := sub_pos.2 (by exact_mod_cast (by omega : 1 < B))
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (by omega)
  have hfac : 0 ≤ ρ + (1 - ρ) / B := nonneg_of_mul_nonneg_right
    (variance_ensembleAverage μ (by omega) f hf σ ρ hvar hcov ▸ variance_nonneg _ _) hσ2
  refine ⟨(div_le_iff₀ hB1).2 ?_, ?_⟩
  · have hmul : 0 ≤ (B : ℝ) * (ρ + (1 - ρ) / B) := mul_nonneg hBpos.le hfac
    have heq : (B : ℝ) * (ρ + (1 - ρ) / B) = ((B : ℝ) - 1) * ρ + 1 := by field_simp; ring
    linarith
  · have hle : ρ * σ ^ 2 ≤ σ ^ 2 := by
      rw [← hcov ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)]
      exact cov_le_var_of_eq (hf _) (hf _) (hvar _) (hvar _)
    nlinarith

/-- **Zero variance characterization.** For `B ≥ 2` predictions with common nonzero variance `σ²`
and pairwise covariance `ρ σ²`, the ensemble variance is `0` iff `ρ = -1 / (B - 1)`. -/
theorem variance_ensembleAverage_eq_zero_iff (μ : Measure Ω) [IsFiniteMeasure μ] {B : ℕ}
    (hB : 2 ≤ B) (f : Fin B → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) {σ ρ : ℝ} (hσ : σ ≠ 0)
    (hvar : ∀ i, variance (f i) μ = σ ^ 2)
    (hcov : ∀ i j, i ≠ j → covariance (f i) (f j) μ = ρ * σ ^ 2) :
    variance (fun ω ↦ (∑ i, f i ω) / B) μ = 0 ↔ ρ = -(1 : ℝ) / ((B : ℝ) - 1) := by
  have hBpos : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hB1 : (B : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : B ≠ 1))
  rw [variance_ensembleAverage μ (by omega) f hf σ ρ hvar hcov, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 hσ)]
  constructor
  · intro h
    have heq : (B : ℝ) * (ρ + (1 - ρ) / B) = ((B : ℝ) - 1) * ρ + 1 := by field_simp; ring
    rw [h, mul_zero] at heq; rw [eq_div_iff hB1]; linarith
  · intro h; rw [h]; field_simp; ring

/-- **Uncorrelated ensemble average (`ρ = 0`).** Averaging `B ≥ 1` pairwise uncorrelated
predictions of common variance `σ²` divides the variance by `B`. -/
theorem variance_ensembleAverage_of_covariance_eq_zero (μ : Measure Ω) [IsFiniteMeasure μ]
    {B : ℕ} (hB : 0 < B) (f : Fin B → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) (σ : ℝ)
    (hvar : ∀ i, variance (f i) μ = σ ^ 2)
    (hcov : ∀ i j, i ≠ j → covariance (f i) (f j) μ = 0) :
    variance (fun ω ↦ (∑ i, f i ω) / B) μ = σ ^ 2 / B := by
  rw [variance_ensembleAverage μ hB f hf σ 0 hvar (fun i j hij ↦ by rw [zero_mul, hcov i j hij])]
  ring

/-- **Pairwise independent ensemble average.** Averaging `B ≥ 1` pairwise independent
square-integrable predictions of common variance `σ²` divides the variance by `B`, with no
finiteness assumption on `μ`. -/
theorem variance_ensembleAverage_of_pairwise_indepFun (μ : Measure Ω) {B : ℕ} (hB : 0 < B)
    (f : Fin B → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) (hind : Pairwise fun i j ↦ f i ⟂ᵢ[μ] f j)
    (σ : ℝ) (hvar : ∀ i, variance (f i) μ = σ ^ 2) :
    variance (fun ω ↦ (∑ i, f i ω) / B) μ = σ ^ 2 / B := by
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
  have hfun : (fun ω ↦ (∑ i, f i ω) / (B : ℝ)) = fun ω ↦ (B : ℝ)⁻¹ * (∑ i, f i) ω := by
    ext ω; simp [div_eq_inv_mul]
  rw [hfun, variance_const_mul,
    IndepFun.variance_sum (fun i _ ↦ hf i) (fun i _ j _ hij ↦ hind hij)]
  simp only [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- **Perfectly correlated ensemble (`ρ = 1`).** If all `B ≥ 1` predictions share variance `σ²`
and pairwise covariance `σ²`, averaging gives no variance reduction. -/
theorem variance_ensembleAverage_of_cov_eq_var (μ : Measure Ω) [IsFiniteMeasure μ] {B : ℕ}
    (hB : 0 < B) (f : Fin B → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) (σ : ℝ)
    (hvar : ∀ i, variance (f i) μ = σ ^ 2)
    (hcov : ∀ i j, i ≠ j → covariance (f i) (f j) μ = σ ^ 2) :
    variance (fun ω ↦ (∑ i, f i ω) / B) μ = σ ^ 2 := by
  rw [variance_ensembleAverage μ hB f hf σ 1 hvar (fun i j hij ↦ by rw [one_mul, hcov i j hij])]
  ring

/-- **Weak variance reduction.** Averaging `B ≥ 1` square-integrable predictions of variance at
most `σ²` yields variance at most `σ²`, regardless of correlations. -/
theorem variance_ensembleAverage_le_sq (μ : Measure Ω) [IsFiniteMeasure μ] {B : ℕ} (hB : 0 < B)
    (f : Fin B → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) (σ : ℝ)
    (hvar : ∀ i, variance (f i) μ ≤ σ ^ 2) :
    variance (fun ω ↦ (∑ i, f i ω) / B) μ ≤ σ ^ 2 := by
  have hcov : ∀ i j, i ≠ j → covariance (f i) (f j) μ ≤ 1 * σ ^ 2 := fun i j _ ↦ by
    linarith [variance_sub (hf i) (hf j), variance_nonneg (f i - f j) μ, hvar i, hvar j]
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

/-- **Correlation floor (for `B ≥ 1` with `ρ ≤ 1`).** The variance of an equicorrelated ensemble
average is at least `ρ σ²`. -/
theorem mul_sq_le_variance_ensembleAverage (μ : Measure Ω) [IsFiniteMeasure μ] {B : ℕ}
    (hB : 0 < B) (f : Fin B → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) {σ ρ : ℝ} (hρ : ρ ≤ 1)
    (hvar : ∀ i, variance (f i) μ = σ ^ 2)
    (hcov : ∀ i j, i ≠ j → covariance (f i) (f j) μ = ρ * σ ^ 2) :
    ρ * σ ^ 2 ≤ variance (fun ω ↦ (∑ i, f i ω) / B) μ := by
  rw [variance_ensembleAverage μ hB f hf σ ρ hvar hcov]
  linarith [mul_nonneg (sq_nonneg σ) (div_nonneg (sub_nonneg.2 hρ) (Nat.cast_nonneg B))]

/-- **Correlation floor for `B ≥ 2` without assuming `ρ ≤ 1`.** -/
theorem mul_sq_le_variance_ensembleAverage_of_two_le (μ : Measure Ω) [IsFiniteMeasure μ] {B : ℕ}
    (hB : 2 ≤ B) (f : Fin B → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) (σ ρ : ℝ)
    (hvar : ∀ i, variance (f i) μ = σ ^ 2)
    (hcov : ∀ i j, i ≠ j → covariance (f i) (f j) μ = ρ * σ ^ 2) :
    ρ * σ ^ 2 ≤ variance (fun ω ↦ (∑ i, f i ω) / B) μ := by
  by_cases hσ : σ = 0
  · subst hσ; simp [variance_nonneg]
  · exact mul_sq_le_variance_ensembleAverage μ (by omega) f hf
      (rho_mem_Icc_of_equicorrelated μ hB f hf hσ hvar hcov).right hvar hcov

/-- **Strict correlation floor for finite `B`.** When `σ ≠ 0` and `ρ < 1`, the ensemble average
variance stays strictly above `ρ σ²` for every finite `B ≥ 1`. -/
theorem mul_sq_lt_variance_ensembleAverage (μ : Measure Ω) [IsFiniteMeasure μ] {B : ℕ}
    (hB : 0 < B) (f : Fin B → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) {σ ρ : ℝ} (hσ : σ ≠ 0)
    (hρ : ρ < 1) (hvar : ∀ i, variance (f i) μ = σ ^ 2)
    (hcov : ∀ i j, i ≠ j → covariance (f i) (f j) μ = ρ * σ ^ 2) :
    ρ * σ ^ 2 < variance (fun ω ↦ (∑ i, f i ω) / B) μ := by
  rw [variance_ensembleAverage μ hB f hf σ ρ hvar hcov]
  linarith [mul_pos (sq_pos_of_ne_zero hσ) (div_pos (sub_pos.2 hρ) (Nat.cast_pos.2 hB))]

/-- **Monotonicity in ensemble size.** Adding members to an equicorrelated sequence never
increases the ensemble average variance. -/
theorem variance_ensembleAverage_antitone (μ : Measure Ω) [IsFiniteMeasure μ] (f : ℕ → Ω → ℝ)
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
    rw [← hcov 0 1 zero_ne_one]; exact cov_le_var_of_eq (hf 0) (hf 1) (hvar 0) (hvar 1)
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
theorem nonneg_mul_sq_of_nat_equicorrelated (μ : Measure Ω) [IsFiniteMeasure μ] (f : ℕ → Ω → ℝ)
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
  set fbar : Ω → ℝ := fun ω ↦ (∑ i, f i ω) / B
  have hfbar : MemLp fbar 2 μ := by
    have : fbar = fun ω ↦ (B : ℝ)⁻¹ * ∑ i, f i ω := by ext ω; simp [fbar, div_eq_inv_mul]
    rw [this]; exact (memLp_finsetSum Finset.univ fun i _ ↦ hf i).const_mul _
  have hsub := variance_eq_sub (X := fun ω ↦ fbar ω - c) (hfbar.sub (memLp_const c))
  rw [variance_sub_const hfbar.aestronglyMeasurable c,
    variance_ensembleAverage μ hB f hf σ ρ hvar hcov,
    integral_sub (hfbar.integrable one_le_two) (integrable_const c), integral_const,
    probReal_univ, one_smul,
    integral_ensembleAverage μ hB f (fun i ↦ (hf i).integrable one_le_two) hmean] at hsub
  simp only [Pi.pow_apply] at hsub; linarith

end BiasVariance

/-! ### Concrete checks and sharpness counterexamples -/

section Checks

private noncomputable def factorMeasure (B : ℕ) : Measure (Bool × Fin (B + 1)) :=
  (((2 * (B + 1) : ℕ) : ℝ≥0∞)⁻¹) • Measure.count

private lemma isProbabilityMeasure_factorMeasure (B : ℕ) :
    IsProbabilityMeasure (factorMeasure B) := ⟨by
  rw [factorMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (by omega)) (ENNReal.natCast_ne_top _)⟩

private noncomputable def factorBasis (B : ℕ) (k : Fin (B + 1)) : Bool × Fin (B + 1) → ℝ :=
  fun p ↦ if p.snd = k then (if p.fst then Real.sqrt (B + 1 : ℝ) else -Real.sqrt (B + 1 : ℝ))
    else 0

private lemma cov_factorBasis (B : ℕ) (k l : Fin (B + 1)) :
    cov[factorBasis B k, factorBasis B l; factorMeasure B] = if k = l then 1 else 0 := by
  have hint : ∀ m, ∫ p, factorBasis B m p ∂factorMeasure B = 0 := fun m ↦ by
    rw [factorMeasure, integral_smul_measure, integral_count]
    simp [factorBasis, Fintype.sum_prod_type]
  rw [covariance, hint k, hint l]
  simp only [sub_zero, factorMeasure, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]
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
  fun p ↦ Real.sqrt (ρ * v) * factorBasis B (Fin.last B) p +
    Real.sqrt ((1 - ρ) * v) * factorBasis B i.castSucc p

private lemma commonFactor_var_cov {B : ℕ} {v ρ : ℝ} (hv : 0 ≤ v) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (∀ i, MemLp (commonFactor B v ρ i) 2 (factorMeasure B)) ∧
      (∀ i, Var[commonFactor B v ρ i; factorMeasure B] = v) ∧
      (∀ i j, i ≠ j → cov[commonFactor B v ρ i, commonFactor B v ρ j; factorMeasure B] =
        ρ * v) := by
  have : IsProbabilityMeasure (factorMeasure B) := isProbabilityMeasure_factorMeasure B
  have hlp : ∀ k, MemLp (factorBasis B k) 2 (factorMeasure B) := fun _ ↦ .of_discrete
  have hmem : ∀ i, MemLp (commonFactor B v ρ i) 2 (factorMeasure B) := fun i ↦
    ((hlp (Fin.last B)).const_mul _).add ((hlp i.castSucc).const_mul _)
  have hcov_all : ∀ i j : Fin B,
      cov[commonFactor B v ρ i, commonFactor B v ρ j; factorMeasure B] =
        ρ * v + (if i = j then (1 - ρ) * v else 0) := fun i j ↦ by
    have h0 := (hlp (Fin.last B)).const_mul (Real.sqrt (ρ * v))
    have hi := (hlp i.castSucc).const_mul (Real.sqrt ((1 - ρ) * v))
    have hj := (hlp j.castSucc).const_mul (Real.sqrt ((1 - ρ) * v))
    change cov[_ + _, _ + _; factorMeasure B] = _
    rw [covariance_add_left h0 hi (h0.add hj), covariance_add_right h0 h0 hj,
      covariance_add_right hi h0 hj]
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
    Var[fun p ↦ (∑ i : Fin 2, commonFactor 2 2 (3 / 10) i p) / (2 : ℕ); factorMeasure 2] =
        13 / 10 ∧
      Var[fun p ↦ (∑ i : Fin 5, commonFactor 5 2 (3 / 10) i p) / (5 : ℕ); factorMeasure 5] =
        22 / 25 := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcalc : ∀ B, 0 < B →
      Var[fun p ↦ (∑ i : Fin B, commonFactor B 2 (3 / 10) i p) / B; factorMeasure B] =
        2 * (3 / 10 + (1 - 3 / 10) / B) := fun B hB ↦ by
    have : IsProbabilityMeasure (factorMeasure B) := isProbabilityMeasure_factorMeasure B
    obtain ⟨hmem, hvar, hcov⟩ := commonFactor_var_cov (B := B) (v := 2) (ρ := 3 / 10)
      (by norm_num) (by norm_num) (by norm_num)
    rw [variance_ensembleAverage (factorMeasure B) hB _ hmem (Real.sqrt 2) (3 / 10)
      (fun i ↦ by rw [hvar i, hsq]) (fun i j hij ↦ by rw [hcov i j hij, hsq]), hsq]
  rw [hcalc 2 (by decide), hcalc 5 (by decide)]; norm_num

/-- Concrete check (`ρ = 1`): identically correlated predictors with `v = σ²` and `ρ = 1` have
common variance `σ²` and pairwise covariance `σ²`, giving no variance reduction (sharpness of
`ρ < 1` in `TauCeti.variance_ensembleAverage_lt_sq`). -/
example (B : ℕ) (hB : 0 < B) (σ : ℝ) :
    let μ := factorMeasure B
    let f := commonFactor B (σ ^ 2) 1
    IsProbabilityMeasure μ ∧ (∀ i, Var[f i; μ] = σ ^ 2) ∧
      (∀ i j, i ≠ j → cov[f i, f j; μ] = 1 * σ ^ 2) ∧
      Var[fun p ↦ (∑ i, f i p) / B; μ] = σ ^ 2 := by
  intro μ f
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_factorMeasure B
  obtain ⟨hmem, hvar, hcov⟩ := commonFactor_var_cov (B := B) (sq_nonneg σ) zero_le_one le_rfl
  refine ⟨hprob, hvar, hcov, variance_ensembleAverage_of_cov_eq_var μ hB f hmem σ hvar
    fun i j hij ↦ by rw [hcov i j hij, one_mul]⟩

/-- Concrete check (`ρ = -1 / (B - 1)`): indicators `f i ω = 1{ω = i}` under the uniform law on
`Fin B` (`B ≥ 2`) attain `ρ = -1 / (B - 1)` with positive variance and zero ensemble variance. -/
example (B : ℕ) (hB : 2 ≤ B) :
    let μ : Measure (Fin B) := ((B : ℝ≥0∞)⁻¹) • Measure.count
    let f : Fin B → Fin B → ℝ := fun i ω ↦ if ω = i then 1 else 0
    let v : ℝ := ((B : ℝ) - 1) / (B : ℝ) ^ 2
    IsProbabilityMeasure μ ∧ 0 < v ∧ (∀ i, Var[f i; μ] = v) ∧
      (∀ i j, i ≠ j → cov[f i, f j; μ] = (-(1 : ℝ) / ((B : ℝ) - 1)) * v) ∧
      Var[fun ω ↦ (∑ i, f i ω) / B; μ] = 0 := by
  intro μ f v
  have hBpos : 0 < B := by omega
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hBpos.ne'
  have hB1 : (0 : ℝ) < (B : ℝ) - 1 := sub_pos.2 (by exact_mod_cast (by omega : 1 < B))
  have hprob : IsProbabilityMeasure μ := ⟨by
    change (((B : ℝ≥0∞)⁻¹) • Measure.count) Set.univ = 1
    rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hBpos.ne') (ENNReal.natCast_ne_top B)⟩
  have hmean : ∀ i, ∫ ω, f i ω ∂μ = (B : ℝ)⁻¹ := fun i ↦ by
    simp [μ, f, integral_smul_measure, integral_count, ENNReal.toReal_inv]
  have hcov : ∀ i j, cov[f i, f j; μ] =
      (if i = j then (B : ℝ)⁻¹ else 0) - ((B : ℝ)⁻¹) ^ 2 := fun i j ↦ by
    rw [covariance_eq_sub (.of_discrete) (.of_discrete), hmean i, hmean j]
    simp only [μ, integral_smul_measure, integral_count, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, smul_eq_mul, Pi.mul_apply, f, sq]
    by_cases hij : i = j
    · subst hij; simp [mul_comm]
    · simp [fun ω : Fin B ↦ show (if ω = i then (1 : ℝ) else 0) * (if ω = j then 1 else 0) = 0
        by by_cases h1 : ω = i <;> simp [h1, hij], hij]
  have hvar : ∀ i, Var[f i; μ] = v := fun i ↦ by
    rw [← covariance_self (measurable_of_finite (f i)).aemeasurable, hcov i i]
    simp only [ite_true, v]; field_simp
  have hcov_ne : ∀ i j, i ≠ j → cov[f i, f j; μ] = (-(1 : ℝ) / ((B : ℝ) - 1)) * v := fun i j hij ↦
    by rw [hcov i j, ite_eq_right_iff.2 (fun h ↦ (hij h).elim)]; simp only [v]; field_simp; ring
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
  have hint : ∀ a : ℝ, Integrable (Set.indicator {k} fun _ : ℕ ↦ a) Measure.count := fun _ ↦
    (integrable_indicator_iff (measurableSet_singleton k)).2 (integrableOn_const (by simp))
  have hsq : (fun n ↦ g n ^ 2) = Set.indicator {k} fun _ ↦ c ^ 2 := by
    ext n; by_cases h : n = k <;> simp [g, h]
  refine ⟨hint c, (memLp_two_iff_integrable_sq (by fun_prop)).2 (hsq ▸ hint (c ^ 2)), ?_⟩
  rw [integral_indicator_const c (measurableSet_singleton k)]; simp [Measure.real]

private lemma count_counterexample_var_cov :
    let f0 : ℕ → ℝ := Set.indicator {0} fun _ ↦ 1
    let f1 : ℕ → ℝ := Set.indicator {1} fun _ ↦ -1
    Var[f0; Measure.count] = 0 ∧ Var[f1; Measure.count] = 0 ∧ cov[f0, f1; Measure.count] = 0 := by
  intro f0 f1
  obtain ⟨_, _, hint0⟩ := indicator_singleton_count_spec 0 1
  obtain ⟨_, _, hint1⟩ := indicator_singleton_count_spec 1 (-1)
  have hinf : ∀ a : ℝ≥0∞, a ≠ 0 → ∫⁻ _ in Set.Ici (2 : ℕ), a ∂Measure.count = ∞ := fun a ha ↦ by
    rw [setLIntegral_const, Measure.count_apply measurableSet_Ici,
      (Set.Ici_infinite (2 : ℕ)).encard_eq, ENat.toENNReal_top, ENNReal.mul_top ha]
  have hevar : ∀ g : ℕ → ℝ, (∀ n, 2 ≤ n → g n = 0) → ∫ n, g n ∂Measure.count ≠ 0 →
      Var[g; Measure.count] = 0 := fun g hg hne ↦ by
    set c := ∫ n, g n ∂Measure.count
    have hlb : ∫⁻ _ in Set.Ici (2 : ℕ), ‖c‖ₑ ^ 2 ∂Measure.count ≤ evariance g Measure.count :=
      (setLIntegral_congr_fun measurableSet_Ici fun n hn ↦ by
        simp [hg n (Set.mem_Ici.1 hn), c]).trans_le (setLIntegral_le_lintegral _ _)
    rw [hinf _ (pow_ne_zero 2 (by simpa [c] using hne))] at hlb
    rw [variance, eq_top_iff.2 hlb, ENNReal.toReal_top]
  refine ⟨hevar f0 (fun n hn ↦ by simp [f0]; omega) (by rw [hint0]; norm_num),
    hevar f1 (fun n hn ↦ by simp [f1]; omega) (by rw [hint1]; norm_num), ?_⟩
  rw [covariance, integral_undef]; intro hint
  have hge : ∫⁻ _ in Set.Ici (2 : ℕ), (1 : ℝ≥0∞) ∂Measure.count ≤
      ∫⁻ n, ‖(f0 n - ∫ m, f0 m ∂Measure.count) * (f1 n - ∫ m, f1 m ∂Measure.count)‖ₑ
        ∂Measure.count :=
    (setLIntegral_congr_fun measurableSet_Ici fun n hn ↦ by
      have hn' : 2 ≤ n := Set.mem_Ici.1 hn
      dsimp only [f0, f1]
      rw [Set.indicator_of_notMem (by simp; omega), Set.indicator_of_notMem (by simp; omega),
        hint0, hint1]; norm_num).trans_le (setLIntegral_le_lintegral _ _)
  rw [hinf 1 one_ne_zero] at hge
  exact (lt_top_iff_ne_top.1 hint.hasFiniteIntegral) (top_le_iff.1 hge)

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
    change ((∫ n, f0 n ∂Measure.count) + ∫ n, f1 n ∂Measure.count) / (2 : ℕ) = 0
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

private noncomputable def geomProb : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac n

private lemma isProbabilityMeasure_geomProb : IsProbabilityMeasure geomProb := ⟨by
  rw [geomProb, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one, pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
    (ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.2 two_ne_zero) ENNReal.inv_two_add_inv_two.symm)
  rw [hsub, ENNReal.mul_inv_cancel (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
    (ENNReal.inv_ne_top.2 two_ne_zero)]⟩

private lemma not_integrable_pow_two_geomProb :
    ¬ Integrable (fun n : ℕ ↦ (2 : ℝ) ^ n) geomProb := by
  intro hint; have h := hint.hasFiniteIntegral
  rw [HasFiniteIntegral, geomProb, lintegral_sum_measure] at h
  have hterm : ∀ n : ℕ, ∫⁻ k, ‖(2 : ℝ) ^ k‖ₑ ∂(((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac n) =
      (2 : ℝ≥0∞)⁻¹ := fun n ↦ by
    rw [lintegral_smul_measure, lintegral_dirac' _ (by fun_prop), smul_eq_mul,
      Real.eNorm_eq_ofReal (by positivity : 0 ≤ (2 : ℝ) ^ n), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, pow_succ, mul_right_comm, ← mul_pow,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
  simp_rw [hterm, ENNReal.tsum_const, ENat.card_eq_top_of_infinite, ENat.toENNReal_top,
    ENNReal.top_mul (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)] at h
  exact lt_irrefl ∞ h

private lemma geomProb_counterexample_var_cov :
    let f0 : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
    let f1 : ℕ → ℝ := fun n ↦ (if n = 0 then 1 else 0) - (2 : ℝ) ^ n
    Var[f0; geomProb] = 0 ∧ Var[f1; geomProb] = 0 ∧ cov[f0, f1; geomProb] = 0 := by
  intro f0 f1
  have : IsProbabilityMeasure geomProb := isProbabilityMeasure_geomProb
  have hh_int : Integrable (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) geomProb :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun n ↦ by split_ifs <;> norm_num)
  have hnot1 : ¬ Integrable f1 geomProb := fun h1 ↦
    not_integrable_pow_two_geomProb
      (by convert hh_int.sub h1 using 1; ext n; simp only [Pi.sub_apply, f1]; ring)
  refine ⟨variance_of_not_memLp (by fun_prop) fun h ↦
      not_integrable_pow_two_geomProb (h.integrable one_le_two),
    variance_of_not_memLp (by fun_prop) fun h ↦ hnot1 (h.integrable one_le_two), ?_⟩
  rw [covariance, integral_undef]
  rw [integral_undef not_integrable_pow_two_geomProb, integral_undef hnot1]
  intro hint
  have hdom : Integrable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (2 : ℝ) ^ n) geomProb := by
    refine hint.norm.mono' (by fun_prop) (.of_forall fun n ↦ ?_)
    by_cases hn : n = 0
    · subst hn; simp only [ite_true, norm_zero, sub_zero, norm_mul, Real.norm_eq_abs]; positivity
    · have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      simpa [f0, f1, hn, sq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)] using
        (show (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ n) ^ 2 by nlinarith)
  exact not_integrable_pow_two_geomProb
    (by convert hdom.add hh_int using 1; ext n; by_cases hn : n = 0 <;> simp [hn])

/-- Sharpness of `hf : ∀ i, MemLp (f i) 2 μ` in `TauCeti.variance_ensembleAverage`: on
`(ℕ, geomProb)`, `f 0 n = 2 ^ n` and `f 1 n = 1{n = 0} - 2 ^ n` fail square-integrability, have
`Var[f i] = 0` and `cov[f 0, f 1] = 0`, yet `(f 0 + f 1) / 2` has variance `1 / 16 ≠ 0`. -/
example :
    let f0 : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
    let f1 : ℕ → ℝ := fun n ↦ (if n = 0 then 1 else 0) - (2 : ℝ) ^ n
    let f : Fin 2 → ℕ → ℝ := ![f0, f1]
    IsProbabilityMeasure geomProb ∧ (∀ i, Var[f i; geomProb] = (0 : ℝ) ^ 2) ∧
      (∀ i j, i ≠ j → cov[f i, f j; geomProb] = 0 * (0 : ℝ) ^ 2) ∧
      Var[fun n ↦ (∑ i, f i n) / (2 : ℕ); geomProb] ≠
        (0 : ℝ) ^ 2 * (0 + (1 - 0) / (2 : ℕ)) := by
  intro f0 f1 f
  have : IsProbabilityMeasure geomProb := isProbabilityMeasure_geomProb
  obtain ⟨hvar0, hvar1, hcov01⟩ := geomProb_counterexample_var_cov
  refine ⟨isProbabilityMeasure_geomProb,
    Fin.forall_fin_two.2 ⟨by simpa [f, f0] using hvar0, by simpa [f, f1] using hvar1⟩,
    cov_fin_two_zero hcov01, ?_⟩
  have havg : (fun n ↦ (∑ i, f i n) / (2 : ℕ)) = Set.indicator {0} fun _ ↦ (1 / 2 : ℝ) := by
    ext n; rw [Fin.sum_univ_two]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, f0, f1, Set.indicator_apply,
      Set.mem_singleton_iff]; split_ifs <;> norm_num
  have hmass0 : geomProb.real {0} = 1 / 2 := by
    rw [Measure.real, geomProb, Measure.sum_apply _ (measurableSet_singleton 0), tsum_eq_single 0
      fun n hn ↦ by simp [Measure.dirac_apply' _ (measurableSet_singleton 0), Ne.symm hn]]; simp
  have hlp : MemLp (Set.indicator {0} fun _ : ℕ ↦ (1 / 2 : ℝ)) 2 geomProb :=
    MemLp.of_bound (by fun_prop) 1 (.of_forall fun n ↦ by
      simp only [Set.indicator_apply, Set.mem_singleton_iff]; split_ifs <;> norm_num)
  have hsq : (Set.indicator {0} fun _ : ℕ ↦ (1 / 2 : ℝ)) ^ 2 =
      Set.indicator {0} fun _ : ℕ ↦ (1 / 4 : ℝ) := by
    ext n; simp only [Pi.pow_apply, Set.indicator_apply, Set.mem_singleton_iff]
    split_ifs <;> norm_num
  rw [havg, variance_eq_sub hlp, hsq, integral_indicator_const _ (measurableSet_singleton 0),
    integral_indicator_const _ (measurableSet_singleton 0), hmass0]; norm_num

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
