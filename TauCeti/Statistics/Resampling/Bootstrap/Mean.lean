/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Probability.Cdf.KolmogorovDist
public import TauCeti.Statistics.Resampling.Bootstrap.Basic
import Mathlib.Probability.Independence.Integrable
import TauCeti.Analysis.SpecificLimits.Cesaro.Basic
import TauCeti.Probability.Cdf.Polya
import TauCeti.Probability.CentralLimitTheorem.KolmogorovDist
import TauCeti.Probability.CentralLimitTheorem.Lindeberg
import TauCeti.Probability.StrongLaw
import TauCeti.Topology.Order.PartialSups

/-!
# Consistency of the bootstrap of the mean

Given a real sample `x = (x 0, …, x (n - 1))`, the bootstrap draws a resample `y` of size `n` from
its empirical distribution, and uses the law of `√n (mean y - mean x)`, the *bootstrap law*
(`TauCeti.bootstrapLaw`), as an estimate of the law of the normalized error `√n (Mₙ - m)` of the
mean `Mₙ` of `n` observations with expectation `m`. This file proves that the estimate is strongly
consistent: for independent identically distributed data of finite variance `v`, almost surely the
bootstrap law converges to `N(0, v)` in the Kolmogorov distance, and almost surely its Kolmogorov
distance to the law of `√n (Mₙ - m)` tends to `0`. The case `v = 0`, where `N(0, 0)` is the Dirac
mass at `0`, is included. Consistency with the Gaussian limit needs only pairwise independence of
the data.

The argument separates chance from analysis. Along a fixed sequence `x` whose running averages and
running averages of squares converge, to `a` and `b`, the draws of the resample, centred at the
sample mean and divided by `√n`, form a triangular array with independent rows and row variances
tending to `b - a²`. All entries are eventually smaller than any `ε > 0`, because
`max_{i < n} (x i)² / n` tends to `0`, so the Lindeberg–Feller theorem applies. The strong law of
large numbers says that almost every sequence of data is of this kind. Pólya's theorem passes from
convergence in distribution to the Kolmogorov distance.

## Main results

* `TauCeti.tendstoInDistribution_bootstrap_mean`: the central limit theorem for the resample mean
  along a fixed sequence of data.
* `TauCeti.tendsto_kolmogorovDist_bootstrapLaw_mean`: its form in the Kolmogorov distance, when the
  limiting variance `b - a²` is not `0`.
* `TauCeti.ae_tendsto_kolmogorovDist_bootstrapLaw_mean`: almost sure convergence of the bootstrap
  law to the Gaussian law, for pairwise independent identically distributed data.
* `TauCeti.tendsto_kolmogorovDist_bootstrap_mean`: for independent identically distributed data,
  almost sure convergence of the bootstrap law to the Gaussian law, and of its distance to the law
  of the normalized error of the sample mean to `0`.

## References

* P. J. Bickel and D. A. Freedman, *Some asymptotic theory for the bootstrap*, Ann. Statist. 9
  (1981), 1196–1217.
* K. Singh, *On the asymptotic accuracy of Efron's bootstrap*, Ann. Statist. 9 (1981), 1187–1195.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Theorem 23.4,
  p. 330.
* J. Shao and D. Tu, *The Jackknife and Bootstrap*, Springer, 1995, Theorem 3.1, p. 80.

The reduction to a fixed sequence of data on which the strong law holds follows
`CKSD/Asymptotics/Bootstrap.lean` (`tendstoInMeasure_bootstrap_mean_kolmogorovDistance`, the form
in probability) of B. Braams, `lean-CKSD`, <https://github.com/bjbraams/lean-CKSD>; the central
limit theorem for the resample is proved differently here, through the Lindeberg condition.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Topology

namespace TauCeti

section Deterministic

/-- Jensen's inequality for the square: the square of the mean is at most the mean of the squares.
For an empty sample both are `0`. -/
private theorem sq_finiteMean_le {n : ℕ} (x : Fin n → ℝ) :
    finiteMean ℝ x ^ 2 ≤ finiteMean ℝ fun i ↦ x i ^ 2 := by
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · simp
  have hconv : ConvexOn ℝ Set.univ fun t : ℝ ↦ t ^ 2 := even_two.convexOn_pow
  simpa only [Function.comp_def] using hconv.map_finiteMean_le fun i ↦ Set.mem_univ (x i)

variable {x : ℕ → ℝ} {a b : ℝ}

/-- If the averages of the squares of a real sequence converge, then the normalized deviations
`(√n)⁻¹ (x i - mₙ)`, `i < n`, from the running mean `mₙ` tend to `0` uniformly in `i`. -/
private theorem eventually_forall_abs_lt
    (hb : Tendsto (fun n : ℕ ↦ finiteMean ℝ fun i : Fin n ↦ x i ^ 2) atTop (𝓝 b))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin n,
      |(√n)⁻¹ * (x i - finiteMean ℝ fun j : Fin n ↦ x j)| < ε := by
  have hterm : Tendsto (fun n : ℕ ↦ x n ^ 2 / n) atTop (𝓝 0) := by
    have hb' : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, x i ^ 2) atTop (𝓝 b) := by
      simpa only [finiteMean_eq_inv_smul_sum, Fintype.card_fin,
        Fin.sum_univ_eq_sum_range fun i ↦ x i ^ 2] using hb
    simpa only [smul_eq_mul, inv_mul_eq_div] using tendsto_inv_smul_of_cesaro hb'
  have hlim := hterm.partialSups_div.sqrt.add (hb.div_atTop tendsto_natCast_atTop_atTop).sqrt
  rw [Real.sqrt_zero, add_zero] at hlim
  -- A term whose square is at most `B` is at most `√(B / n)` after normalization.
  have hbound {t B : ℝ} (n : ℕ) (h : t ^ 2 ≤ B) : |(√n)⁻¹ * t| ≤ √(B / n) := by
    refine Real.abs_le_sqrt ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt n.cast_nonneg, inv_mul_eq_div]
    gcongr
  filter_upwards [hlim.eventually_lt_const hε] with n hn i
  rw [mul_sub]
  refine ((abs_sub _ _).trans (add_le_add ?_ ?_)).trans_lt hn
  · exact hbound n (le_partialSups_of_le (fun j ↦ x j ^ 2) i.is_lt.le)
  · exact hbound n (sq_finiteMean_le _)

/-- Conditionally on the sample, the normalized centred draws are square integrable. -/
private theorem memLp_inv_sqrt_mul_sub {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    MemLp (fun y : Fin n → ℝ ↦ (√n)⁻¹ * (y i - finiteMean ℝ x)) 2 (bootstrapKernel n n x) := by
  have : NeZero n := ⟨i.pos.ne'⟩
  have hf : MemLp (fun t : ℝ ↦ (√n)⁻¹ * (t - finiteMean ℝ x)) 2
      (empiricalMeasureOfFintype x : Measure ℝ) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop),
      empiricalMeasureOfFintype_toMeasure_eq_empiricalFiniteMeasure]
    exact integrable_empiricalFiniteMeasure _
  exact ((isIndependentIdenticallyDistributed_eval_bootstrapKernel n x).hasLaw i).memLp_comp hf

/-- Conditionally on the sample, the normalized draws centred at the sample mean have mean `0`. -/
private theorem integral_inv_sqrt_mul_sub {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    ∫ y, (√n)⁻¹ * (y i - finiteMean ℝ x) ∂(bootstrapKernel n n x) = 0 := by
  rw [integral_eval_bootstrapKernel x i fun t ↦ (√n)⁻¹ * (t - finiteMean ℝ x), ← Finset.mul_sum,
    sum_sub_finiteMean, mul_zero, smul_zero]

/-- Conditionally on the sample, the variances of the normalized centred draws add up to the
sample variance with divisor `n`. -/
private theorem sum_variance_inv_sqrt_mul_sub {n : ℕ} (x : Fin n → ℝ) :
    ∑ i : Fin n, Var[fun y : Fin n → ℝ ↦ (√n)⁻¹ * (y i - finiteMean ℝ x); bootstrapKernel n n x] =
      finiteMean ℝ (fun i ↦ x i ^ 2) - finiteMean ℝ x ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hvar (i : Fin n) : Var[fun y : Fin n → ℝ ↦ (√n)⁻¹ * (y i - finiteMean ℝ x);
      bootstrapKernel n n x] = (n : ℝ)⁻¹ * finiteMean ℝ fun i ↦ (x i - finiteMean ℝ x) ^ 2 := by
    rw [variance_of_integral_eq_zero (aemeasurable_bootstrapKernel n n x _)
      (integral_inv_sqrt_mul_sub x i),
      integral_eval_bootstrapKernel x i fun t ↦ ((√n)⁻¹ * (t - finiteMean ℝ x)) ^ 2]
    simp only [mul_pow, inv_pow, Real.sq_sqrt n.cast_nonneg, ← Finset.mul_sum,
      finiteMean_eq_inv_smul_sum (R := ℝ) fun i ↦ (x i - finiteMean ℝ x) ^ 2, Fintype.card_fin,
      smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ hvar i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hn)]
  simpa only [sq] using finiteMean_sub_mul_sub x x

/-- The normalized deviation of the resample mean from the sample mean is the sum of the
normalized centred draws. -/
private theorem sqrt_mul_finiteMean_sub_eq_sum {n : ℕ} (x y : Fin n → ℝ) :
    √n * (finiteMean ℝ y - finiteMean ℝ x) = ∑ i, (√n)⁻¹ * (y i - finiteMean ℝ x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← finiteMean_sub_const, ← Finset.mul_sum,
    sum_eq_card_smul_finiteMean (R := ℝ) fun i ↦ y i - finiteMean ℝ x, Fintype.card_fin,
    smul_eq_mul, ← mul_assoc, inv_mul_eq_div, Real.div_sqrt]

/-- The limit of the averages of the squares is at least the square of the limit of the
averages. -/
private theorem sub_sq_nonneg_of_tendsto
    (ha : Tendsto (fun n : ℕ ↦ finiteMean ℝ fun i : Fin n ↦ x i) atTop (𝓝 a))
    (hb : Tendsto (fun n : ℕ ↦ finiteMean ℝ fun i : Fin n ↦ x i ^ 2) atTop (𝓝 b)) :
    0 ≤ b - a ^ 2 :=
  sub_nonneg.2 (le_of_tendsto_of_tendsto' (ha.pow 2) hb fun _ ↦ sq_finiteMean_le _)

/-- **The bootstrap central limit theorem along a fixed sample sequence.** Let `x` be a real
sequence whose running averages converge to `a` and whose running averages of squares converge to
`b`. If `y` is a resample of size `n + 1` from the sample `x 0, …, x n`, then the
deviation of the mean of `y` from the sample mean, multiplied by `√(n + 1)`, converges in
distribution to any random variable `Z` with law `N(0, b - a²)`. For `b = a²` the limit is the
Dirac mass at `0`. The sizes are `n + 1` because there is no resampling law for an empty sample. -/
theorem tendstoInDistribution_bootstrap_mean
    (ha : Tendsto (fun n : ℕ ↦ finiteMean ℝ fun i : Fin n ↦ x i) atTop (𝓝 a))
    (hb : Tendsto (fun n : ℕ ↦ finiteMean ℝ fun i : Fin n ↦ x i ^ 2) atTop (𝓝 b))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (b - a ^ 2).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) (y : Fin (n + 1) → ℝ) ↦
        √(n + 1 : ℕ) * (finiteMean ℝ y - finiteMean ℝ fun i : Fin (n + 1) ↦ x i)) atTop Z
      (fun n ↦ bootstrapKernel (n + 1) (n + 1) fun i ↦ x i) μ' := by
  simp only [sqrt_mul_finiteMean_sub_eq_sum]
  refine hZ.tendstoInDistribution_sum_of_lindeberg (fun n ↦ ?_)
    (fun n i ↦ memLp_inv_sqrt_mul_sub _ i) (fun n i ↦ integral_inv_sqrt_mul_sub _ i) ?_ ?_
  · exact (isIndependentIdenticallyDistributed_eval_bootstrapKernel (n + 1) _).iIndepFun.comp
      (fun _ t ↦ (√(n + 1 : ℕ))⁻¹ * (t - finiteMean ℝ fun i : Fin (n + 1) ↦ x i))
      fun _ ↦ by fun_prop
  · simp only [sum_variance_inv_sqrt_mul_sub, Real.coe_toNNReal _ (sub_sq_nonneg_of_tendsto ha hb)]
    exact (hb.sub (ha.pow 2)).comp (tendsto_add_atTop_nat 1)
  · -- For large `n` no normalized centred draw reaches the level `ε`.
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_forall_abs_lt hb hε)]
      with n hn
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    refine (integral_eval_bootstrapKernel _ i
      ({t : ℝ | ε ≤ |(√(n + 1 : ℕ))⁻¹ * (t - finiteMean ℝ fun j : Fin (n + 1) ↦ x j)|}.indicator
        fun t ↦ ((√(n + 1 : ℕ))⁻¹ * (t - finiteMean ℝ fun j : Fin (n + 1) ↦ x j)) ^ 2)).trans ?_
    rw [Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (not_le.2 (hn j)) _, smul_zero]

/-- **Consistency of the bootstrap of the mean along a fixed sample sequence.** Let `x` be a real
sequence whose running averages converge to `a` and whose running averages of squares converge to
`b ≠ a²`. Then the bootstrap law of `√n (mean y - mean x)` at the sample `x 0, …, x (n - 1)`
converges to `N(0, b - a²)` in the Kolmogorov distance. This fails for `b = a²`: at the samples
`(1, 0, …, 0)` the bootstrap law gives mass about `2 / e` to `(-∞, 0]`. -/
theorem tendsto_kolmogorovDist_bootstrapLaw_mean
    (ha : Tendsto (fun n : ℕ ↦ finiteMean ℝ fun i : Fin n ↦ x i) atTop (𝓝 a))
    (hb : Tendsto (fun n : ℕ ↦ finiteMean ℝ fun i : Fin n ↦ x i ^ 2) atTop (𝓝 b))
    (hab : b ≠ a ^ 2) :
    Tendsto (fun n : ℕ ↦ kolmogorovDist
      (bootstrapLaw n n (fun x y ↦ √n * (finiteMean ℝ y - finiteMean ℝ x)) fun i ↦ x i)
      (gaussianReal 0 (b - a ^ 2).toNNReal)) atTop (𝓝 0) := by
  have hpos : 0 < b - a ^ 2 := (sub_sq_nonneg_of_tendsto ha hb).lt_of_ne' (sub_ne_zero.2 hab)
  have := nullSingletonClass_gaussianReal (μ := 0) (Real.toNNReal_pos.2 hpos).ne'
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [Measure.map_id, bootstrapLaw_def] using
    (tendstoInDistribution_bootstrap_mean ha hb HasLaw.id).tendsto_kolmogorovDist (by
      simpa only [Measure.map_id] using Measure.continuous_cdf_of_noAtoms _)

end Deterministic

/-- At a constant sample of size `n ≠ 0` the bootstrap law of `√n (mean y - mean x)` is the
Dirac mass at `0`. -/
private theorem bootstrapLaw_mean_const {n : ℕ} (hn : n ≠ 0) (c : ℝ) :
    bootstrapLaw n n (fun x y ↦ √n * (finiteMean ℝ y - finiteMean ℝ x)) (fun _ ↦ c) =
      Measure.dirac 0 := by
  have hn' : (n : ENNReal) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hn)
  rw [bootstrapLaw_eq_sum_dirac hn]
  simp [Function.comp_def, ← Nat.cast_smul_eq_nsmul ENNReal, smul_smul,
    ENNReal.inv_mul_cancel hn' (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n))]

section AlmostSure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Strong consistency of the bootstrap of the mean.** Let `X 0, X 1, …` be pairwise
independent, identically distributed, square integrable real random variables. Then almost surely
the bootstrap law of `√n (mean y - mean x)` at the sample `X 0, …, X (n - 1)` converges to
`N(0, Var[X 0])` in the Kolmogorov distance. For `Var[X 0] = 0` the limit is the Dirac mass at
`0`. -/
theorem ae_tendsto_kolmogorovDist_bootstrapLaw_mean {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : MemLp (X 0) 2 μ) (hind : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ kolmogorovDist
      (bootstrapLaw n n (fun x y ↦ √n * (finiteMean ℝ y - finiteMean ℝ x)) fun i ↦ X i ω)
      (gaussianReal 0 Var[X 0; μ].toNNReal)) atTop (𝓝 0) := by
  -- If `X 0` is almost surely constant with variance `0`, then both laws are `δ₀` for `n ≠ 0`.
  have hconst (c : ℝ) (hc : ∀ᵐ ω ∂μ, X 0 ω = c) (hv : Var[X 0; μ] = 0) :
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ kolmogorovDist
        (bootstrapLaw n n (fun x y ↦ √n * (finiteMean ℝ y - finiteMean ℝ x)) fun i ↦ X i ω)
        (gaussianReal 0 Var[X 0; μ].toNNReal)) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.2 fun i ↦
      (hident i).symm.ae_snd (p := (· = c)) (measurableSet_singleton c) hc] with ω hω
    refine tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
    simp only [hω, bootstrapLaw_mean_const hn, hv, Real.toNNReal_zero, gaussianReal_zero_var,
      kolmogorovDist_self]
  by_cases h0 : ∀ᵐ ω ∂μ, X 0 ω = 0
  · exact hconst 0 h0 (by rw [variance_congr h0]; exact variance_zero μ)
  have := MemLp.isProbabilityMeasure_of_indepFun (X 0) (X 1) two_ne_zero ENNReal.ofNat_ne_top hX h0
    (hind zero_ne_one)
  by_cases hv : Var[X 0; μ] = 0
  · exact hconst _ (ae_eq_integral_of_variance_eq_zero hX hv) hv
  filter_upwards [tendsto_finiteMean_ae X (hX.integrable one_le_two) hind hident,
    tendsto_finiteMean_ae (fun i ω ↦ X i ω ^ 2) hX.integrable_sq
      (fun i j hij ↦ (hind hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2))
      fun i ↦ (hident i).comp (measurable_id.pow_const 2)] with ω h₁ h₂
  have hsub := variance_eq_sub hX
  rw [hsub] at hv ⊢
  exact tendsto_kolmogorovDist_bootstrapLaw_mean (x := fun i ↦ X i ω) h₁ h₂ (sub_ne_zero.1 hv)

/-- **Consistency of the bootstrap of the mean for i.i.d. data.** Let `X 0, X 1, …` be independent
real random variables with common law `P` of finite second moment, and let `Lₙ` be the bootstrap law
of `√n (mean y - mean x)` at the sample `X 0, …, X (n - 1)`. Then almost surely `Lₙ` converges to
`N(0, Var P)` in the Kolmogorov distance, and almost surely the Kolmogorov distance of `Lₙ` to the
law of `√n (Mₙ - m)` tends to `0`, where `Mₙ` is the mean of `X 0, …, X (n - 1)` and `m` is the mean
of `P`. Both statements include the case `Var P = 0`, where the limit is the Dirac mass at `0`. -/
theorem tendsto_kolmogorovDist_bootstrap_mean (μ : Measure Ω) (P : Measure ℝ) (X : ℕ → Ω → ℝ)
    (hiid : IsIndependentIdenticallyDistributed μ X P) (h2 : MemLp id 2 P) :
    let L := fun (n : ℕ) (ω : Ω) ↦ bootstrapLaw n n
      (fun x y ↦ √n * (finiteMean ℝ y - finiteMean ℝ x)) (fun i : Fin n ↦ X i ω)
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ kolmogorovDist (L n ω) (gaussianReal 0 Var[id; P].toNNReal))
      atTop (𝓝 0)) ∧
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ kolmogorovDist (L n ω)
      (μ.map fun ω' ↦ √n * (finiteMean ℝ (fun i : Fin n ↦ X i ω') - ∫ x, x ∂P))) atTop
      (𝓝 0) := by
  intro L
  have hlaw := hiid.hasLaw 0
  have hX : MemLp (X 0) 2 μ := hlaw.memLp h2
  rw [← hlaw.variance_eq, ← hlaw.integral_eq]
  have hL := ae_tendsto_kolmogorovDist_bootstrapLaw_mean hX (fun _ _ ↦ hiid.indepFun)
    (hiid.identDistrib · 0)
  refine ⟨hL, hL.mono fun ω hω ↦ ?_⟩
  -- Both laws approach the same Gaussian law.
  have hclt := tendsto_kolmogorovDist_sqrt_mul_finiteMean_sub hX hiid.iIndepFun
    (hiid.identDistrib · 0)
  simp only [kolmogorovDist_comm _ (gaussianReal _ _)] at hclt
  have hsum := hω.add hclt
  rw [add_zero] at hsum
  exact squeeze_zero (fun _ ↦ kolmogorovDist_nonneg _ _) (fun _ ↦ kolmogorovDist_triangle _ _ _)
    hsum

end AlmostSure

end TauCeti
