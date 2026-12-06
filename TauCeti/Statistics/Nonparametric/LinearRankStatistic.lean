/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Data.Fin.Tuple.Rank
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Probability.Distributions.OrderStatistic.Ranks

/-!
# Linear rank statistics and exact scores

For coefficients `c : Fin N → ℝ` and scores `a : ℕ → ℝ`, the linear rank statistic of a sample
`x : Fin N → ℝ` is `T = ∑ᵢ c i · a (rank x i)`. Under an i.i.d. sample from a probability law with
null singletons the rank vector is a uniform random permutation of `1, …, N`, so the moments of `T`
are finite averages: with `cbar = N⁻¹ ∑ᵢ c i` and `abar = N⁻¹ ∑_{k = 1}^N a k` the averages,

`E T = N cbar abar`,  `Var T = (N - 1)⁻¹ ∑ᵢ (c i - cbar)² ∑_{k = 1}^N (a k - abar)²`.

The mean uses that each rank is uniform on `{1, …, N}`, the variance that the ranks of two distinct
observations are uniform on the ordered pairs of distinct values (both in
`TauCeti.Probability.Distributions.OrderStatistic.Ranks`).

For a score-generating function `φ`, the exact score `exactScore φ N i` is the integral of `φ`
against the beta density of `Beta(i, N - i + 1)`, the law of the `i`-th order statistic of `N`
uniform observations; the exact scores sum to `N ∫₀¹ φ`, because the `N` beta densities sum to `N`.

## Main definitions

* `TauCeti.linearRankStatistic`: the linear rank statistic `∑ᵢ c i · a (rank x i)`.
* `TauCeti.exactScore`: the exact score
  `∫₀¹ φ u · N! / ((i - 1)! (N - i)!) u^(i - 1) (1 - u)^(N - i) du`.

## Main results

* `MeasureTheory.Measure.integral_linearRankStatistic`: the mean of a linear rank statistic.
* `MeasureTheory.Measure.variance_linearRankStatistic`: its variance.
* `TauCeti.sum_exactScore`: the exact scores sum to `N ∫₀¹ φ`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Lemma 13.1(vi),
  p. 174, and (13.3), p. 175.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset

namespace TauCeti

variable {N : ℕ}

/-- The **linear rank statistic** `∑ᵢ c i · a (rank x i)` of a sample `x`, for coefficients `c`
and scores `a`. -/
def linearRankStatistic (c : Fin N → ℝ) (a : ℕ → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ i, c i * a (rank x i)

theorem linearRankStatistic_def (c : Fin N → ℝ) (a : ℕ → ℝ) (x : Fin N → ℝ) :
    linearRankStatistic c a x = ∑ i, c i * a (rank x i) := (rfl)

/-- The **exact score** `E φ(U_{N(i)})`: the integral of `φ` against the density
`N! / ((i - 1)! (N - i)!) uⁱ⁻¹ (1 - u)ᴺ⁻ⁱ` of the beta law `Beta(i, N - i + 1)` of the `i`-th
order statistic of `N` uniform observations on `(0, 1)`, for `1 ≤ i ≤ N`. -/
def exactScore (φ : ℝ → ℝ) (N i : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, φ u * ((N.factorial : ℝ) / ((i - 1).factorial * (N - i).factorial)) *
    u ^ (i - 1) * (1 - u) ^ (N - i)

theorem exactScore_def (φ : ℝ → ℝ) (N i : ℕ) :
    exactScore φ N i = ∫ u in (0 : ℝ)..1,
      φ u * ((N.factorial : ℝ) / ((i - 1).factorial * (N - i).factorial)) *
        u ^ (i - 1) * (1 - u) ^ (N - i) := (rfl)

/-- The densities of `Beta(i, N - i + 1)`, `i = 1, …, N`, sum to `N` at every point. -/
private theorem sum_beta_density (N : ℕ) (u : ℝ) :
    ∑ i ∈ Icc 1 N, (N.factorial : ℝ) / ((i - 1).factorial * (N - i).factorial) * u ^ (i - 1) *
      (1 - u) ^ (N - i) = N := by
  rcases N with _ | n
  · simp
  have hb := add_pow u (1 - u) n
  rw [add_sub_cancel, one_pow] at hb
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, add_tsub_cancel_right]
  calc ∑ k ∈ range (n + 1), ((n + 1).factorial : ℝ) / ((1 + k - 1).factorial *
        (n + 1 - (1 + k)).factorial) * u ^ (1 + k - 1) * (1 - u) ^ (n + 1 - (1 + k))
      = ∑ k ∈ range (n + 1), ((n + 1 : ℕ) : ℝ) * (u ^ k * (1 - u) ^ (n - k) * n.choose k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
        rw [show 1 + k - 1 = k by omega, show n + 1 - (1 + k) = n - k by omega,
          Nat.cast_choose ℝ hk', Nat.factorial_succ]
        push_cast
        field_simp
    _ = ((n + 1 : ℕ) : ℝ) := by rw [← mul_sum, ← hb, mul_one]

/-- **The exact scores sum to `N ∫₀¹ φ`**: for `φ` integrable on `[0, 1]`,
`∑_{i = 1}^N exactScore φ N i = N ∫₀¹ φ`, since the beta densities of the `N` uniform order
statistics sum to `N`. -/
theorem sum_exactScore {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume 0 1) (N : ℕ) :
    ∑ i ∈ Icc 1 N, exactScore φ N i = N * ∫ u in (0 : ℝ)..1, φ u := by
  simp only [exactScore_def]
  rw [← intervalIntegral.integral_finsetSum fun i _ ↦
    ((hφ.mul_const _).mul_continuousOn (by fun_prop)).mul_continuousOn (by fun_prop),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [← sum_beta_density N u, sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The statistic minus its mean is almost surely `∑ᵢ (c i - cbar) (a (rank x i) - abar)`, with
`cbar` and `abar` the averages of `c` and of `a 1, …, a N`. -/
private theorem linearRankStatistic_sub_ae_eq (P : MeasureTheory.Measure ℝ) [SigmaFinite P]
    [NullSingletonClass P] (c : Fin N → ℝ) (a : ℕ → ℝ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin N ↦ P),
      linearRankStatistic c a x - (∑ i, c i) * (N : ℝ)⁻¹ * ∑ k ∈ range N, a (k + 1) =
        ∑ i, (c i - (N : ℝ)⁻¹ * ∑ j, c j) *
          (a (rank x i) - (N : ℝ)⁻¹ * ∑ l ∈ range N, a (l + 1)) := by
  filter_upwards [P.ae_sum_rank_eq a] with x hx
  rcases eq_or_ne N 0 with rfl | hN
  · simp [linearRankStatistic_def]
  simp only [linearRankStatistic_def, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, hx,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The second moment of `∑ᵢ d i · b (rank x i)` is the quadratic form of `d` in the matrix of
moments `∫ b (rank x i) b (rank x j)`. -/
private theorem integral_sum_mul_rank_sq (P : MeasureTheory.Measure ℝ) [IsFiniteMeasure P]
    (d : Fin N → ℝ) (b : ℕ → ℝ) :
    ∫ x, (∑ i, d i * b (rank x i)) ^ 2 ∂(Measure.pi fun _ : Fin N ↦ P) =
      ∑ i, ∑ j, d i * d j * ∫ x, b (rank x i) * b (rank x j) ∂(Measure.pi fun _ : Fin N ↦ P) := by
  simp only [sq, sum_mul_sum]
  rw [integral_finsetSum _ fun i _ ↦
    integrable_comp_ranks _ fun s ↦ ∑ j, d i * b (s i) * (d j * b (s j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦
    integrable_comp_ranks _ fun s ↦ d i * b (s i) * (d j * b (s j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

/-- For centred scores `b`, with `∑_{k < N} b (k + 1) = 0`, the moment matrix of the ranks is
`(N - 1) ∫ b (rank x i) b (rank x j) = (N δᵢⱼ - 1) N⁻¹ ∑_{k < N} b (k + 1)²`. -/
private theorem sub_one_mul_integral_rank_mul_rank (P : MeasureTheory.Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] {b : ℕ → ℝ}
    (hb : ∑ k ∈ range N, b (k + 1) = 0) (i j : Fin N) :
    ((N : ℝ) - 1) * ∫ x, b (rank x i) * b (rank x j) ∂(Measure.pi fun _ : Fin N ↦ P) =
      ((if i = j then (N : ℝ) else 0) - 1) * ((N : ℝ)⁻¹ * ∑ k ∈ range N, b (k + 1) ^ 2) := by
  by_cases hij : i = j
  · subst hij
    have h : ∫ x, b (rank x i) ^ 2 ∂(Measure.pi fun _ : Fin N ↦ P) =
        (N : ℝ)⁻¹ * ∑ k ∈ range N, b (k + 1) ^ 2 :=
      P.integral_rank_apply (fun k ↦ b k ^ 2) i
    rw [ite_eq_left rfl, ← h]
    simp only [sq]
  · rw [ite_eq_right hij, P.integral_rank_mul_rank_of_ne b b hij, hb]
    simp only [sq]
    ring

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

variable {N : ℕ}

/-- **The mean of a linear rank statistic** (van der Vaart, Lemma 13.1(vi)): for an i.i.d. sample
of size `N` from a probability law with null singletons,
`E T = (∑ᵢ c i) N⁻¹ ∑_{k = 1}^N a k = N cbar abar`, with `cbar` and `abar` the averages of `c`
and of `a 1, …, a N`. -/
theorem integral_linearRankStatistic (P : Measure ℝ) [IsProbabilityMeasure P]
    [NullSingletonClass P] (c : Fin N → ℝ) (a : ℕ → ℝ) :
    ∫ x, linearRankStatistic c a x ∂(Measure.pi fun _ ↦ P) =
      (∑ i, c i) * (N : ℝ)⁻¹ * ∑ k ∈ range N, a (k + 1) := by
  simp only [linearRankStatistic_def]
  rw [integral_finsetSum _ fun i _ ↦
    (integrable_comp_ranks _ fun s ↦ a (s i)).const_mul (c i)]
  simp only [integral_const_mul, P.integral_rank_apply, sum_mul, mul_assoc]

/-- **The variance of a linear rank statistic** (van der Vaart, Lemma 13.1(vi)): for an i.i.d.
sample of size `N` from a probability law with null singletons,
`Var T = (N - 1)⁻¹ ∑ᵢ (c i - cbar)² ∑_{k = 1}^N (a k - abar)²`, with `cbar` and `abar` the
averages of `c` and of `a 1, …, a N`. For `N ≤ 1` both sides are `0`. -/
theorem variance_linearRankStatistic (P : Measure ℝ) [IsProbabilityMeasure P]
    [NullSingletonClass P] (c : Fin N → ℝ) (a : ℕ → ℝ) :
    Var[linearRankStatistic c a; Measure.pi fun _ ↦ P] =
      ((N : ℝ) - 1)⁻¹ * (∑ i, (c i - (N : ℝ)⁻¹ * ∑ j, c j) ^ 2) *
        ∑ k ∈ range N, (a (k + 1) - (N : ℝ)⁻¹ * ∑ l ∈ range N, a (l + 1)) ^ 2 := by
  set c' : Fin N → ℝ := fun i ↦ c i - (N : ℝ)⁻¹ * ∑ j, c j with hc'
  set a' : ℕ → ℝ := fun k ↦ a k - (N : ℝ)⁻¹ * ∑ l ∈ range N, a (l + 1) with ha'
  set S := ∑ k ∈ range N, a' (k + 1) ^ 2
  set M : Fin N → Fin N → ℝ := fun i j ↦ ∫ x, a' (rank x i) * a' (rank x j) ∂(Measure.pi fun _ ↦ P)
  have hT : AEMeasurable (linearRankStatistic c a) (Measure.pi fun _ ↦ P) := by
    simp only [funext (linearRankStatistic_def c a)]
    exact ((measurable_of_countable fun s : Fin N → ℕ ↦ ∑ i, c i * a (s i)).comp
      measurable_ranks).aemeasurable
  -- The variance is the quadratic form of `c'` in the matrix `M` of rank moments.
  rw [variance_eq_integral hT, P.integral_linearRankStatistic,
    integral_congr_ae ((linearRankStatistic_sub_ae_eq P c a).mono fun x hx ↦ by rw [hx]),
    integral_sum_mul_rank_sq P c' a']
  rcases eq_or_ne N 0 with rfl | hN₀
  · simp
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN₀
  have hc0 : ∑ i, c' i = 0 := by
    simp only [hc', sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  by_cases h1 : (N : ℝ) - 1 = 0
  · -- For `N = 1` the centred coefficient `c' 0` vanishes.
    obtain rfl : N = 1 := by exact_mod_cast sub_eq_zero.1 h1
    simp [hc']
  -- The centred scores `a'` sum to `0`, which fixes the off-diagonal moments.
  have hM (i j : Fin N) :
      ((N : ℝ) - 1) * M i j = ((if i = j then (N : ℝ) else 0) - 1) * ((N : ℝ)⁻¹ * S) := by
    refine sub_one_mul_integral_rank_mul_rank P ?_ i j
    simp only [ha', sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
    ring
  have hrow (i : Fin N) : ∑ j, c' i * c' j * ((if i = j then (N : ℝ) else 0) - 1) =
      N * c' i ^ 2 - c' i * ∑ j, c' j := by
    simp only [mul_sub, mul_one, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ,
      ite_true, mul_sum]
    ring
  rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ h1]
  calc ((N : ℝ) - 1) * ∑ i, ∑ j, c' i * c' j * M i j
      = ∑ i, ∑ j, c' i * c' j * (((N : ℝ) - 1) * M i j) := by
        simp only [mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (N : ℝ)⁻¹ * S * ∑ i, ∑ j, c' i * c' j * ((if i = j then (N : ℝ) else 0) - 1) := by
        simp only [hM, mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ i, c' i ^ 2) * S := by
        simp only [hrow, hc0, mul_zero, sub_zero, ← mul_sum]
        field_simp

end MeasureTheory.Measure
