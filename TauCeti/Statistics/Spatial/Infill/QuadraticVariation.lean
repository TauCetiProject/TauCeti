/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Probability.RandomField.Stationary
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Calculus.Deriv.QuadraticRemainder
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Moments.Variance

/-!
# The quadratic variation of a stationary process on `[0, 1]`

For a process `Z` indexed by `ℝ`, half its quadratic variation on the mesh `j / n` of `[0, 1]` is
`U_n = ½ ∑_{j < n} (Z ((j + 1) / n) - Z (j / n))²` (`TauCeti.halfQuadraticVariation`). For a
stationary process with covariance `K(t) = C - D |t| + o(|t|)`, `U_n` estimates the slope `D`
of the covariance at the origin from one path observed on `[0, 1]`. This is the basic statistic
that separates Gaussian laws with different slopes `D` under infill sampling, which is why such
slopes are microergodic.

## Main results

* `TauCeti.integrable_halfQuadraticVariation`, `TauCeti.memLp_two_halfQuadraticVariation`: `U_n`
  is integrable for an intrinsically stationary process and square integrable for a Gaussian
  process.
* `TauCeti.integral_halfQuadraticVariation`: for a second-order stationary process over a finite
  measure, `E U_n = n (K(0) - K(1 / n))`.
* `TauCeti.variance_halfQuadraticVariation`: for a stationary Gaussian process,
  `Var U_n = 2 n (K(0) - K(1/n))² + ∑_{j=1}^{n-1} (n - j) (2 K(j/n) - K((j+1)/n) - K((j-1)/n))²`.
* `TauCeti.isBigO_integral_halfQuadraticVariation_sub`: if the stationary covariance satisfies
  `K(t) = C - D |t| + o(|t|)` and has a continuous, bounded second derivative on `(0, 1]`, then
  `E U_n = D + O(1 / n)`.
* `TauCeti.halfQuadraticVariation_rates`: for a stationary Gaussian process under the same
  hypotheses, `E U_n = D + O(1 / n)` and `Var U_n = 2 D² / n + O(1 / n²)`.
* `ProbabilityTheory.IsGaussianProcess.tendsto_quadraticVariation_of_contDiffOn` gives
  mean-square convergence to `D` under the same hypotheses.

The convergence proof follows `tendsto_quadraticVariation` in
`MSSS/Geostatistics/Equivalence.lean` of B. Braams, `lean-MSSS`,
<https://github.com/bjbraams/lean-MSSS>, without assuming `D > 0`.

The rates rely on `TauCeti.exists_sq_bounds_of_isLittleO_of_contDiffOn` from
`TauCeti.Analysis.Calculus.Deriv.QuadraticRemainder`: under these hypotheses `K 0 = C`,
`K(t) = C - D t + O(t²)` on `[0, 1]`, and the second differences of `K` on `[0, 1]` with step `h`
are `O(h²)`.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer, 1999, §4.2,
  (4)–(5), p. 113, and Exercise 3, p. 126.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter Topology Asymptotics
open Set (Icc Ioc Ioo)

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ → Ω → ℝ}

/-- Half the **quadratic variation** of a process `Z` on the mesh `j / n` of `[0, 1]`:
`U_n = ½ ∑_{j < n} (Z ((j + 1) / n) - Z (j / n))²`. -/
noncomputable def halfQuadraticVariation (Z : ℝ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (1 / 2) * ∑ j ∈ range n, (Z (((j : ℝ) + 1) / n) ω - Z ((j : ℝ) / n) ω) ^ 2

omit [MeasurableSpace Ω] in
theorem halfQuadraticVariation_def (n : ℕ) (ω : Ω) : halfQuadraticVariation Z n ω =
    (1 / 2) * ∑ j ∈ range n, (Z (((j : ℝ) + 1) / n) ω - Z ((j : ℝ) / n) ω) ^ 2 :=
  (rfl)

omit [MeasurableSpace Ω] in
@[simp]
theorem halfQuadraticVariation_zero : halfQuadraticVariation Z 0 = 0 := by
  ext ω
  simp [halfQuadraticVariation_def]

/-- `U_n` is integrable for an intrinsically stationary process (which includes second-order
stationary processes over a finite measure). -/
theorem integrable_halfQuadraticVariation (hZ : IsIntrinsicallyStationary Z P) (n : ℕ) :
    Integrable (halfQuadraticVariation Z n) P := by
  exact ((integrable_finsetSum _ fun j _ ↦ (hZ.memLp_sub' _ _).integrable_sq).const_mul _).congr
    (ae_of_all _ fun ω ↦ (halfQuadraticVariation_def n ω).symm)

/-- For a Gaussian process, `U_n` is square integrable, since the increments of `Z` have finite
fourth moments. -/
theorem memLp_two_halfQuadraticVariation (hG : IsGaussianProcess Z P) (n : ℕ) :
    MemLp (halfQuadraticVariation Z n) 2 P := by
  exact ((memLp_finsetSum (range n) fun (j : ℕ) _ ↦
    (hG.hasGaussianLaw_fun_sub (s := ((j : ℝ) + 1) / n) (t := (j : ℝ) / n)).memLp_sq).const_mul
      _).ae_eq
    (ae_of_all _ fun ω ↦ (halfQuadraticVariation_def n ω).symm)

/-- **Mean of the quadratic variation**: for a second-order stationary process over a finite
measure, `E U_n = n (K(0) - K(1 / n))`, where `K` is the stationary covariance. Stein, §4.2,
p. 113. -/
theorem integral_halfQuadraticVariation [IsFiniteMeasure P] (hZ : IsSecondOrderStationary Z P)
    (n : ℕ) : P[halfQuadraticVariation Z n] =
      n * (stationaryCov Z P 0 - stationaryCov Z P (1 / n)) := by
  obtain ⟨hI, hγ⟩ := hZ.isIntrinsicallyStationary
  have hlag (j : ℕ) : ((j : ℝ) + 1) / n - j / n = 1 / n := by ring
  simp only [halfQuadraticVariation_def]
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hI.memLp_sub' _ _).integrable_sq]
  simp only [hI.integral_sq_sub, hlag, hγ, sum_const, card_range, nsmul_eq_mul]
  ring

/-- **Variance of the quadratic variation** (Stein's (5)): for a second-order stationary
Gaussian process with stationary covariance `K`,
`Var U_n = 2 n (K(0) - K(1/n))² + ∑_{j=1}^{n-1} (n - j) (2 K(j/n) - K((j+1)/n) - K((j-1)/n))²`.
Stein, §4.2, (5), p. 113. -/
theorem variance_halfQuadraticVariation (hG : IsGaussianProcess Z P)
    (hZ : IsSecondOrderStationary Z P) (n : ℕ) :
    Var[halfQuadraticVariation Z n; P] =
      2 * n * (stationaryCov Z P 0 - stationaryCov Z P (1 / n)) ^ 2 +
        ∑ j ∈ Ico 1 n, ((n : ℝ) - j) * (2 * stationaryCov Z P (j / n) -
          stationaryCov Z P ((j + 1) / n) - stationaryCov Z P ((j - 1) / n)) ^ 2 := by
  have := hG.isProbabilityMeasure
  set K := stationaryCov Z P
  have hKn : ∀ h, K (-h) = K h := hZ.stationaryCov_neg
  obtain ⟨hI, -⟩ := hZ.isIntrinsicallyStationary
  -- The increments `W j = Z ((j + 1) / n) - Z (j / n)` form a centred Gaussian process.
  set W : ℕ → Ω → ℝ := fun j ω ↦ Z (((j : ℝ) + 1) / n) ω - Z ((j : ℝ) / n) ω
  have hWG : IsGaussianProcess W P :=
    hG.sub_comp (fun j : ℕ ↦ ((j : ℝ) + 1) / n) fun j : ℕ ↦ (j : ℝ) / n
  have hW0 (j : ℕ) : P[W j] = 0 := hI.integral_sub_eq_zero' _ _
  -- Their covariances depend on the lag through the second difference `c` of `K`.
  set c : ℝ → ℝ := fun x ↦ 2 * K (x / n) - K ((x + 1) / n) - K ((x - 1) / n)
  have hcov (j k : ℕ) : cov[W j, W k; P] = c ((j : ℝ) - k) := by
    simp only [W, add_div _ (1 : ℝ), hZ.covariance_sub_sub, c, K]
    ring_nf
  have hc_neg (x : ℝ) : c (-x) ^ 2 = c x ^ 2 := by
    have e1 : -x / n = -(x / n) := by ring
    have e2 : (-x + 1) / n = -((x - 1) / n) := by ring
    have e3 : (-x - 1) / n = -((x + 1) / n) := by ring
    simp only [c]
    rw [e1, e2, e3, hKn, hKn, hKn]
    ring
  have hc0 : c 0 = 2 * (K 0 - K (1 / n)) := by
    simp only [c, zero_div, zero_add, zero_sub, neg_div, hKn]
    ring
  -- Isserlis' theorem gives `Var U_n = (1 / 2) ∑_{j, k} cov(W k, W j)²`, a sum over lags `k - j`.
  have hfun : halfQuadraticVariation Z n =
      fun ω ↦ (1 / 2) * ∑ j ∈ range n, (W j ω - P[W j]) ^ 2 := by
    ext ω
    simp only [hW0, sub_zero, halfQuadraticVariation_def, W]
  have hvar : Var[halfQuadraticVariation Z n; P] =
      (1 / 2) * ∑ j ∈ range n, ∑ k ∈ range n, (fun m : ℤ ↦ c m ^ 2) ((k : ℤ) - j) := by
    rw [hfun, variance_const_mul, hWG.variance_sum_sub_sq, sum_comm]
    push_cast [hcov]
    ring
  have hpair (l : ℕ) (hl : l ∈ Ico 1 n) : (n - l) • ((fun m : ℤ ↦ c m ^ 2) l +
      (fun m : ℤ ↦ c m ^ 2) (-l)) = 2 * (((n : ℝ) - l) * c l ^ 2) := by
    push_cast [nsmul_eq_mul, Nat.cast_sub (mem_Ico.1 hl).2.le, hc_neg]
    ring
  rw [hvar, sum_range_sum_range_int_sub_eq (fun m : ℤ ↦ c m ^ 2) n, sum_congr rfl hpair, ← mul_sum,
    nsmul_eq_mul]
  push_cast
  rw [hc0]
  ring

/-- If `|K(t) - (C - D t)| ≤ A t²` on `[0, 1]`, then `|K(1/n) - (C - D/n)| ≤ A / n²`. -/
private theorem abs_one_div_sub_le_div_sq {K : ℝ → ℝ} {C D A : ℝ}
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, |K t - (C - D * t)| ≤ A * t ^ 2) {n : ℕ} (hn : 1 ≤ n) :
    |K (1 / n) - (C - D * (1 / n))| ≤ A / n ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := h1 (1 / n) ⟨by positivity, by rw [div_le_one hn0]; exact_mod_cast hn⟩
  exact h.trans_eq (by ring)

/-- **Rate of the mean of the quadratic variation**: for a second-order stationary process over a
finite measure whose stationary covariance is `K(t) = C - D |t| + o(|t|)` with a bounded second
derivative on `(0, 1]`, `E U_n = D + O(1 / n)`. Stein, p. 113. -/
theorem isBigO_integral_halfQuadraticVariation_sub [IsFiniteMeasure P]
    (hZ : IsSecondOrderStationary Z P) {C D : ℝ}
    (hK : (fun t ↦ stationaryCov Z P t - (C - D * |t|)) =o[𝓝 0] fun t ↦ t)
    (hK2 : ContDiffOn ℝ 2 (stationaryCov Z P) (Ioc 0 1))
    (hK2b : ∃ M, ∀ t ∈ Ioc (0 : ℝ) 1,
      |iteratedDerivWithin 2 (stationaryCov Z P) (Ioc 0 1) t| ≤ M) :
    (fun n : ℕ ↦ P[halfQuadraticVariation Z n] - D) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  obtain ⟨hC, A, h1, -⟩ := exists_sq_bounds_of_isLittleO_of_contDiffOn hK hK2 hK2b
  refine IsBigO.of_bound A (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have heq : (n : ℝ) * (stationaryCov Z P 0 - stationaryCov Z P (1 / n)) - D =
      -(n * (stationaryCov Z P (1 / n) - (C - D * (1 / n)))) := by
    rw [hC]
    field_simp
    ring
  rw [integral_halfQuadraticVariation hZ, heq]
  simp only [norm_neg, norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hn0]
  calc (n : ℝ) * |stationaryCov Z P (1 / n) - (C - D * (1 / n))| ≤ n * (A / n ^ 2) := by
        gcongr
        exact abs_one_div_sub_le_div_sq h1 hn
    _ = A * (n : ℝ)⁻¹ := by
      field_simp

/-- If the second differences of `K` on `[0, 1]` with step `h` are at most `A h²`, the sum over
lags `j ≥ 1` in the variance of the quadratic variation lies in `[0, A² / n²]`. -/
private theorem sum_Ico_mul_sq_le {K : ℝ → ℝ} {A : ℝ}
    (h2 : ∀ x h, 0 ≤ h → 0 ≤ x - h → x + h ≤ 1 → |K (x + h) - 2 * K x + K (x - h)| ≤ A * h ^ 2)
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ ∑ j ∈ Ico 1 n, ((n : ℝ) - j) * (2 * K (j / n) - K ((j + 1) / n) - K ((j - 1) / n)) ^ 2 ∧
      ∑ j ∈ Ico 1 n, ((n : ℝ) - j) * (2 * K (j / n) - K ((j + 1) / n) - K ((j - 1) / n)) ^ 2 ≤
        A ^ 2 / n ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hterm (j : ℕ) (hj : j ∈ Ico 1 n) :
      0 ≤ ((n : ℝ) - j) * (2 * K (j / n) - K ((j + 1) / n) - K ((j - 1) / n)) ^ 2 ∧
        ((n : ℝ) - j) * (2 * K (j / n) - K ((j + 1) / n) - K ((j - 1) / n)) ^ 2 ≤
          A ^ 2 / n ^ 3 := by
    obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.1 hj
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hjn' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
    have hd := h2 (j / n) (1 / n) (by positivity)
      (by rw [← sub_div]; exact div_nonneg (by linarith) hn0.le)
      (by rw [← add_div, div_le_one hn0]; exact hjn')
    rw [← add_div, ← sub_div] at hd
    replace hd := hd.trans_eq (by ring : A * (1 / (n : ℝ)) ^ 2 = A / n ^ 2)
    have hsq : (2 * K (j / n) - K ((j + 1) / n) - K ((j - 1) / n)) ^ 2 ≤ (A / n ^ 2) ^ 2 := by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [show 2 * K (j / n) - K ((j + 1) / n) - K ((j - 1) / n) =
        -(K ((j + 1) / n) - 2 * K (j / n) + K ((j - 1) / n)) by ring, abs_neg]
      exact hd
    have hnj : 0 ≤ (n : ℝ) - j := by linarith
    refine ⟨by positivity, ?_⟩
    calc _ ≤ (n : ℝ) * (A / n ^ 2) ^ 2 := by
          gcongr
          linarith
      _ = A ^ 2 / n ^ 3 := by
        field_simp
  refine ⟨sum_nonneg fun j hj ↦ (hterm j hj).1, ?_⟩
  calc _ ≤ ∑ _j ∈ Ico 1 n, A ^ 2 / (n : ℝ) ^ 3 := sum_le_sum fun j hj ↦ (hterm j hj).2
    _ = (n - 1 : ℝ) * (A ^ 2 / n ^ 3) := by
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
    _ ≤ n * (A ^ 2 / n ^ 3) := by
      gcongr
      linarith
    _ = A ^ 2 / n ^ 2 := by
      field_simp

/-- **Rates of the quadratic variation**: for a stationary Gaussian process whose stationary
covariance is `K(t) = C - D |t| + o(|t|)` with a bounded second derivative on `(0, 1]`,
`E U_n = D + O(1 / n)` and `Var U_n = 2 D² / n + O(1 / n²)`. Stein, §4.2, p. 113, and
Exercise 3, p. 126. -/
theorem halfQuadraticVariation_rates (hG : IsGaussianProcess Z P)
    (hZ : IsSecondOrderStationary Z P) {C D : ℝ}
    (hK : (fun t ↦ stationaryCov Z P t - (C - D * |t|)) =o[𝓝 0] fun t ↦ t)
    (hK2 : ContDiffOn ℝ 2 (stationaryCov Z P) (Ioc 0 1))
    (hK2b : ∃ M, ∀ t ∈ Ioc (0 : ℝ) 1,
      |iteratedDerivWithin 2 (stationaryCov Z P) (Ioc 0 1) t| ≤ M) :
    (fun n : ℕ ↦ P[halfQuadraticVariation Z n] - D) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) ∧
      (fun n : ℕ ↦ Var[halfQuadraticVariation Z n; P] - 2 * D ^ 2 / n) =O[atTop]
        (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
  have := hG.isProbabilityMeasure
  refine ⟨isBigO_integral_halfQuadraticVariation_sub hZ hK hK2 hK2b, ?_⟩
  obtain ⟨hC, A, h1, h2⟩ := exists_sq_bounds_of_isLittleO_of_contDiffOn hK hK2 hK2b
  set K := stationaryCov Z P
  refine IsBigO.of_bound (4 * |D| * A + 3 * A ^ 2) (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- The sum over lags `j ≥ 1` lies in `[0, A² / n²]`.
  set S := ∑ j ∈ Ico 1 n, ((n : ℝ) - j) * (2 * K (j / n) - K ((j + 1) / n) - K ((j - 1) / n)) ^ 2
  obtain ⟨hS0, hS⟩ := sum_Ico_mul_sq_le h2 hn
  -- The diagonal term is `2 n (D / n - a)²` with `|a| ≤ A / n²`.
  set a := K (1 / n) - (C - D * (1 / n))
  have hab : |a| ≤ A / n ^ 2 := abs_one_div_sub_le_div_sq h1 hn
  have ha2 : a ^ 2 ≤ (A / n ^ 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hab 2
  have hexp : 2 * n * (K 0 - K (1 / n)) ^ 2 + S - 2 * D ^ 2 / n =
      -(4 * D * a) + 2 * n * a ^ 2 + S := by
    have hK1 : K (1 / n) = C - D * (1 / n) + a := by simp only [a]; ring
    rw [hC, hK1]
    field_simp
    ring
  rw [variance_halfQuadraticVariation hG hZ, hexp]
  simp only [Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < n ^ 2)]
  have h4 : |-(4 * D * a)| ≤ 4 * |D| * (A / n ^ 2) := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    gcongr
  have h5 : 2 * n * a ^ 2 ≤ 2 * A ^ 2 / n ^ 2 := by
    calc 2 * n * a ^ 2 ≤ 2 * n * (A / n ^ 2) ^ 2 := by gcongr
      _ = 2 * A ^ 2 / n ^ 2 / n := by field_simp
      _ ≤ 2 * A ^ 2 / n ^ 2 := div_le_self (by positivity) hn1
  have h6 : 0 ≤ 2 * n * a ^ 2 := by positivity
  calc |-(4 * D * a) + 2 * n * a ^ 2 + S| ≤ |-(4 * D * a)| + |2 * n * a ^ 2| + |S| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ = |-(4 * D * a)| + 2 * n * a ^ 2 + S := by rw [abs_of_nonneg h6, abs_of_nonneg hS0]
    _ ≤ 4 * |D| * (A / n ^ 2) + 2 * A ^ 2 / n ^ 2 + A ^ 2 / n ^ 2 := by linarith
    _ = (4 * |D| * A + 3 * A ^ 2) * ((n : ℝ) ^ 2)⁻¹ := by
      field_simp
      ring

/-- **Mean-square convergence of the quadratic variation** for
a second-order stationary Gaussian process whose stationary covariance is
`K(t) = C - D |t| + o(|t|)` near `0` and has a continuous, bounded second derivative on `(0, 1]`,
`E (U_n - D)² → 0`. -/
theorem _root_.ProbabilityTheory.IsGaussianProcess.tendsto_quadraticVariation_of_contDiffOn
    (hG : IsGaussianProcess Z P)
    (hZ : IsSecondOrderStationary Z P) {C D : ℝ}
    (hK : (fun t ↦ stationaryCov Z P t - (C - D * |t|)) =o[𝓝 0] fun t ↦ t)
    (hK2 : ContDiffOn ℝ 2 (stationaryCov Z P) (Ioc 0 1))
    (hK2b : ∃ M, ∀ t ∈ Ioc (0 : ℝ) 1,
      |iteratedDerivWithin 2 (stationaryCov Z P) (Ioc 0 1) t| ≤ M) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (halfQuadraticVariation Z n ω - D) ^ 2 ∂P) atTop (𝓝 0) := by
  have := hG.isProbabilityMeasure
  obtain ⟨hE, hV⟩ := halfQuadraticVariation_rates hG hZ hK hK2 hK2b
  have hE0 := hE.trans_tendsto tendsto_inv_atTop_nhds_zero_nat
  have hV0 : Tendsto (fun n : ℕ ↦ Var[halfQuadraticVariation Z n; P]) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp
        tendsto_natCast_atTop_atTop)
    have h := (hV.trans_tendsto h2).add (tendsto_const_div_atTop_nhds_zero_nat (2 * D ^ 2))
    rw [add_zero] at h
    exact h.congr fun n ↦ sub_add_cancel _ _
  have h := hV0.add (hE0.pow 2)
  rw [zero_pow two_ne_zero, add_zero] at h
  -- The mean square deviation from `D` is the variance plus the squared bias.
  exact h.congr fun n ↦
    (integral_sub_sq_eq_variance_add (memLp_two_halfQuadraticVariation hG n) D).symm

end TauCeti
