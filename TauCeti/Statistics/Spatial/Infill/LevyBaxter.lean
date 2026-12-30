/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Spatial.Infill.QuadraticVariation
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Moments.Variance
import TauCeti.Probability.Moments.Variance.Average

/-!
# Lévy–Baxter convergence of the quadratic variation

Let `Z` be a stationary Gaussian process on `ℝ` whose covariance satisfies
`K(t) = C - D |t| + o(|t|)` at `0`. Half its quadratic variation on the mesh `j / n` of `[0, 1]`,
`U_n = ½ ∑_{j < n} (Z ((j + 1) / n) - Z (j / n))²`, converges to `D` in `L²`. The expansion of `K`
at `0` is the only assumption on `K`: away from `0` it need not be differentiable, and in contrast
to `ProbabilityTheory.IsGaussianProcess.tendsto_quadraticVariation_of_contDiffOn` there is no bound
on a second derivative and no rate.

## Implementation notes

The proof uses neither the spectral measure of the process nor bounds on the second differences of
`K` away from `0`. The mean is `E U_n = n (K(0) - K(1 / n)) → D`. The increments scaled by `√n`
have covariance `n (2 K(k / n) - K((k + 1) / n) - K((k - 1) / n))` at lag `k`, and the expansion at
`0` shows that this tends to `0` for every fixed `k ≥ 1`. By Isserlis' theorem the same holds for
their squares, and `U_n` is an average of `n` such squares, so `Var U_n → 0` by the weak law
`ProbabilityTheory.tendsto_variance_average_zero`. This law needs no information on lags `k` that
grow with `n`. The case `D = 0` is included, and no positivity assumption is made.

## Main results

* `TauCeti.tendsto_quadraticVariation`: `E (U_n - D)² → 0`.

The statement follows `tendsto_quadraticVariation` in `MSSS/Geostatistics/Equivalence.lean` of
B. Braams, `lean-MSSS`, <https://github.com/bjbraams/lean-MSSS>, which assumes `D > 0`.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer Series in
  Statistics, Springer, 1999, §4.2, Theorem 1, p. 114.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter Topology Asymptotics

namespace TauCeti

/-- If `K(t) = C - D |t| + o(|t|)` at `0`, then `n (K(x / n) - C) → -D |x|` for every real `x`. -/
private theorem tendsto_natCast_mul_sub {K : ℝ → ℝ} {C D : ℝ}
    (hK : (fun t ↦ K t - (C - D * |t|)) =o[𝓝 0] fun t ↦ t) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (K (x / n) - C)) atTop (𝓝 (-(D * |x|))) := by
  have h := hK.comp_tendsto (tendsto_const_div_atTop_nhds_zero_nat x)
  have h1 : (fun n : ℕ ↦ (n : ℝ) * (K (x / n) - (C - D * |x / n|))) =o[atTop]
      fun _ ↦ (1 : ℝ) := by
    refine ((isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul_isLittleO h).trans_isBigO ?_
    refine .of_bound |x| (eventually_ne_atTop 0 |>.mono fun n hn ↦ ?_)
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp [mul_div_cancel₀ _ hn']
  have h2 := ((isLittleO_one_iff ℝ).1 h1).sub_const (D * |x|)
  rw [zero_sub] at h2
  refine h2.congr' (eventually_ne_atTop 0 |>.mono fun n hn ↦ ?_)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [abs_div, Nat.abs_cast]
  field_simp
  ring

/-- If `K(t) = C - D |t| + o(|t|)` at `0`, then for every real `x` the second difference of `K` at
`x / n` with step `1 / n`, multiplied by `n`, tends to that of `-D |t|` at `x` with step `1`. -/
private theorem tendsto_natCast_mul_second_difference {K : ℝ → ℝ} {C D : ℝ}
    (hK : (fun t ↦ K t - (C - D * |t|)) =o[𝓝 0] fun t ↦ t) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * K (x / n) - K ((x + 1) / n) - K ((x - 1) / n)))
      atTop (𝓝 (D * (|x + 1| + |x - 1| - 2 * |x|))) := by
  have h := (((tendsto_natCast_mul_sub hK x).const_mul 2).sub
    (tendsto_natCast_mul_sub hK (x + 1))).sub (tendsto_natCast_mul_sub hK (x - 1))
  convert h using 2 <;> ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ → Ω → ℝ}

/-- If the stationary covariance is `K(t) = C - D |t| + o(|t|)` at `0`, the variance of the
quadratic variation of a stationary Gaussian process tends to `0`. -/
private theorem tendsto_variance_halfQuadraticVariation (hZ : IsGaussianProcess Z P)
    (hstat : IsSecondOrderStationary Z P) {C D : ℝ}
    (hK : (fun t ↦ stationaryCov Z P t - (C - D * |t|)) =o[𝓝 0] fun t ↦ t) :
    Tendsto (fun n : ℕ ↦ Var[halfQuadraticVariation Z n; P]) atTop (𝓝 0) := by
  have := hZ.isProbabilityMeasure
  set K := stationaryCov Z P
  obtain ⟨hI, -⟩ := hstat.isIntrinsicallyStationary
  -- The increments `W n j` and their covariances, which depend on the lag only.
  let W (n j : ℕ) (ω : Ω) : ℝ := Z (((j : ℝ) + 1) / n) ω - Z ((j : ℝ) / n) ω
  have hW (n : ℕ) : IsGaussianProcess (W n) P :=
    hZ.sub_comp (fun j : ℕ ↦ ((j : ℝ) + 1) / n) fun j : ℕ ↦ (j : ℝ) / n
  have hcov (n j k : ℕ) : cov[W n j, W n (j + k); P] =
      2 * K (k / n) - K ((k + 1) / n) - K ((k - 1) / n) := by
    rw [covariance_comm]
    simp only [W, add_div _ (1 : ℝ), hstat.covariance_sub_sub, K]
    push_cast
    ring_nf
  -- `U_n` is the average of the variables `X n j = (n / 2) (W n j)²`.
  let X (n j : ℕ) (ω : Ω) : ℝ := n / 2 * (W n j ω - P[W n j]) ^ 2
  have hX (n j : ℕ) : MemLp (X n j) 2 P :=
    ((hW n).hasGaussianLaw_eval j).memLp_sub_integral_sq.const_mul _
  have hcovX (n j k : ℕ) : cov[X n j, X n (j + k); P] =
      ((n : ℝ) * (2 * K (k / n) - K ((k + 1) / n) - K ((k - 1) / n))) ^ 2 / 2 := by
    rw [covariance_const_mul_left, covariance_const_mul_right,
      (hW n).hasGaussianLaw_prodMk.covariance_sub_sq_sub_sq, hcov]
    ring
  have hlag (k : ℕ) := ((tendsto_natCast_mul_second_difference hK k).pow 2).div_const 2
  have hlim := tendsto_variance_average_zero (P := P) tendsto_id (.of_forall fun n j _ ↦ hX n j)
    (((hlag 0).eventually_le_const (lt_add_one _)).mono fun n hn j _ ↦ by
      rw [← covariance_self (hX n j).aemeasurable]
      exact (hcovX n j 0).trans_le hn)
    fun k hk ε hε ↦ by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h0 : (D * (|(k : ℝ) + 1| + |(k : ℝ) - 1| - 2 * |(k : ℝ)|)) ^ 2 / 2 = 0 := by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        ring
      have h := hlag k
      rw [h0] at h
      filter_upwards [h.eventually_le_const hε] with n hn j _
      rw [hcovX, abs_of_nonneg (by positivity)]
      exact hn
  refine hlim.congr' (eventually_ne_atTop 0 |>.mono fun n hn ↦ ?_)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  congr 1
  ext ω
  simp only [halfQuadraticVariation_def, X, W, hI.integral_sub_eq_zero', sub_zero, ← mul_sum, id_eq]
  field_simp

/-- **Lévy–Baxter convergence.** For a stationary Gaussian process whose covariance satisfies
`K(t) = C - D |t| + o(|t|)` at `0`, half the quadratic variation on the mesh `j / n` of `[0, 1]`
converges to `D` in `L²`: `E (U_n - D)² → 0`. Stein, §4.2, Theorem 1, p. 114, for mean `0` and
`D > 0`. -/
theorem tendsto_quadraticVariation (hZ : IsGaussianProcess Z P)
    (hstat : IsSecondOrderStationary Z P) {C D : ℝ}
    (hK : (fun t ↦ stationaryCov Z P t - (C - D * |t|)) =o[𝓝 0] fun t ↦ t) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (halfQuadraticVariation Z n ω - D) ^ 2 ∂P) atTop (𝓝 0) := by
  have := hZ.isProbabilityMeasure
  have hE : Tendsto (fun n : ℕ ↦ P[halfQuadraticVariation Z n] - D) atTop (𝓝 0) := by
    have h := ((tendsto_natCast_mul_sub hK 0).sub (tendsto_natCast_mul_sub hK 1)).sub_const D
    convert h using 2 with n
    · rw [integral_halfQuadraticVariation hstat, zero_div]
      ring
    · simp
  have h := (tendsto_variance_halfQuadraticVariation hZ hstat hK).add (hE.pow 2)
  rw [zero_pow two_ne_zero, add_zero] at h
  -- The mean square deviation from `D` is the variance plus the squared bias.
  exact h.congr fun n ↦
    (integral_sub_sq_eq_variance_add (memLp_two_halfQuadraticVariation hZ n) D).symm

end TauCeti
