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
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# The quadratic variation of a stationary process on `[0, 1]`

For a process `Z` indexed by `ℝ`, half its quadratic variation on the mesh `j / n` of `[0, 1]` is
`U_n = ½ ∑_{j < n} (Z ((j + 1) / n) - Z (j / n))²` (`TauCeti.halfQuadraticVariation`). For a
stationary process with covariance `K(t) = C - D |t| + o(|t|)`, `U_n` estimates the slope `D`
of the covariance at the origin from one path observed on `[0, 1]`. This is the basic statistic
that separates Gaussian laws with different slopes `D` under infill sampling, which is why such
slopes are microergodic.

## Main results

* `TauCeti.integral_halfQuadraticVariation`: for a second-order stationary process over a finite
  measure, `E U_n = n (K(0) - K(1 / n))`.
* `TauCeti.variance_halfQuadraticVariation`: for a stationary Gaussian process,
  `Var U_n = 2 n (K(0) - K(1/n))² + ∑_{j=1}^{n-1} (n - j) (2 K(j/n) - K((j+1)/n) - K((j-1)/n))²`.
* `TauCeti.exists_sq_bounds_of_isLittleO_of_contDiffOn`: if `K(t) = C - D |t| + o(|t|)` and `K`
  has a bounded second derivative on `(0, 1]`, then `K(t) = C - D t + O(t²)` on `[0, 1]` and the
  second differences of `K` on `[0, 1]` with step `h` are `O(h²)`.
* `TauCeti.isBigO_integral_halfQuadraticVariation_sub`: under these hypotheses on the stationary
  covariance, `E U_n = D + O(1 / n)`.
* `TauCeti.halfQuadraticVariation_rates`: for a stationary Gaussian process under the same
  hypotheses, `E U_n = D + O(1 / n)` and `Var U_n = 2 D² / n + O(1 / n²)`.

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

/-- A double sum over `j, k < n` of an even function of `j - k`, grouped by the lag `|j - k|`. -/
private theorem sum_range_sum_range_sub {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (n : ℕ) :
    ∑ j ∈ range n, ∑ k ∈ range n, f ((j : ℝ) - k) =
      n * f 0 + 2 * ∑ l ∈ Ico 1 n, ((n : ℝ) - l) * f l := by
  have hT (n : ℕ) : ∑ k ∈ range n, f ((n : ℝ) - k) = ∑ l ∈ Ico 1 (n + 1), f l := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ', sum_Ico_succ_top (by omega), ← ih]
      push_cast
      simp only [add_sub_add_right_eq_sub, sub_zero]
  induction n with
  | zero => simp
  | succ n ih =>
    have hT' : ∑ j ∈ range n, f ((j : ℝ) - n) = ∑ l ∈ Ico 1 (n + 1), f l := by
      rw [← hT]
      exact sum_congr rfl fun j _ ↦ by rw [← hf, neg_sub]
    have hshift :
        ∑ l ∈ Ico 1 (n + 1), ((n : ℝ) - l) * f l = ∑ l ∈ Ico 1 n, ((n : ℝ) - l) * f l := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [sum_Ico_succ_top hn, sub_self, zero_mul, add_zero]
    have hsplit : ∑ l ∈ Ico 1 (n + 1), (((n + 1 : ℕ) : ℝ) - l) * f l =
        ∑ l ∈ Ico 1 (n + 1), ((n : ℝ) - l) * f l + ∑ l ∈ Ico 1 (n + 1), f l := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun l _ ↦ by push_cast; ring
    rw [sum_range_succ, sum_congr rfl fun j _ ↦ sum_range_succ _ _, sum_add_distrib, ih, hT',
      sum_range_succ, hT, hsplit, hshift, sub_self]
    push_cast
    ring

/-- The covariance of two increments `Z ((j + 1) / n) - Z (j / n)` and `Z ((k + 1) / n) - Z (k / n)`
of a second-order stationary process is a second difference of its stationary covariance. -/
private theorem covariance_sub_sub_eq [IsFiniteMeasure P] (hZ : IsSecondOrderStationary Z P)
    (n j k : ℕ) :
    cov[fun ω ↦ Z (((j : ℝ) + 1) / n) ω - Z ((j : ℝ) / n) ω,
      fun ω ↦ Z (((k : ℝ) + 1) / n) ω - Z ((k : ℝ) / n) ω; P] =
      2 * stationaryCov Z P (((j : ℝ) - k) / n) - stationaryCov Z P (((j : ℝ) - k + 1) / n) -
        stationaryCov Z P (((j : ℝ) - k - 1) / n) := by
  have hL := hZ.isSecondOrderField.memLp
  rw [covariance_fun_sub_fun_sub (hL _) (hL _) (hL _) (hL _), hZ.covariance_eq,
    hZ.covariance_eq, hZ.covariance_eq, hZ.covariance_eq]
  have e1 : ((j : ℝ) + 1) / n - ((k : ℝ) + 1) / n = ((j : ℝ) - k) / n := by ring
  have e2 : ((j : ℝ) + 1) / n - (k : ℝ) / n = ((j : ℝ) - k + 1) / n := by ring
  have e3 : (j : ℝ) / n - ((k : ℝ) + 1) / n = ((j : ℝ) - k - 1) / n := by ring
  have e4 : (j : ℝ) / n - (k : ℝ) / n = ((j : ℝ) - k) / n := by ring
  rw [e1, e2, e3, e4]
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
  have hWG : IsGaussianProcess W P := by
    classical
    exact hG.of_isGaussianProcess fun j ↦ ⟨{((j : ℝ) + 1) / n, (j : ℝ) / n},
      { toFun x := x ⟨((j : ℝ) + 1) / n, by simp⟩ - x ⟨(j : ℝ) / n, by simp⟩
        map_add' x y := by simp; abel
        map_smul' a x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
      by simp [W]⟩
  have hW0 (j : ℕ) : P[W j] = 0 := hI.integral_sub_eq_zero' _ _
  -- Their covariances depend on the lag through the second difference `c` of `K`.
  set c : ℝ → ℝ := fun x ↦ 2 * K (x / n) - K ((x + 1) / n) - K ((x - 1) / n)
  have hcov (j k : ℕ) : cov[W j, W k; P] = c ((j : ℝ) - k) :=
    covariance_sub_sub_eq hZ n j k
  have hc_neg (x : ℝ) : c (-x) ^ 2 = c x ^ 2 := by
    have e1 : -x / n = -(x / n) := by ring
    have e2 : (-x + 1) / n = -((x - 1) / n) := by ring
    have e3 : (-x - 1) / n = -((x + 1) / n) := by ring
    simp only [c]
    rw [e1, e2, e3, hKn, hKn, hKn]
    ring
  have hc0 : c 0 = 2 * (K 0 - K (1 / n)) := by
    have e : ((0 : ℝ) - 1) / n = -(1 / n) := by ring
    simp only [c, zero_div, zero_add]
    rw [e, hKn]
    ring
  -- Isserlis' theorem gives `Var U_n = (1 / 2) ∑_{j, k} cov(W j, W k)²`.
  have hfun : halfQuadraticVariation Z n =
      fun ω ↦ (1 / 2) * ∑ j ∈ range n, (W j ω - P[W j]) ^ 2 := by
    ext ω
    simp only [hW0, sub_zero, halfQuadraticVariation_def, W]
  have hvar : Var[halfQuadraticVariation Z n; P] =
      (1 / 2) * ∑ j ∈ range n, ∑ k ∈ range n, c ((j : ℝ) - k) ^ 2 := by
    rw [hfun, variance_const_mul, hWG.variance_sum_sub_sq]
    simp only [hcov]
    ring
  rw [hvar, sum_range_sum_range_sub (f := fun x ↦ c x ^ 2) hc_neg, hc0]
  ring

/-- If `K` is twice continuously differentiable on `(0, 1]` with second derivative bounded by `M`
there, then its second differences on `[0, 1]` with step `h` are at most `M h²`. -/
private theorem abs_add_sub_two_mul_add_le {K : ℝ → ℝ} {M : ℝ} (hc : ContinuousOn K (Icc 0 1))
    (hK2 : ContDiffOn ℝ 2 K (Ioc 0 1))
    (hM : ∀ t ∈ Ioc (0 : ℝ) 1, |iteratedDerivWithin 2 K (Ioc 0 1) t| ≤ M)
    {x h : ℝ} (hh : 0 ≤ h) (h0 : 0 ≤ x - h) (h1 : x + h ≤ 1) :
    |K (x + h) - 2 * K x + K (x - h)| ≤ M * h ^ 2 := by
  obtain ⟨hdiff, -, hK1⟩ := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).1
    (hK2.mono Set.Ioo_subset_Ioc_self)
  have hdd : DifferentiableOn ℝ (deriv K) (Ioo 0 1) := hK1.differentiableOn one_ne_zero
  rcases hh.eq_or_lt with rfl | hpos
  · ring_nf
    simp
  have hsub : Ioo (x - h) (x + h) ⊆ Ioo 0 1 := Set.Ioo_subset_Ioo h0 h1
  obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_add_sub_two_mul_eq hpos
    (hc.mono (Set.Icc_subset_Icc h0 h1))
    (fun y hy ↦ (hdiff.differentiableAt (isOpen_Ioo.mem_nhds (hsub hy))).hasDerivAt)
    (fun y hy ↦ (hdd.differentiableAt (isOpen_Ioo.mem_nhds (hsub hy))).hasDerivAt)
  -- At interior points the second derivative within `(0, 1]` is `deriv (deriv K)`.
  have h2 : iteratedDerivWithin 2 K (Ioc 0 1) ξ = deriv (deriv K) ξ := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      ← iteratedFDerivWithin_inter_open isOpen_Ioo (hsub hξ),
      Set.inter_eq_right.2 Set.Ioo_subset_Ioc_self, ← iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedDerivWithin_of_isOpen isOpen_Ioo (hsub hξ), iteratedDeriv_succ, iteratedDeriv_one]
  rw [show K (x + h) - 2 * K x + K (x - h) = K (x + h) + K (x - h) - 2 * K x by ring, heq,
    abs_mul, abs_of_nonneg (sq_nonneg h), ← h2, mul_comm]
  gcongr
  exact hM ξ (Set.Ioo_subset_Ioc_self (hsub hξ))

/-- If `φ s / s → 0` as `s → 0⁺` and `|φ (2 s) / (2 s) - φ s / s| ≤ M s` for `0 < s ≤ 1 / 2`, then
`|φ t| ≤ M t²` for `0 < t ≤ 1`: sum the increments of `φ s / s` over the points `t / 2 ^ k`. -/
private theorem abs_le_mul_sq_of_abs_div_sub_div_le {φ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hlim : Tendsto (fun s ↦ φ s / s) (𝓝[>] 0) (𝓝 0))
    (hstep : ∀ s, 0 < s → 2 * s ≤ 1 → |φ (2 * s) / (2 * s) - φ s / s| ≤ M * s)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : |φ t| ≤ M * t ^ 2 := by
  have hiter (k : ℕ) :
      |φ t / t - φ (t * (1 / 2) ^ k) / (t * (1 / 2) ^ k)| ≤ M * t * (1 - (1 / 2) ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs : 0 < t * (1 / 2) ^ (k + 1) := by positivity
      have h2s : 2 * (t * (1 / 2) ^ (k + 1)) = t * (1 / 2) ^ k := by
        rw [pow_succ]
        ring
      have hle : t * (1 / 2) ^ k ≤ 1 := by
        calc t * (1 / 2) ^ k ≤ 1 * 1 :=
              mul_le_mul ht1 (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) zero_le_one
          _ = 1 := one_mul 1
      have h := hstep _ hs (h2s ▸ hle)
      rw [h2s] at h
      calc _ ≤ |φ t / t - φ (t * (1 / 2) ^ k) / (t * (1 / 2) ^ k)| +
            |φ (t * (1 / 2) ^ k) / (t * (1 / 2) ^ k) -
              φ (t * (1 / 2) ^ (k + 1)) / (t * (1 / 2) ^ (k + 1))| := abs_sub_le _ _ _
        _ ≤ M * t * (1 - (1 / 2) ^ k) + M * (t * (1 / 2) ^ (k + 1)) := add_le_add ih h
        _ = M * t * (1 - (1 / 2) ^ (k + 1)) := by
          rw [pow_succ]
          ring
  have hu : Tendsto (fun k : ℕ ↦ t * (1 / 2) ^ k) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k ↦ Set.mem_Ioi.2 (by positivity)⟩
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul t
  have hl := ((hlim.comp hu).abs).const_add (M * t)
  rw [abs_zero, add_zero] at hl
  have hρ : |φ t / t| ≤ M * t := by
    refine ge_of_tendsto' hl fun k ↦ ?_
    have h1 := abs_sub_abs_le_abs_sub (φ t / t) (φ (t * (1 / 2) ^ k) / (t * (1 / 2) ^ k))
    have h2 : M * t * (1 - (1 / 2) ^ k) ≤ M * t := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k, mul_nonneg hM ht0.le]
    simp only [Function.comp_apply]
    linarith [hiter k]
  rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0] at hρ
  linarith

/-- **Expansion at the origin.** If `K(t) = C - D |t| + o(|t|)` and `K` is twice
continuously differentiable on `(0, 1]` with bounded second derivative there, then
`|K(t) - (C - D t)| ≤ A t²` on `[0, 1]` and `|K(x + h) - 2 K(x) + K(x - h)| ≤ A h²` whenever
`0 ≤ x - h` and `x + h ≤ 1`, for one constant `A`. -/
theorem exists_sq_bounds_of_isLittleO_of_contDiffOn {K : ℝ → ℝ} {C D : ℝ}
    (hK : (fun t ↦ K t - (C - D * |t|)) =o[𝓝 0] fun t ↦ t)
    (hK2 : ContDiffOn ℝ 2 K (Ioc 0 1))
    (hK2b : ∃ M, ∀ t ∈ Ioc (0 : ℝ) 1, |iteratedDerivWithin 2 K (Ioc 0 1) t| ≤ M) :
    ∃ A, (∀ t ∈ Icc (0 : ℝ) 1, |K t - (C - D * t)| ≤ A * t ^ 2) ∧
      ∀ x h, 0 ≤ h → 0 ≤ x - h → x + h ≤ 1 → |K (x + h) - 2 * K x + K (x - h)| ≤ A * h ^ 2 := by
  obtain ⟨M, hM⟩ := hK2b
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1 ⟨one_pos, le_rfl⟩)
  -- `K 0 = C`, and `K` is continuous on `[0, 1]`.
  have hC : K 0 = C := by
    simpa [sub_eq_zero] using (hK.isBigO.eq_zero_imp).self_of_nhds rfl
  have hcont0 : ContinuousAt K 0 := by
    have h1 : Tendsto (fun t ↦ K t - (C - D * |t|)) (𝓝 0) (𝓝 0) := hK.trans_tendsto tendsto_id
    have hc : Continuous (fun t : ℝ ↦ C - D * |t|) := by fun_prop
    simpa [ContinuousAt, hC] using h1.add (hc.tendsto 0)
  have hcont : ContinuousOn K (Icc 0 1) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hpos
    · exact hcont0.continuousWithinAt
    refine (hK2.continuousOn x ⟨hpos, hx.2⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Set.Ioi 0, isOpen_Ioi, hpos, fun y hy ↦ ⟨hy.1, hy.2.2⟩⟩
  have hsd := fun x h (hh : 0 ≤ h) (h0 : 0 ≤ x - h) (h1 : x + h ≤ 1) ↦
    abs_add_sub_two_mul_add_le hcont hK2 hM hh h0 h1
  refine ⟨M, fun t ht ↦ ?_, hsd⟩
  rcases ht.1.eq_or_lt with rfl | htpos
  · simp [hC]
  -- For `φ s = K s - (C - D s)`, the second difference at `(s, s)` is `φ (2 s) - 2 φ s`.
  refine (abs_le_mul_sq_of_abs_div_sub_div_le (φ := fun s ↦ K s - (C - D * s)) hM0 ?_
    (fun s hs hs1 ↦ ?_) htpos ht.2)
  · refine (hK.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ ?_)
    simp only [abs_of_pos hs]
  · have h := hsd s s hs.le (by simp) (by linarith)
    rw [sub_self, hC, ← two_mul] at h
    have heq : (K (2 * s) - (C - D * (2 * s))) / (2 * s) - (K s - (C - D * s)) / s =
        (K (2 * s) - 2 * K s + C) / (2 * s) := by
      field_simp
      ring
    rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * s), div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hM0 (sq_nonneg s)]

/-- The constant of `TauCeti.exists_sq_bounds_of_isLittleO_of_contDiffOn` is nonnegative,
`K(0) = C`, and `|K(1/n) - (C - D/n)| ≤ A / n²`. -/
private theorem zero_le_and_eq_and_abs_sub_le {K : ℝ → ℝ} {C D A : ℝ}
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, |K t - (C - D * t)| ≤ A * t ^ 2) :
    0 ≤ A ∧ K 0 = C ∧ ∀ n : ℕ, 1 ≤ n → |K (1 / n) - (C - D * (1 / n))| ≤ A / n ^ 2 := by
  refine ⟨(abs_nonneg _).trans (by simpa using h1 1 ⟨zero_le_one, le_rfl⟩),
    by simpa [sub_eq_zero] using h1 0 ⟨le_rfl, zero_le_one⟩, fun n hn ↦ ?_⟩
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
  obtain ⟨A, h1, -⟩ := exists_sq_bounds_of_isLittleO_of_contDiffOn hK hK2 hK2b
  obtain ⟨-, hC, ha⟩ := zero_le_and_eq_and_abs_sub_le h1
  refine IsBigO.of_bound A (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have heq : (n : ℝ) * (stationaryCov Z P 0 - stationaryCov Z P (1 / n)) - D =
      -(n * (stationaryCov Z P (1 / n) - (C - D * (1 / n)))) := by
    rw [hC]
    field_simp
    ring
  rw [integral_halfQuadraticVariation hZ, heq, norm_neg, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hn0]
  calc (n : ℝ) * |stationaryCov Z P (1 / n) - (C - D * (1 / n))| ≤ n * (A / n ^ 2) := by
        gcongr
        exact ha n hn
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
  set K := stationaryCov Z P
  obtain ⟨A, h1, h2⟩ := exists_sq_bounds_of_isLittleO_of_contDiffOn hK hK2 hK2b
  obtain ⟨-, hC, ha⟩ := zero_le_and_eq_and_abs_sub_le h1
  refine IsBigO.of_bound (4 * |D| * A + 3 * A ^ 2) (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- The sum over lags `j ≥ 1` lies in `[0, A² / n²]`.
  set S := ∑ j ∈ Ico 1 n, ((n : ℝ) - j) * (2 * K (j / n) - K ((j + 1) / n) - K ((j - 1) / n)) ^ 2
  obtain ⟨hS0, hS⟩ := sum_Ico_mul_sq_le h2 hn
  -- The diagonal term is `2 n (D / n - a)²` with `|a| ≤ A / n²`.
  set a := K (1 / n) - (C - D * (1 / n))
  have hab : |a| ≤ A / n ^ 2 := ha n hn
  have ha2 : a ^ 2 ≤ (A / n ^ 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hab 2
  have hexp : 2 * n * (K 0 - K (1 / n)) ^ 2 + S - 2 * D ^ 2 / n =
      -(4 * D * a) + 2 * n * a ^ 2 + S := by
    have hK1 : K (1 / n) = C - D * (1 / n) + a := by simp only [a]; ring
    rw [hC, hK1]
    field_simp
    ring
  rw [variance_halfQuadraticVariation hG hZ, hexp, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_inv, abs_of_pos (by positivity : (0 : ℝ) < n ^ 2)]
  have h4 : |-(4 * D * a)| ≤ 4 * |D| * (A / n ^ 2) := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    gcongr
  have h5 : 2 * n * a ^ 2 ≤ 2 * A ^ 2 / n ^ 2 := by
    calc 2 * n * a ^ 2 ≤ 2 * n * (A / n ^ 2) ^ 2 := by gcongr
      _ = 2 * A ^ 2 / n ^ 2 / n := by field_simp
      _ ≤ 2 * A ^ 2 / n ^ 2 := div_le_self (by positivity) hn1
  have h6 : 0 ≤ 2 * n * a ^ 2 := by positivity
  calc |-(4 * D * a) + 2 * n * a ^ 2 + S| ≤ |-(4 * D * a)| + 2 * n * a ^ 2 + S := by
        rw [abs_le]
        constructor <;> linarith [abs_le.1 (le_refl |-(4 * D * a)|)]
    _ ≤ 4 * |D| * (A / n ^ 2) + 2 * A ^ 2 / n ^ 2 + A ^ 2 / n ^ 2 := by linarith
    _ = (4 * |D| * A + 3 * A ^ 2) * ((n : ℝ) ^ 2)⁻¹ := by
      field_simp
      ring

end TauCeti
