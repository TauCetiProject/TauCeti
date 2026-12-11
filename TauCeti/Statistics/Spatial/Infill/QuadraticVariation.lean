/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.RandomField.Stationary
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.Calculus.Taylor.Lagrange
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# The quadratic variation of a stationary process on `[0, 1]`

For a process `Z` on `ℝ` and `n : ℕ`, half the quadratic variation on the mesh `j / n` of
`[0, 1]` is `U_n = ½ ∑_{j < n} (Z((j + 1)/n) − Z(j/n))²`. For a second-order stationary process
with stationary covariance `K` its mean is `E U_n = n (K(0) − K(1/n))`; no Gaussian assumption
and no centring are needed, since the increments of a process with constant mean are centred.

For a stationary Gaussian process, Isserlis' theorem gives the variance as a double sum of squared
second differences of `K` (Stein's (5)):
`Var U_n = ½ ∑_{i, j < n} (2 K((i - j)/n) − K((i - j + 1)/n) − K((i - j - 1)/n))²`.
If moreover `K(t) = C − D|t| + o(|t|)` near `0` and `K` has a bounded second derivative on
`(0, 1]`, then `K(h) = C − D h + O(h²)` for `0 < h ≤ 1` and every second difference with
`i ≠ j` is `O(n⁻²)`, which gives the rates `E U_n = D + O(1/n)` and
`Var U_n = 2D²/n + O(1/n²)`.

## Main definitions

* `TauCeti.halfQuadraticVariation Z n`: half the quadratic variation `U_n` on the mesh `j / n`.

## Main results

* `TauCeti.integral_halfQuadraticVariation`: `E U_n = n (K(0) − K(1/n))` for a second-order
  stationary process.
* `TauCeti.variance_halfQuadraticVariation`: the variance of `U_n` for a stationary Gaussian
  process, as a double sum of squared second differences of `K`.
* `TauCeti.halfQuadraticVariation_rates`: `E U_n = D + O(1/n)` and
  `Var U_n = 2D²/n + O(1/n²)`.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer, 1999, §4.2,
  (4) and (5), p. 113, and Exercise 3, p. 126.

The definition and the variance formula are adapted from B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), `MSSS/Geostatistics/Equivalence.lean`
(`halfQuadraticVariation`, `variance_halfQuadraticVariation`).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology

namespace TauCeti

variable {Ω : Type*}

/-- Half the **quadratic variation** of `Z` on the mesh `j / n` of `[0, 1]`:
`U_n = ½ ∑_{j < n} (Z((j + 1)/n) − Z(j/n))²`. -/
noncomputable def halfQuadraticVariation (Z : ℝ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (1 / 2) * ∑ j ∈ Finset.range n, (Z (((j : ℝ) + 1) / n) ω - Z ((j : ℝ) / n) ω) ^ 2

/-- The defining formula of `halfQuadraticVariation`. -/
theorem halfQuadraticVariation_def (Z : ℝ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    halfQuadraticVariation Z n ω =
      (1 / 2) * ∑ j ∈ Finset.range n, (Z (((j : ℝ) + 1) / n) ω - Z ((j : ℝ) / n) ω) ^ 2 := by
  rw [halfQuadraticVariation]

variable [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ → Ω → ℝ}

/-- The mean of the quadratic variation of a second-order stationary process:
`E U_n = n (K(0) − K(1/n))`. -/
theorem integral_halfQuadraticVariation [IsFiniteMeasure P]
    (hstat : IsSecondOrderStationary Z P) (n : ℕ) :
    P[halfQuadraticVariation Z n] =
      n * (stationaryCov Z P 0 - stationaryCov Z P (1 / n)) := by
  have hL := hstat.isSecondOrderField.memLp
  have hsq (j : ℕ) : ∫ ω, (Z (((j : ℝ) + 1) / n) ω - Z ((j : ℝ) / n) ω) ^ 2 ∂P =
      2 * (stationaryCov Z P 0 - stationaryCov Z P (1 / n)) := by
    have h := hstat.variance_sub ((j : ℝ) / n) (1 / n)
    rw [← add_div] at h
    have hm : AEMeasurable (fun ω ↦ Z (((j : ℝ) + 1) / n) ω - Z ((j : ℝ) / n) ω) P :=
      ((hL _).sub (hL _)).aemeasurable
    have hi : ∫ ω, (Z (((j : ℝ) + 1) / n) ω - Z ((j : ℝ) / n) ω) ∂P = 0 := by
      rw [integral_sub ((hL _).integrable one_le_two) ((hL _).integrable one_le_two),
        hstat.integral_eq, sub_self]
    rw [← h, variance_of_integral_eq_zero hm hi]
  have hint (j : ℕ) :
      Integrable (fun ω ↦ (Z (((j : ℝ) + 1) / n) ω - Z ((j : ℝ) / n) ω) ^ 2) P :=
    ((hL _).sub (hL _)).integrable_sq
  simp only [halfQuadraticVariation_def]
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hint j]
  simp only [hsq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- The covariance of two increments of a second-order stationary process is a second
difference of the stationary covariance. -/
private theorem covariance_sub_sub [IsFiniteMeasure P] (hstat : IsSecondOrderStationary Z P)
    (s t h : ℝ) :
    cov[fun ω ↦ Z (s + h) ω - Z s ω, fun ω ↦ Z (t + h) ω - Z t ω; P] =
      2 * stationaryCov Z P (s - t) - stationaryCov Z P (s - t + h) -
        stationaryCov Z P (s - t - h) := by
  have hL := hstat.isSecondOrderField.memLp
  rw [covariance_fun_sub_fun_sub (hL _) (hL _) (hL _) (hL _), hstat.covariance_eq,
    hstat.covariance_eq, hstat.covariance_eq, hstat.covariance_eq]
  rw [add_sub_add_right_eq_sub, add_sub_right_comm, sub_add_eq_sub_sub]
  ring

/-- The variance of the quadratic variation of a stationary Gaussian process (Stein's (5)):
`Var U_n = ½ ∑_{i, j < n} (2 K((i - j)/n) − K((i - j)/n + 1/n) − K((i - j)/n − 1/n))²`. -/
theorem variance_halfQuadraticVariation (hZ : IsGaussianProcess Z P)
    (hstat : IsSecondOrderStationary Z P) (n : ℕ) :
    Var[halfQuadraticVariation Z n; P] = (1 / 2) * ∑ i : Fin n, ∑ j : Fin n,
      (2 * stationaryCov Z P (((i : ℕ) - (j : ℕ) : ℝ) / n) -
        stationaryCov Z P (((i : ℕ) - (j : ℕ) : ℝ) / n + 1 / n) -
        stationaryCov Z P (((i : ℕ) - (j : ℕ) : ℝ) / n - 1 / n)) ^ 2 := by
  have := hZ.isProbabilityMeasure
  have hL := hstat.isSecondOrderField.memLp
  set Y : Fin n → Ω → ℝ := fun i ω ↦ Z (((i : ℕ) : ℝ) / n + 1 / n) ω - Z (((i : ℕ) : ℝ) / n) ω
  have hG : HasGaussianLaw (fun ω i ↦ Y i ω) P := by
    simpa [Y, Fin.val_succ, Fin.val_castSucc, add_div] using
      hZ.hasGaussianLaw_increments (t := fun k : Fin (n + 1) ↦ ((k : ℕ) : ℝ) / n)
  have h0 (i : Fin n) : P[Y i] = 0 := by
    simp only [Y]
    rw [integral_sub ((hL _).integrable one_le_two) ((hL _).integrable one_le_two),
      hstat.integral_eq, sub_self]
  have hU : halfQuadraticVariation Z n = fun ω ↦ (1 / 2) * ∑ i : Fin n, Y i ω ^ 2 := by
    funext ω
    rw [halfQuadraticVariation_def, Finset.sum_range]
    simp only [Y, add_div]
  rw [hU, variance_const_mul, variance_fun_sum fun i ↦ (hG.eval i).memLp_two_sq, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hG.prodMk i j).covariance_sq_sq (h0 i) (h0 j), covariance_sub_sub hstat, sub_div]
  ring

/-- The stationary covariance at `0` and its right derivative there, from the expansion
`K(t) = C − D|t| + o(|t|)`. -/
private theorem eq_and_hasDerivWithinAt_of_isLittleO {f : ℝ → ℝ} {C D : ℝ}
    (hK : (fun t ↦ f t - (C - D * |t|)) =o[𝓝 0] fun t ↦ t) :
    f 0 = C ∧ HasDerivWithinAt f (-D) (Ici 0) 0 := by
  have h0 : f 0 = C := by
    have := mem_of_mem_nhds (hK.bound one_pos)
    simp only [mem_ofPred_eq, abs_zero, mul_zero, sub_zero, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  refine ⟨h0, hasDerivWithinAt_iff_isLittleO.2 ?_⟩
  refine (hK.mono nhdsWithin_le_nhds).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
    rw [abs_of_nonneg ht, h0, smul_eq_mul]
    ring
  · filter_upwards with t
    rw [sub_zero]

/-- A function with a right derivative at `0` that is `C²` on `(0, 1]` is continuous on
`[0, 1]`. -/
private theorem continuousOn_Icc_zero_one {f : ℝ → ℝ} {f' : ℝ}
    (hd : HasDerivWithinAt f f' (Ici 0) 0) (hf : ContDiffOn ℝ 2 f (Ioc 0 1)) :
    ContinuousOn f (Icc 0 1) := by
  intro y hy
  rcases hy.1.eq_or_lt with rfl | hy0
  · exact hd.continuousWithinAt.mono Icc_subset_Ici_self
  · refine (hf.continuousOn y ⟨hy0, hy.2⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, hy0, fun z hz ↦ ⟨hz.1, hz.2.2⟩⟩

variable {f : ℝ → ℝ} {C D M : ℝ}

/-- On `(0, 1)` the second derivative within `(0, 1]` is the second derivative. -/
private theorem abs_iteratedDeriv_le
    (hM : ∀ t ∈ Ioc (0 : ℝ) 1, |iteratedDerivWithin 2 f (Ioc 0 1) t| ≤ M) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) : |iteratedDeriv 2 f y| ≤ M := by
  have h := hM y (Ioo_subset_Ioc_self hy)
  rwa [iteratedDerivWithin_eq_iteratedFDerivWithin, ← iteratedFDerivWithin_inter_open isOpen_Ioo hy,
    inter_eq_right.2 Ioo_subset_Ioc_self, ← iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedDerivWithin_of_isOpen isOpen_Ioo hy] at h

/-- The expansion `K(h) = C − D h + O(h²)` on the mesh: `|n (K(0) − K(1/n)) − D| ≤ M / n`. -/
private theorem abs_nat_mul_sub_sub_le
    (hK : (fun t ↦ f t - (C - D * |t|)) =o[𝓝 0] fun t ↦ t) (hf : ContDiffOn ℝ 2 f (Ioc 0 1))
    (hM : ∀ t ∈ Ioc (0 : ℝ) 1, |iteratedDerivWithin 2 f (Ioc 0 1) t| ≤ M) {n : ℕ} (hn : 0 < n) :
    |n * (f 0 - f (1 / n)) - D| ≤ M / n := by
  obtain ⟨-, hd⟩ := eq_and_hasDerivWithinAt_of_isLittleO hK
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : 1 / (n : ℝ) ≤ 1 := (div_le_one hn').2 (Nat.one_le_cast.2 hn)
  have hsub : Ioo 0 (1 / (n : ℝ)) ⊆ Ioo 0 1 := Ioo_subset_Ioo_right h1
  have h := abs_sub_sub_mul_le_of_abs_iteratedDeriv_le (by positivity)
    ((continuousOn_Icc_zero_one hd hf).mono (Icc_subset_Icc le_rfl h1)) hd
    (hf.mono (hsub.trans Ioo_subset_Ioc_self)) fun t ht ↦ abs_iteratedDeriv_le hM (hsub ht)
  have he : (n : ℝ) * (f 0 - f (1 / n)) - D =
      -(n * (f (1 / n) - f 0 - -D * (1 / n - 0))) := by
    field_simp
    ring
  rw [he, abs_neg, abs_mul, abs_of_pos hn']
  calc (n : ℝ) * |f (1 / n) - f 0 - -D * (1 / n - 0)| ≤ n * (M * (1 / n - 0) ^ 2) := by gcongr
    _ = M / n := by rw [sub_zero]; field_simp

/-- The second differences of the stationary covariance away from the origin are `O(n⁻²)`. -/
private theorem abs_second_difference_le
    (hK : (fun t ↦ f t - (C - D * |t|)) =o[𝓝 0] fun t ↦ t) (hf : ContDiffOn ℝ 2 f (Ioc 0 1))
    (hM : ∀ t ∈ Ioc (0 : ℝ) 1, |iteratedDerivWithin 2 f (Ioc 0 1) t| ≤ M) {y h : ℝ}
    (hh : 0 ≤ h) (hy : h ≤ y) (hy1 : y + h ≤ 1) :
    |2 * f y - f (y + h) - f (y - h)| ≤ 2 * M * h ^ 2 := by
  obtain ⟨-, hd⟩ := eq_and_hasDerivWithinAt_of_isLittleO hK
  have hsub : Ioo (y - h) (y + h) ⊆ Ioo 0 1 := Ioo_subset_Ioo (by linarith) hy1
  have h2 := abs_secondDifference_le_of_abs_iteratedDeriv_le hh
    ((continuousOn_Icc_zero_one hd hf).mono (Icc_subset_Icc (by linarith) hy1))
    (hf.mono (hsub.trans Ioo_subset_Ioc_self)) fun t ht ↦ abs_iteratedDeriv_le hM (hsub ht)
  rw [← abs_neg]
  convert h2 using 2
  ring

/-- The off-diagonal terms of the variance of `U_n` are `O(n⁻²)`. -/
private theorem abs_second_difference_fin_le (hstat : IsSecondOrderStationary Z P)
    (hK : (fun t ↦ stationaryCov Z P t - (C - D * |t|)) =o[𝓝 0] fun t ↦ t)
    (hK2 : ContDiffOn ℝ 2 (stationaryCov Z P) (Ioc 0 1))
    (hM : ∀ t ∈ Ioc (0 : ℝ) 1, |iteratedDerivWithin 2 (stationaryCov Z P) (Ioc 0 1) t| ≤ M)
    {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    |2 * stationaryCov Z P (((i : ℕ) - (j : ℕ) : ℝ) / n) -
        stationaryCov Z P (((i : ℕ) - (j : ℕ) : ℝ) / n + 1 / n) -
        stationaryCov Z P (((i : ℕ) - (j : ℕ) : ℝ) / n - 1 / n)| ≤ 2 * M * (1 / n) ^ 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.zero_lt_of_lt i.isLt)
  -- The bound for a pair `k < l` of mesh intervals, with `y = (l - k)/n`.
  have key (k l : Fin n) (hkl : (k : ℕ) < l) :
      |2 * stationaryCov Z P (((l : ℕ) - (k : ℕ) : ℝ) / n) -
        stationaryCov Z P (((l : ℕ) - (k : ℕ) : ℝ) / n + 1 / n) -
        stationaryCov Z P (((l : ℕ) - (k : ℕ) : ℝ) / n - 1 / n)| ≤ 2 * M * (1 / n) ^ 2 := by
    have h1 : ((k : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast hkl
    have h2 : ((l : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast l.isLt
    refine abs_second_difference_le hK hK2 hM (by positivity) ?_ ?_
    · exact div_le_div_of_nonneg_right (by linarith) hn'.le
    · rw [← add_div, div_le_one hn']
      linarith
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · have e1 : (((i : ℕ) - (j : ℕ) : ℝ)) / n = -((((j : ℕ) - (i : ℕ) : ℝ)) / n) := by ring
    have e2 : -((((j : ℕ) - (i : ℕ) : ℝ)) / n) + 1 / n =
        -((((j : ℕ) - (i : ℕ) : ℝ)) / n - 1 / n) := by ring
    have e3 : -((((j : ℕ) - (i : ℕ) : ℝ)) / n) - 1 / n =
        -((((j : ℕ) - (i : ℕ) : ℝ)) / n + 1 / n) := by ring
    rw [e1, e2, e3, hstat.stationaryCov_neg, hstat.stationaryCov_neg, hstat.stationaryCov_neg,
      sub_right_comm]
    exact key i j hlt
  · exact key j i hlt

/-- A square matrix with constant diagonal `d` and off-diagonal entries bounded by `B` has
`|∑ᵢⱼ cᵢⱼ² − n d²| ≤ n² B²`. -/
private theorem abs_sum_sum_sq_sub_le {n : ℕ} (c : Fin n → Fin n → ℝ) {d B : ℝ}
    (hd : ∀ i, c i i = d) (hB : ∀ i j, i ≠ j → |c i j| ≤ B) :
    |∑ i, ∑ j, c i j ^ 2 - n * d ^ 2| ≤ n ^ 2 * B ^ 2 := by
  have hterm (i j : Fin n) : |c i j ^ 2 - (if i = j then d ^ 2 else 0)| ≤ B ^ 2 := by
    by_cases hij : i = j
    · subst hij
      simp only [hd, ↓reduceIte, sub_self, abs_zero]
      positivity
    · simp only [hij, ↓reduceIte, sub_zero]
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB i j hij) 2
  have hdiag : ∑ i : Fin n, ∑ j : Fin n, (if i = j then d ^ 2 else 0) = n * d ^ 2 := by
    simp
  rw [← hdiag]
  simp only [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, |c i j ^ 2 - (if i = j then d ^ 2 else 0)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, B ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = n ^ 2 * B ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The variance of `U_n` is `2D²/n + O(1/n²)`, with an explicit constant. -/
private theorem abs_variance_halfQuadraticVariation_sub_le (hZ : IsGaussianProcess Z P)
    (hstat : IsSecondOrderStationary Z P)
    (hK : (fun t ↦ stationaryCov Z P t - (C - D * |t|)) =o[𝓝 0] fun t ↦ t)
    (hK2 : ContDiffOn ℝ 2 (stationaryCov Z P) (Ioc 0 1))
    (hM : ∀ t ∈ Ioc (0 : ℝ) 1, |iteratedDerivWithin 2 (stationaryCov Z P) (Ioc 0 1) t| ≤ M)
    (n : ℕ) :
    |Var[halfQuadraticVariation Z n; P] - 2 * D ^ 2 / n| ≤
      (2 * M ^ 2 + 2 * M * (M + 2 * |D|)) / n ^ 2 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [variance_halfQuadraticVariation hZ hstat]
    simp
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1 ⟨one_pos, le_rfl⟩)
  set K := stationaryCov Z P
  set a := K 0 - K (1 / n)
  set c : Fin n → Fin n → ℝ := fun i j ↦ 2 * K (((i : ℕ) - (j : ℕ) : ℝ) / n) -
    K (((i : ℕ) - (j : ℕ) : ℝ) / n + 1 / n) - K (((i : ℕ) - (j : ℕ) : ℝ) / n - 1 / n)
  set B := 2 * M * (1 / (n : ℝ)) ^ 2
  have hsum : |∑ i, ∑ j, c i j ^ 2 - n * (2 * a) ^ 2| ≤ n ^ 2 * B ^ 2 := by
    refine abs_sum_sum_sq_sub_le c (fun i ↦ ?_) fun i j hij ↦
      abs_second_difference_fin_le hstat hK hK2 hM hij
    have hneg : K (-(1 / n)) = K (1 / n) := hstat.stationaryCov_neg _
    simp only [c, a, sub_self, zero_div, zero_add, zero_sub, hneg]
    ring
  have hexp : |n * a - D| ≤ M / n := abs_nat_mul_sub_sub_le hK hK2 hM hn
  have hplus : |n * a + D| ≤ M + 2 * |D| := by
    have : M / n ≤ M := div_le_self hM0 (Nat.one_le_cast.2 hn)
    calc |n * a + D| = |(n * a - D) + 2 * D| := by congr 1; ring
      _ ≤ |n * a - D| + |2 * D| := abs_add_le _ _
      _ ≤ M + 2 * |D| := by rw [abs_mul, abs_two]; linarith
  rw [variance_halfQuadraticVariation hZ hstat]
  have he : (1 / 2) * ∑ i, ∑ j, c i j ^ 2 - 2 * D ^ 2 / n =
      (1 / 2) * (∑ i, ∑ j, c i j ^ 2 - n * (2 * a) ^ 2) + 2 / n * ((n * a - D) * (n * a + D)) := by
    field_simp
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_pos (by positivity : (0 : ℝ) < 2 / n)]
  calc 1 / 2 * |∑ i, ∑ j, c i j ^ 2 - n * (2 * a) ^ 2| + 2 / n * (|n * a - D| * |n * a + D|)
      ≤ 1 / 2 * (n ^ 2 * B ^ 2) + 2 / n * (M / n * (M + 2 * |D|)) := by
        gcongr
    _ = (2 * M ^ 2 + 2 * M * (M + 2 * |D|)) / n ^ 2 := by
        simp only [B]
        field_simp

/-- **Rates** for a stationary Gaussian process with `K(t) = C − D|t| + o(|t|)` and a
bounded second derivative on `(0, 1]`: `E U_n = D + O(1/n)` and `Var U_n = 2D²/n + O(1/n²)`. -/
theorem halfQuadraticVariation_rates (hZ : IsGaussianProcess Z P)
    (hstat : IsSecondOrderStationary Z P)
    {C D : ℝ} (hK : (fun t ↦ stationaryCov Z P t - (C - D * |t|)) =o[𝓝 0] fun t ↦ t)
    (hK2 : ContDiffOn ℝ 2 (stationaryCov Z P) (Ioc 0 1))
    (hK2b : ∃ M, ∀ t ∈ Ioc (0 : ℝ) 1,
      |iteratedDerivWithin 2 (stationaryCov Z P) (Ioc 0 1) t| ≤ M) :
    (fun n : ℕ ↦ P[halfQuadraticVariation Z n] - D) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) ∧
      (fun n : ℕ ↦ Var[halfQuadraticVariation Z n; P] - 2 * D ^ 2 / n) =O[atTop]
        (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
  have := hZ.isProbabilityMeasure
  obtain ⟨M, hM⟩ := hK2b
  refine ⟨IsBigO.of_bound M ?_, IsBigO.of_bound (2 * M ^ 2 + 2 * M * (M + 2 * |D|)) ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [integral_halfQuadraticVariation hstat, Real.norm_eq_abs, norm_inv, Real.norm_natCast,
      ← div_eq_mul_inv]
    exact abs_nat_mul_sub_sub_le hK hK2 hM hn
  · filter_upwards with n
    rw [Real.norm_eq_abs, norm_inv, norm_pow, Real.norm_natCast, ← div_eq_mul_inv]
    exact abs_variance_halfQuadraticVariation_sub_le hZ hstat hK hK2 hM n

end TauCeti
