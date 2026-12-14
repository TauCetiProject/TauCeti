/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.InformationTheory.KullbackLeibler.Bernoulli
public import TauCeti.Statistics.PACBayes.Risk
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Statistics.PACBayes.ChangeOfMeasure

/-!
# Maurer's inequality, the Seeger–Maurer bound, and McAllester's bound

For an i.i.d. sample of size `n ≥ 1` of a `[0, 1]`-valued random variable `g` with mean `μ`,
Maurer's inequality bounds the exponential moment of the scaled binary relative entropy between the
empirical mean `M` and the true mean `μ`:

`∫⁻ S, ENNReal.ofReal (exp (n * klBin ((∑ i, g (S i)) / n) μ)) ∂Pⁿ ≤ ENNReal.ofReal (2 * √n)`.

When `μ ∈ (0, 1)`, joint convexity of `klBin` (`TauCeti.convexOn_klBin`) makes the integrand convex
in the vector `(g (S 0), …, g (S (n - 1))) ∈ [0, 1]ⁿ`, so expressing each point of the cube as a
convex combination of its vertices dominates the expectation by that of a Bernoulli law with mean
`μ`. For a Bernoulli law the expectation equals the distribution-free combinatorial sum
`ξ(n) = ∑_{k=0}^n C(n, k) (k / n)^k (1 - k / n)^(n - k)`, which is bounded by `2 √n` for every
`n ≥ 1`: directly from the exact rational values for `1 ≤ n ≤ 7`, and for `n ≥ 8` by Robbins's
upper Stirling bound combined with a mean-value comparison against `x ↦ arcsin (2x - 1)` yielding
`ξ(n) ≤ exp (1 / (12n)) √(π n / 2) + 2 ≤ 2 √n`.

Combining Maurer's inequality with the PAC-Bayesian change of measure inequality
(`TauCeti.measure_exists_integral_gt_klDiv_add_log_le`) on upper truncations, together with the
affine variational lower bound `a log u + (1 - a) log v + 1 - b u - (1 - b) v ≤ klBin a b` on the
finite-divergence domain `([0, 1] × (0, 1)) ∪ {(0, 0), (1, 1)}`, yields the **Seeger–Maurer bound**:
with probability at least `1 - δ`, every posterior `ρ` of finite relative entropy to the prior `π`
satisfies

`klBin (r(ρ)) (R(ρ)) ≤ (KL(ρ‖π) + log (2 √n / δ)) / n`.

Applying the binary Pinsker inequality `2 (a - b)² ≤ klBin a b`
(`TauCeti.PACBayes.two_mul_sq_sub_le_klBin`, derived from
`TauCeti.two_mul_sq_measureReal_sub_le_klDiv` and `TauCeti.klDiv_bernoulliMeasure`) yields
**McAllester's bound** with Maurer's constant:

`R(ρ) ≤ r(ρ) + √((KL(ρ‖π) + log (2 √n / δ)) / (2n))`.

## Main results

* `TauCeti.PACBayes.sum_choose_mul_pow_le_two_mul_sqrt`: Maurer's combinatorial bound
  `∑_{k=0}^n C(n, k) (k / n)^k (1 - k / n)^(n - k) ≤ 2 √n` for `n ≠ 0`.
* `TauCeti.PACBayes.lintegral_exp_mul_klBin_le`: **Maurer's inequality** for `[0, 1]`-valued
  variables and every sample size `n ≠ 0`.
* `TauCeti.PACBayes.two_mul_sq_sub_le_klBin`: the binary Pinsker inequality
  `2 (a - b)² ≤ klBin a b` for `a ∈ [0, 1]` and `b ∈ (0, 1)`.
* `TauCeti.PACBayes.seeger_maurer_bound`: the **Seeger–Maurer PAC-Bayesian bound**.
* `TauCeti.PACBayes.mcallester_bound`: **McAllester's PAC-Bayesian bound** with Maurer's constant.

## References

* A. Maurer, *A note on the PAC Bayesian theorem*, arXiv:cs/0411099 (2004), Lemma 3, Theorem 1,
  and Theorem 5.
* P. Alquier, *User-friendly introduction to PAC-Bayes bounds*, Foundations and Trends in Machine
  Learning 17 (2024), arXiv:2110.11216, Theorem 3.1, Theorem 3.3, and §3.2.3.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Function Filter Topology
open Real (exp log)
open scoped ENNReal NNReal Nat

namespace TauCeti.PACBayes

/-! ### Stirling and integral-comparison estimate for Maurer's combinatorial sum -/

/-- **Robbins's upper Stirling bound**: for `n ≠ 0`,
`n! ≤ √(2 π n) (n / e)^n exp (1 / (12 n))`. -/
private lemma factorial_le_stirling_mul_exp {n : ℕ} (hn : n ≠ 0) :
    (n ! : ℝ) ≤ √(2 * Real.pi * n) * (n / exp 1) ^ n * exp (1 / (12 * n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hst_pos : 0 < Stirling.stirlingSeq n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact Stirling.stirlingSeq'_pos m
  have hbound (N : ℕ) :
      log (Stirling.stirlingSeq n) - log (Stirling.stirlingSeq (n + N)) ≤ 1 / (12 * (n : ℝ)) := by
    let f (j : ℕ) : ℝ := log (Stirling.stirlingSeq (n + j))
    let g (j : ℕ) : ℝ := 1 / (12 * ((n : ℝ) + j))
    have hstep (j : ℕ) (_ : j ∈ Finset.range N) : f j - f (j + 1) ≤ g j - g (j + 1) := by
      have h := Stirling.log_stirlingSeq_sdiff_le (n + j)
      have heq : 1 / (12 * ((n + j : ℕ) : ℝ) * (((n + j : ℕ) : ℝ) + 1)) = g j - g (j + 1) := by
        dsimp [g]; push_cast; field_simp; ring
      rw [heq] at h
      simpa only [f, Nat.add_assoc] using h
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
    simp only [f, g, add_zero, Nat.cast_zero] at hsum
    linarith [show (0 : ℝ) ≤ 1 / (12 * ((n : ℝ) + N)) by positivity]
  have hshift : Tendsto (fun N : ℕ ↦ Stirling.stirlingSeq (n + N)) atTop (𝓝 √Real.pi) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp
      ((tendsto_add_atTop_nat n).congr fun N ↦ add_comm N n)
  have htend := tendsto_const_nhds (x := log (Stirling.stirlingSeq n)).sub
    (((Real.continuousAt_log (by positivity)).tendsto).comp hshift)
  have hlim : log (Stirling.stirlingSeq n) - log √Real.pi ≤ 1 / (12 * (n : ℝ)) :=
    le_of_tendsto htend (Eventually.of_forall hbound)
  have hst_le : Stirling.stirlingSeq n ≤ √Real.pi * exp (1 / (12 * (n : ℝ))) := by
    have hexp := Real.exp_le_exp.2 hlim
    rw [Real.exp_sub, Real.exp_log hst_pos, Real.exp_log (by positivity)] at hexp
    exact ((div_le_iff₀ (by positivity)).1 hexp).trans_eq (mul_comm _ _)
  have hdef : (n ! : ℝ) = √(2 * n) * (n / exp 1) ^ n * Stirling.stirlingSeq n := by
    rw [Stirling.stirlingSeq]
    field_simp [(by positivity : √(2 * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n ≠ 0)]
  calc (n ! : ℝ)
      = √(2 * n) * (n / exp 1) ^ n * Stirling.stirlingSeq n := hdef
    _ ≤ √(2 * n) * (n / exp 1) ^ n * (√Real.pi * exp (1 / (12 * n))) := by gcongr
    _ = √(2 * Real.pi * n) * (n / exp 1) ^ n * exp (1 / (12 * n)) := by
        have hsq : √(2 * (n : ℝ)) * √Real.pi = √(2 * Real.pi * n) := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 1; ring
        rw [← hsq]; ring

/-- Derivative of `x ↦ arcsin (2x - 1)` on `(0, 1)`. -/
private lemma hasDerivAt_arcsin_two_mul_sub_one {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ Real.arcsin (2 * t - 1)) (1 / √(x * (1 - x))) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul 2).sub_const 1
  have hcomp := (Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])).comp x hd
  have hsq : √(1 - (2 * x - 1) ^ 2) = 2 * √(x * (1 - x)) := by
    rw [show 1 - (2 * x - 1) ^ 2 = 4 * (x * (1 - x)) by ring, Real.sqrt_mul (by norm_num),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hpos : 0 < √(x * (1 - x)) := Real.sqrt_pos.2 (mul_pos hx.1 (sub_pos.2 hx.2))
  refine hcomp.congr_deriv ?_
  rw [hsq]
  field_simp [hpos.ne']

/-- Rewriting `1 / √(k (n - k))` as a Riemann-sum term of step `1 / n`. -/
private lemma inv_sqrt_mul_sub_eq_step {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (1 : ℝ) / √((k : ℝ) * ((n : ℝ) - k)) =
      (1 / √(((k : ℝ) / n) * (1 - (k : ℝ) / n))) * (1 / n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hnk0 : (0 : ℝ) < (n : ℝ) - k := sub_pos.2 (Nat.cast_lt.2 hkn)
  have heq : ((k : ℝ) / n) * (1 - (k : ℝ) / n) = (k * ((n : ℝ) - k)) / n ^ 2 := by
    field_simp [hn.ne']
  rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq hn.le]
  field_simp [hn.ne', (Real.sqrt_pos.2 (mul_pos hk0 hnk0)).ne']

/-- Left-half mean-value comparison for `F t = arcsin (2t - 1)` when `2 k ≤ n`. -/
private lemma inv_sqrt_le_arcsin_sub_left {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hle : 2 * k ≤ n) :
    (1 : ℝ) / √((k : ℝ) * ((n : ℝ) - k)) ≤
      Real.arcsin (2 * ((k : ℝ) / n) - 1) - Real.arcsin (2 * (((k - 1 : ℕ) : ℝ) / n) - 1) := by
  let F : ℝ → ℝ := fun t ↦ Real.arcsin (2 * t - 1)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hab : ((k - 1 : ℕ) : ℝ) / n < (k : ℝ) / n :=
    div_lt_div_of_pos_right (Nat.cast_lt.2 (by omega)) hn
  have hFcont : Continuous F := Real.continuous_arcsin.comp (by fun_prop)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun t ↦ 1 / √(t * (1 - t))) hab
    hFcont.continuousOn fun t ht ↦ hasDerivAt_arcsin_two_mul_sub_one
      ⟨lt_of_le_of_lt (by positivity) ht.1,
        ht.2.trans_le (div_le_one_of_le₀ (Nat.cast_le.2 hkn.le) hn.le)⟩
  have hdiff : (k : ℝ) / n - ((k - 1 : ℕ) : ℝ) / n = 1 / n := by
    rw [Nat.cast_sub hk1, Nat.cast_one]; ring
  have hkn2 : (k : ℝ) / n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn two_pos]; exact_mod_cast (by omega : k * 2 ≤ 1 * n)
  have hmono : c * (1 - c) ≤ ((k : ℝ) / n) * (1 - (k : ℝ) / n) := by nlinarith [hc.1, hc.2, hkn2]
  have hc0 : 0 < c * (1 - c) := mul_pos (lt_of_le_of_lt (by positivity) hc.1)
    (sub_pos.2 (hc.2.trans_le (div_le_one_of_le₀ (Nat.cast_le.2 hkn.le) hn.le)))
  have hinv : 1 / √(((k : ℝ) / n) * (1 - (k : ℝ) / n)) ≤ 1 / √(c * (1 - c)) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.2 hc0) (Real.sqrt_le_sqrt hmono)
  have hinc : 1 / √(c * (1 - c)) * ((k : ℝ) / n - ((k - 1 : ℕ) : ℝ) / n) =
      F ((k : ℝ) / n) - F (((k - 1 : ℕ) : ℝ) / n) := (eq_div_iff (sub_pos.2 hab).ne').1 hslope
  rw [inv_sqrt_mul_sub_eq_step hk1 hkn, ← hdiff, ← hinc]
  exact mul_le_mul_of_nonneg_right hinv (sub_pos.2 hab).le

/-- Right-half mean-value comparison for `F t = arcsin (2t - 1)` when `n ≤ 2 k`. -/
private lemma inv_sqrt_le_arcsin_sub_right {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hge : n ≤ 2 * k) :
    (1 : ℝ) / √((k : ℝ) * ((n : ℝ) - k)) ≤
      Real.arcsin (2 * (((k + 1 : ℕ) : ℝ) / n) - 1) - Real.arcsin (2 * ((k : ℝ) / n) - 1) := by
  let F : ℝ → ℝ := fun t ↦ Real.arcsin (2 * t - 1)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hab : (k : ℝ) / n < ((k + 1 : ℕ) : ℝ) / n :=
    div_lt_div_of_pos_right (Nat.cast_lt.2 (Nat.lt_succ_self k)) hn
  have hFcont : Continuous F := Real.continuous_arcsin.comp (by fun_prop)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun t ↦ 1 / √(t * (1 - t))) hab
    hFcont.continuousOn fun t ht ↦ hasDerivAt_arcsin_two_mul_sub_one
      ⟨lt_of_le_of_lt (by positivity) ht.1,
        ht.2.trans_le (div_le_one_of_le₀ (Nat.cast_le.2 hkn) hn.le)⟩
  have hdiff : ((k + 1 : ℕ) : ℝ) / n - (k : ℝ) / n = 1 / n := by push_cast; ring
  have hkn2 : 1 / 2 ≤ (k : ℝ) / n := by
    rw [div_le_div_iff₀ two_pos hn]; exact_mod_cast (by omega : 1 * n ≤ k * 2)
  have hmono : c * (1 - c) ≤ ((k : ℝ) / n) * (1 - (k : ℝ) / n) := by nlinarith [hc.1, hc.2, hkn2]
  have hc0 : 0 < c * (1 - c) := mul_pos (lt_of_le_of_lt (by positivity) hc.1)
    (sub_pos.2 (hc.2.trans_le (div_le_one_of_le₀ (Nat.cast_le.2 hkn) hn.le)))
  have hinv : 1 / √(((k : ℝ) / n) * (1 - (k : ℝ) / n)) ≤ 1 / √(c * (1 - c)) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.2 hc0) (Real.sqrt_le_sqrt hmono)
  have hinc : 1 / √(c * (1 - c)) * (((k + 1 : ℕ) : ℝ) / n - (k : ℝ) / n) =
      F (((k + 1 : ℕ) : ℝ) / n) - F ((k : ℝ) / n) := (eq_div_iff (sub_pos.2 hab).ne').1 hslope
  rw [inv_sqrt_mul_sub_eq_step hk1 hkn, ← hdiff, ← hinc]
  exact mul_le_mul_of_nonneg_right hinv (sub_pos.2 hab).le

/-- Integral comparison bound: `∑_{k=1}^{n-1} 1 / √(k (n - k)) ≤ π`. -/
private lemma sum_inv_sqrt_mul_sub_le_pi (n : ℕ) :
    ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / √((k : ℝ) * ((n : ℝ) - k)) ≤ Real.pi := by
  by_cases hn2 : n < 2
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; exact Real.pi_pos.le
  push Not at hn2
  let F : ℝ → ℝ := fun t ↦ Real.arcsin (2 * t - 1)
  set m := n / 2
  have hm1 : 1 ≤ m + 1 := by omega
  have hmn : m + 1 ≤ n := by omega
  rw [← Finset.sum_Ico_consecutive _ hm1 hmn]
  have hleft : ∑ k ∈ Finset.Ico 1 (m + 1), (1 : ℝ) / √((k : ℝ) * ((n : ℝ) - k)) ≤
      F ((m : ℝ) / n) - F 0 := by
    calc _ ≤ ∑ k ∈ Finset.Ico 1 (m + 1), (F ((k : ℝ) / n) - F (((k - 1 : ℕ) : ℝ) / n)) :=
          Finset.sum_le_sum fun k hk ↦ by
            have hk' := Finset.mem_Ico.1 hk
            exact inv_sqrt_le_arcsin_sub_left hk'.1 (by omega) (by omega)
      _ = ∑ j ∈ Finset.range m, (F (((j + 1 : ℕ) : ℝ) / n) - F ((j : ℝ) / n)) := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun j _ ↦ by
            rw [Nat.add_comm 1 j, Nat.add_sub_cancel]
      _ = F ((m : ℝ) / n) - F 0 := by
          rw [Finset.sum_range_sub (fun j ↦ F ((j : ℝ) / n))]; simp
  have hright : ∑ k ∈ Finset.Ico (m + 1) n, (1 : ℝ) / √((k : ℝ) * ((n : ℝ) - k)) ≤
      F 1 - F (((m + 1 : ℕ) : ℝ) / n) := by
    calc _ ≤ ∑ k ∈ Finset.Ico (m + 1) n, (F (((k + 1 : ℕ) : ℝ) / n) - F ((k : ℝ) / n)) :=
          Finset.sum_le_sum fun k hk ↦ by
            have hk' := Finset.mem_Ico.1 hk
            exact inv_sqrt_le_arcsin_sub_right (by omega) hk'.2 (by omega)
      _ = ∑ j ∈ Finset.range (n - (m + 1)),
            (F (((m + 1 + (j + 1) : ℕ) : ℝ) / n) - F (((m + 1 + j : ℕ) : ℝ) / n)) := by
          rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_assoc]
      _ = F ((n : ℝ) / n) - F (((m + 1 : ℕ) : ℝ) / n) := by
          rw [Finset.sum_range_sub (fun j ↦ F (((m + 1 + j : ℕ) : ℝ) / n)),
            Nat.add_sub_of_le hmn, add_zero]
      _ = F 1 - F (((m + 1 : ℕ) : ℝ) / n) := by
          rw [div_self (Nat.cast_ne_zero.2 (by omega : n ≠ 0))]
  have hmono : F ((m : ℝ) / n) ≤ F (((m + 1 : ℕ) : ℝ) / n) := by
    apply Real.arcsin_le_arcsin
    have : (m : ℝ) / n ≤ ((m + 1 : ℕ) : ℝ) / n :=
      div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.le_succ m)) (Nat.cast_nonneg n)
    linarith
  have hF0 : F 0 = -(Real.pi / 2) := by simp [F]
  have hF1 : F 1 = Real.pi / 2 := by simp [F]; norm_num
  linarith

/-- Stirling estimate on each interior term of Maurer's combinatorial sum. -/
private lemma choose_mul_pow_le_stirling {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) ≤
      exp (1 / (12 * n)) * √(n / (2 * Real.pi)) * (1 / √((k : ℝ) * ((n : ℝ) - k))) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hnk0 : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.2 (by omega)
  have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hkn.le
  have hchoose : (n.choose k : ℝ) = (n ! : ℝ) / ((k ! : ℝ) * ((n - k)! : ℝ)) := by
    rw [eq_div_iff (by positivity), ← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn.le
  have hpow : ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) =
      ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) / (n : ℝ) ^ n := by
    have h1 : 1 - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n := by rw [hnk_cast]; field_simp [hn0.ne']
    rw [h1, div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hkn.le]
  have hfrac : (n ! : ℝ) / ((k ! : ℝ) * ((n - k)! : ℝ)) ≤
      (√(2 * Real.pi * n) * (n / exp 1) ^ n * exp (1 / (12 * n))) /
        ((√(2 * Real.pi * k) * (k / exp 1) ^ k) *
          (√(2 * Real.pi * (n - k : ℕ)) * ((n - k : ℕ) / exp 1) ^ (n - k))) :=
    div_le_div₀ (by positivity) (factorial_le_stirling_mul_exp (by omega)) (by positivity)
      (mul_le_mul (Stirling.le_factorial_stirling k) (Stirling.le_factorial_stirling (n - k))
        (by positivity) (by positivity))
  have hmul := mul_le_mul_of_nonneg_right hfrac
    (by positivity : 0 ≤ ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) / (n : ℝ) ^ n)
  calc (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k)
      = (n ! : ℝ) / ((k ! : ℝ) * ((n - k)! : ℝ)) *
          (((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) / (n : ℝ) ^ n) := by
        rw [hchoose, mul_assoc, hpow]
    _ ≤ _ := hmul
    _ = exp (1 / (12 * n)) * √(n / (2 * Real.pi)) * (1 / √((k : ℝ) * ((n : ℝ) - k))) := by
        have he_cancel : (exp 1) ^ k * (exp 1) ^ (n - k) = (exp 1) ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hkn.le]
        have hsq1 : √(2 * Real.pi * n) = √(2 * Real.pi) * √n := Real.sqrt_mul (by positivity) _
        have hsq2 : √(2 * Real.pi * k) = √(2 * Real.pi) * √k := Real.sqrt_mul (by positivity) _
        have hsq3 : √(2 * Real.pi * (n - k : ℕ)) = √(2 * Real.pi) * √(n - k : ℕ) :=
          Real.sqrt_mul (by positivity) _
        rw [hsq1, hsq2, hsq3, Real.sqrt_div hn0.le, ← hnk_cast, Real.sqrt_mul hk0.le,
          div_pow, div_pow, div_pow]
        field_simp [hn0.ne', hk0.ne', hnk0.ne', (Real.exp_pos 1).ne',
          (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2 * Real.pi)).ne',
          (Real.sqrt_pos.2 hk0).ne', (Real.sqrt_pos.2 hnk0).ne']
        rw [← he_cancel]

/-- Numerical comparison for `n ≥ 8`: `exp (1 / (12 n)) √(π n / 2) + 2 ≤ 2 √n`. -/
private lemma exp_mul_sqrt_pi_add_two_le {n : ℕ} (hn8 : 8 ≤ n) :
    exp (1 / (12 * n)) * √(Real.pi * n / 2) + 2 ≤ 2 * √n := by
  have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hsqrtn : (0 : ℝ) < √n := Real.sqrt_pos.2 (by linarith)
  have hexp : exp (1 / (12 * (n : ℝ))) ≤ 96 / 95 := by
    have h1 : 1 / (12 * (n : ℝ)) ≤ 1 / 96 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : (95 : ℝ) / 96 ≤ exp (-(1 / 96 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 96 : ℝ))]
    calc exp (1 / (12 * (n : ℝ))) ≤ exp (1 / 96) := Real.exp_le_exp.2 h1
      _ = (exp (-(1 / 96 : ℝ)))⁻¹ := by rw [Real.exp_neg, inv_inv]
      _ ≤ ((95 : ℝ) / 96)⁻¹ := inv_anti₀ (by norm_num) h2
      _ = 96 / 95 := by norm_num
  have hpi : √(Real.pi / 2) ≤ 1.255 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩
  have h2 : (2 : ℝ) ≤ 0.71 * √n := by
    have h8 : (2 / 0.71 : ℝ) ≤ √n := by rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
    linarith
  have hsplit : √(Real.pi * n / 2) = √(Real.pi / 2) * √n := by
    rw [show Real.pi * n / 2 = (Real.pi / 2) * n by ring, Real.sqrt_mul (by positivity)]
  rw [hsplit]
  have hprod : exp (1 / (12 * (n : ℝ))) * √(Real.pi / 2) ≤ 1.27 :=
    (mul_le_mul hexp hpi (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num)
  nlinarith

/-- **Maurer's combinatorial sum bound.** For every `n ≠ 0`,
`∑_{k=0}^n C(n, k) (k / n)^k (1 - k / n)^(n - k) ≤ 2 √n`, with equality at `n = 1`. -/
theorem sum_choose_mul_pow_le_two_mul_sqrt {n : ℕ} (hn : n ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) ≤ 2 * √n := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  by_cases hn8 : 8 ≤ n
  · have hsplit : ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) =
        2 + ∑ k ∈ Finset.Ico 1 n,
          (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) := by
      rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (by omega : 0 < n),
        div_self hnR]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.cast_zero, zero_div,
        pow_zero, one_pow, sub_zero, sub_self, Nat.sub_self, mul_one, Nat.sub_zero]
      ring
    rw [hsplit]
    have hsum : ∑ k ∈ Finset.Ico 1 n,
        (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) ≤
        exp (1 / (12 * n)) * √(n / (2 * Real.pi)) * Real.pi := by
      calc _ ≤ ∑ k ∈ Finset.Ico 1 n,
              exp (1 / (12 * n)) * √(n / (2 * Real.pi)) * (1 / √((k : ℝ) * ((n : ℝ) - k))) :=
            Finset.sum_le_sum fun k hk ↦
              choose_mul_pow_le_stirling (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2
        _ = exp (1 / (12 * n)) * √(n / (2 * Real.pi)) *
              ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / √((k : ℝ) * ((n : ℝ) - k)) := by
            rw [← Finset.mul_sum]
        _ ≤ exp (1 / (12 * n)) * √(n / (2 * Real.pi)) * Real.pi :=
            mul_le_mul_of_nonneg_left (sum_inv_sqrt_mul_sub_le_pi n) (by positivity)
    have hpi_eq : √((n : ℝ) / (2 * Real.pi)) * Real.pi = √(Real.pi * n / 2) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [Real.pi_pos.ne']
    calc 2 + ∑ k ∈ Finset.Ico 1 n,
            (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k)
        ≤ exp (1 / (12 * n)) * √(Real.pi * n / 2) + 2 := by
          linarith [show exp (1 / (12 * n)) * √(n / (2 * Real.pi)) * Real.pi =
            exp (1 / (12 * n)) * √(Real.pi * n / 2) by rw [mul_assoc, hpi_eq]]
      _ ≤ 2 * √n := exp_mul_sqrt_pi_add_two_le hn8
  · refine (sq_le_sq₀ (Finset.sum_nonneg fun k hk ↦ ?_) (by positivity)).1 ?_
    · have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have h1 : 0 ≤ 1 - (k : ℝ) / n :=
        sub_nonneg.2 (div_le_one_of_le₀ (Nat.cast_le.2 hk') (Nat.cast_nonneg n))
      positivity
    · rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hlt : n ≤ 7 := by omega
      have hpos : 1 ≤ n := Nat.pos_of_ne_zero hn
      interval_cases n <;> norm_num [Finset.sum_range_succ, Nat.choose]

/-! ### Cube-vertex convexity and Maurer's exponential moment inequality -/

/-- A convex function of a sum of `[0, 1]` coordinates is bounded by its Bernoulli mixture. -/
private lemma convexOn_add_sum_le_bool_sum :
    ∀ (n : ℕ) {a : ℝ} {f : ℝ → ℝ},
      ConvexOn ℝ (Icc a (a + n)) f → ∀ x : Fin n → ℝ, (∀ i, x i ∈ Icc 0 1) →
        f (a + ∑ i, x i) ≤
          ∑ b : Fin n → Bool,
            (∏ i, if b i then x i else 1 - x i) * f (a + ∑ i, if b i then (1 : ℝ) else 0)
  | 0, a, f, _, x, _ => by
      simp
  | n + 1, a, f, hf, x, hx => by
      set s := ∑ i : Fin n, x i.succ
      have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ (hx i.succ).1
      have hsn : s ≤ n :=
        (Finset.sum_le_sum fun i _ ↦ (hx i.succ).2).trans (by simp)
      have hconv := hf.2 (x := a + s) (y := a + 1 + s) ⟨by linarith, by push_cast; linarith⟩
        ⟨by linarith, by push_cast; linarith⟩ (sub_nonneg.2 (hx 0).2) (hx 0).1 (by ring)
      simp only [smul_eq_mul] at hconv
      have harg : (1 - x 0) * (a + s) + x 0 * (a + 1 + s) = a + ∑ i : Fin (n + 1), x i := by
        rw [Fin.sum_univ_succ]; ring
      rw [harg] at hconv
      have hih0 := convexOn_add_sum_le_bool_sum n
        (hf.subset (Icc_subset_Icc_right (by push_cast; linarith)) (convex_Icc _ _))
        (fun i ↦ x i.succ) (fun i ↦ hx i.succ)
      have hih1 := convexOn_add_sum_le_bool_sum n (a := a + 1)
        (hf.subset (Icc_subset_Icc (by linarith) (by push_cast; linarith)) (convex_Icc _ _))
        (fun i ↦ x i.succ) (fun i ↦ hx i.succ)
      have hstep := hconv.trans (add_le_add
        (mul_le_mul_of_nonneg_left hih0 (sub_nonneg.2 (hx 0).2))
        (mul_le_mul_of_nonneg_left hih1 (hx 0).1))
      refine hstep.trans_eq ?_
      rw [Finset.mul_sum, Finset.mul_sum,
        ← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) ↦ Bool) _ _ (fun _ ↦ rfl),
        Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      congr 1 <;> refine Finset.sum_congr rfl fun b _ ↦ ?_
      · simp [Fin.consEquiv, Fin.prod_univ_succ, Fin.sum_univ_succ, mul_assoc, add_assoc]
      · simp [Fin.consEquiv, Fin.prod_univ_succ, Fin.sum_univ_succ, mul_assoc]

/-- Evaluating the Bernoulli-weighted `exp (n * klBin (k / n) μ)` cancels all `μ` dependence. -/
private lemma bernoulli_mul_exp_klBin_eq {n k : ℕ} (hn : n ≠ 0) (hk : k ≤ n) {μ : ℝ}
    (hμ : μ ∈ Ioo 0 1) :
    μ ^ k * (1 - μ) ^ (n - k) * exp (n * klBin ((k : ℝ) / n) μ) =
      ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have h1μ : 0 < 1 - μ := sub_pos.2 hμ.2
  have hnk : (n : ℝ) * (1 - (k : ℝ) / n) = ((n - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk]; field_simp [hn0.ne']
  have hmul : (n : ℝ) * klBin ((k : ℝ) / n) μ =
      (k : ℝ) * log (((k : ℝ) / n) / μ) +
        ((n - k : ℕ) : ℝ) * log ((1 - (k : ℝ) / n) / (1 - μ)) := by
    rw [klBin_def, mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hn0.ne', hnk]
  rw [hmul, Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul]
  have hterm1 : μ ^ k * (exp (log (((k : ℝ) / n) / μ))) ^ k = ((k : ℝ) / n) ^ k := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rw [Real.exp_log (div_pos (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0)) hn0) hμ.1),
        ← mul_pow, mul_div_cancel₀ _ hμ.1.ne']
  have hterm2 : (1 - μ) ^ (n - k) * (exp (log ((1 - (k : ℝ) / n) / (1 - μ)))) ^ (n - k) =
      (1 - (k : ℝ) / n) ^ (n - k) := by
    rcases eq_or_ne k n with rfl | hkn
    · simp
    · have hpos : 0 < 1 - (k : ℝ) / n :=
        sub_pos.2 ((div_lt_one hn0).2 (Nat.cast_lt.2 (lt_of_le_of_ne hk hkn)))
      rw [Real.exp_log (div_pos hpos h1μ), ← mul_pow, mul_div_cancel₀ _ h1μ.ne']
  calc μ ^ k * (1 - μ) ^ (n - k) *
        (exp (log (((k : ℝ) / n) / μ)) ^ k * exp (log ((1 - (k : ℝ) / n) / (1 - μ))) ^ (n - k))
      = (μ ^ k * exp (log (((k : ℝ) / n) / μ)) ^ k) *
          ((1 - μ) ^ (n - k) * exp (log ((1 - (k : ℝ) / n) / (1 - μ))) ^ (n - k)) := by ring
    _ = ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) := by rw [hterm1, hterm2]

/-- Grouping the sum over `b : Fin n → Bool` by the number of `true` coordinates gives Maurer's
combinatorial sum. -/
private lemma sum_bool_bernoulli_exp_klBin_eq {n : ℕ} (hn : n ≠ 0) {μ : ℝ} (hμ : μ ∈ Ioo 0 1) :
    ∑ b : Fin n → Bool,
        (∏ i, if b i then μ else 1 - μ) *
          exp (n * klBin ((∑ i, if b i then (1 : ℝ) else 0) / n) μ) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) := by
  let count (b : Fin n → Bool) : ℕ := (Finset.univ.filter fun i ↦ b i = true).card
  have hterm (b : Fin n → Bool) :
      (∏ i, if b i then μ else 1 - μ) *
        exp (n * klBin ((∑ i, if b i then (1 : ℝ) else 0) / n) μ) =
      ((count b : ℝ) / n) ^ count b * (1 - (count b : ℝ) / n) ^ (n - count b) := by
    have hk : count b ≤ n := (Finset.card_filter_le _ _).trans (by simp)
    have hsum : (∑ i : Fin n, if b i then (1 : ℝ) else 0) = count b := by
      simp [count, Finset.sum_boole]
    have hprod : (∏ i : Fin n, if b i then μ else 1 - μ) =
        μ ^ count b * (1 - μ) ^ (n - count b) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      congr 2
      have hcomp : (Finset.univ.filter fun i : Fin n ↦ ¬ b i = true).card + count b = n := by
        simpa [count, add_comm] using
          Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
            (p := fun i ↦ b i = true)
      omega
    rw [hsum, hprod, bernoulli_mul_exp_klBin_eq hn hk hμ]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1)) (g := count) (fun b _ ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun b hb ↦ by rw [(Finset.mem_filter.1 hb).2], Finset.sum_const,
    nsmul_eq_mul, mul_assoc]
  congr 1
  have hcard : (Finset.univ.filter fun b : Fin n → Bool ↦ count b = k).card = n.choose k := by
    let e : (Fin n → Bool) ≃ Finset (Fin n) :=
      { toFun := fun b ↦ Finset.univ.filter fun i ↦ b i = true
        invFun := fun s i ↦ decide (i ∈ s)
        left_inv := fun b ↦ funext fun i ↦ by cases h : b i <;> simp [h]
        right_inv := fun s ↦ by ext i; simp }
    have h1 : (Finset.univ.filter fun b : Fin n → Bool ↦ count b = k).card =
        ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
      refine Finset.card_bij (fun b _ ↦ e b) (fun b hb ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
        (fun s hs ↦ ⟨e.symm s, ?_, e.apply_symm_apply s⟩)
      · exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (Finset.mem_filter.1 hb).2⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [count, e] using (Finset.mem_powersetCard.1 hs).2
    rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast hcard

/-- The exponential of `n * klBin (t / n) μ` is convex in `t ∈ [0, n]` for `μ ∈ (0, 1)`. -/
private lemma convexOn_exp_mul_klBin_div {n : ℕ} (hn : n ≠ 0) {μ : ℝ} (hμ : μ ∈ Ioo 0 1) :
    ConvexOn ℝ (Icc (0 : ℝ) (0 + n)) fun t ↦ exp (n * klBin (t / n) μ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hkl : ConvexOn ℝ (Icc (0 : ℝ) 1) fun a ↦ klBin a μ := by
    refine ⟨convex_Icc 0 1, fun a₁ ha₁ a₂ ha₂ s t hs ht hst ↦ ?_⟩
    have h := convexOn_klBin.2 (x := (a₁, μ)) (y := (a₂, μ))
      (Or.inl ⟨ha₁, hμ⟩) (Or.inl ⟨ha₂, hμ⟩) hs ht hst
    simpa [smul_eq_mul, ← add_mul, hst] using h
  refine ⟨convex_Icc _ _, fun t₁ ht₁ t₂ ht₂ s t hs ht hst ↦ ?_⟩
  have hm (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (0 + n)) : u / n ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hu.1 hn0.le, div_le_one_of_le₀ (by linarith [hu.2]) hn0.le⟩
  have h1 := hkl.2 (hm t₁ ht₁) (hm t₂ ht₂) hs ht hst
  simp only [smul_eq_mul] at h1 ⊢
  rw [show (s * t₁ + t * t₂) / n = s * (t₁ / n) + t * (t₂ / n) by ring]
  calc exp ((n : ℝ) * klBin (s * (t₁ / n) + t * (t₂ / n)) μ)
      ≤ exp (s * ((n : ℝ) * klBin (t₁ / n) μ) + t * ((n : ℝ) * klBin (t₂ / n) μ)) :=
        Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left h1 hn0.le])
    _ ≤ s * exp ((n : ℝ) * klBin (t₁ / n) μ) + t * exp ((n : ℝ) * klBin (t₂ / n) μ) := by
        simpa [smul_eq_mul] using convexOn_exp.2 (mem_univ _) (mem_univ _) hs ht hst

/-- A nonempty finite product of the zero measure is zero. -/
private lemma pi_zero_eq_zero {Z : Type*} [MeasurableSpace Z] {n : ℕ} (hn : n ≠ 0) :
    Measure.pi (fun _ : Fin n ↦ (0 : Measure Z)) = 0 := by
  rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
  simp [zero_pow hn]

/-- For a `[0, 1]`-valued variable whose mean is `0` or `1`, the empirical mean agrees with the
mean almost surely under `Pⁿ`. -/
private lemma ae_emp_eq_mean_of_mean_eq_zero_or_one {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {g : Z → ℝ} (hg : AEMeasurable g P)
    (hg01 : ∀ᵐ z ∂P, g z ∈ Icc 0 1) {n : ℕ} (hn : n ≠ 0)
    (hμ : ∫ z, g z ∂P = 0 ∨ ∫ z, g z ∂P = 1) :
    ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P), (∑ i, g (S i)) / n = ∫ z, g z ∂P := by
  have hint : Integrable g P := .of_mem_Icc 0 1 hg hg01
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hae_coord : ∀ᵐ z ∂P, g z = ∫ w, g w ∂P := by
    rcases hμ with h0 | h1
    · rw [h0]
      exact (integral_eq_zero_iff_of_nonneg_ae (hg01.mono fun _ h ↦ h.1) hint).1 h0
    · rw [h1]
      have hsub : ∫ z, (1 - g z) ∂P = 0 := by
        rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul, h1,
          sub_self]
      have h0 := (integral_eq_zero_iff_of_nonneg_ae (hg01.mono fun _ h ↦ sub_nonneg.2 h.2)
        ((integrable_const 1).sub hint)).1 hsub
      exact h0.mono fun z hz ↦ by dsimp at hz; linarith
  have hae_pi : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P), ∀ i : Fin n, g (S i) = ∫ w, g w ∂P :=
    ae_all_iff.2 fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving.ae hae_coord
  filter_upwards [hae_pi] with S hS
  simp [hS, mul_div_cancel_left₀ _ hnR]

/-- Core case of Maurer's inequality for a measurable `[0, 1]`-valued function whose mean lies in
`(0, 1)`. -/
private lemma lintegral_exp_mul_klBin_le_of_mem_Ioo {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {g : Z → ℝ} (hg : Measurable g)
    (hg01 : ∀ z, g z ∈ Icc 0 1) {n : ℕ} (hn : n ≠ 0) (hμ : ∫ z, g z ∂P ∈ Ioo 0 1) :
    ∫⁻ S, ENNReal.ofReal (exp (n * klBin ((∑ i, g (S i)) / n) (∫ z, g z ∂P)))
        ∂(Measure.pi fun _ : Fin n ↦ P) ≤ ENNReal.ofReal (2 * √n) := by
  set μ := ∫ z, g z ∂P
  set Pn := Measure.pi fun _ : Fin n ↦ P
  have hpt (S : Fin n → Z) :
      exp (n * klBin ((∑ i, g (S i)) / n) μ) ≤
        ∑ b : Fin n → Bool,
          (∏ i, if b i then g (S i) else 1 - g (S i)) *
            exp (n * klBin ((∑ i, if b i then (1 : ℝ) else 0) / n) μ) := by
    simpa only [zero_add] using
      convexOn_add_sum_le_bool_sum n (convexOn_exp_mul_klBin_div hn hμ)
        (fun i ↦ g (S i)) (fun i ↦ hg01 (S i))
  have hint_g : Integrable g P := .of_mem_Icc 0 1 hg.aemeasurable (ae_of_all _ hg01)
  have hint_term (b : Fin n → Bool) :
      Integrable (fun S : Fin n → Z ↦ (∏ i, if b i then g (S i) else 1 - g (S i)) *
        exp (n * klBin ((∑ i, if b i then (1 : ℝ) else 0) / n) μ)) Pn := by
    refine Integrable.mul_const ?_ _
    refine Integrable.fintype_prod_dep (f := fun i z ↦ if b i then g z else 1 - g z) fun i ↦ ?_
    cases b i
    · exact (integrable_const 1).sub hint_g
    · exact hint_g
  have hint_lhs : Integrable (fun S : Fin n → Z ↦ exp (n * klBin ((∑ i, g (S i)) / n) μ)) Pn := by
    refine Integrable.mono' (integrable_finsetSum _ fun b _ ↦ hint_term b) ?_
      (ae_of_all _ fun S ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt S)
    have hmeas : Measurable (fun S : Fin n → Z ↦ exp (n * klBin ((∑ i, g (S i)) / n) μ)) := by
      simp_rw [klBin_def]; fun_prop
    exact hmeas.aestronglyMeasurable
  rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∫ S, exp (n * klBin ((∑ i, g (S i)) / n) μ) ∂Pn
      ≤ ∫ S, ∑ b : Fin n → Bool, (∏ i, if b i then g (S i) else 1 - g (S i)) *
            exp (n * klBin ((∑ i, if b i then (1 : ℝ) else 0) / n) μ) ∂Pn :=
        integral_mono hint_lhs (integrable_finsetSum _ fun b _ ↦ hint_term b) hpt
    _ = ∑ b : Fin n → Bool, (∏ i, if b i then μ else 1 - μ) *
          exp (n * klBin ((∑ i, if b i then (1 : ℝ) else 0) / n) μ) := by
        rw [integral_finsetSum _ fun b _ ↦ hint_term b]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [integral_mul_const,
          integral_fintype_prod_eq_prod (fun i z ↦ if b i then g z else 1 - g z)]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        cases b i
        · simp [integral_sub (integrable_const 1) hint_g, μ]
        · simp [μ]
    _ = ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) :=
        sum_bool_bernoulli_exp_klBin_eq hn hμ
    _ ≤ 2 * √n := sum_choose_mul_pow_le_two_mul_sqrt hn

/-- Maurer's inequality in the measurable `[0, 1]`-valued case (all means in `[0, 1]`). -/
private lemma lintegral_exp_mul_klBin_le_of_measurable {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {g : Z → ℝ} (hg : Measurable g)
    (hg01 : ∀ z, g z ∈ Icc 0 1) {n : ℕ} (hn : n ≠ 0) :
    ∫⁻ S, ENNReal.ofReal (exp (n * klBin ((∑ i, g (S i)) / n) (∫ z, g z ∂P)))
        ∂(Measure.pi fun _ : Fin n ↦ P) ≤ ENNReal.ofReal (2 * √n) := by
  have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * √n) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by
      have : (1 : ℝ) ≤ √n := Real.one_le_sqrt.2 (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn))
      linarith)
  have hμ01 : ∫ z, g z ∂P ∈ Icc 0 1 := by
    simpa only [risk_def] using
      risk_mem_Icc (P := P) (ℓ := fun _ : Unit ↦ g) (θ := ()) (ae_of_all _ hg01)
  rcases hμ01.1.eq_or_lt with h0 | h0
  · have hae := ae_emp_eq_mean_of_mean_eq_zero_or_one P hg.aemeasurable
      (ae_of_all _ hg01) hn (Or.inl h0.symm)
    rw [lintegral_congr_ae (g := fun _ ↦ (1 : ℝ≥0∞)) (hae.mono fun S hS ↦ by simp [hS])]
    simpa using h1_le
  rcases hμ01.2.eq_or_lt with h1 | h1
  · have hae := ae_emp_eq_mean_of_mean_eq_zero_or_one P hg.aemeasurable
      (ae_of_all _ hg01) hn (Or.inr h1)
    rw [lintegral_congr_ae (g := fun _ ↦ (1 : ℝ≥0∞)) (hae.mono fun S hS ↦ by simp [hS])]
    simpa using h1_le
  exact lintegral_exp_mul_klBin_le_of_mem_Ioo P hg hg01 hn ⟨h0, h1⟩

/-- **Maurer's inequality.** For any zero or probability measure `P`, any function `g : Z → ℝ`
taking values in `[0, 1]` almost everywhere, and any sample size `n ≠ 0`,
`∫⁻ S, ENNReal.ofReal (exp (n * klBin ((∑ i, g (S i)) / n) (∫ z, g z ∂P))) ∂Pⁿ` is at most
`ENNReal.ofReal (2 * √n)`. No measurability hypothesis on `g` is needed: if `g` is not
`AEMeasurable`, its Bochner integral is `0` and `klBin a 0 ≤ 0` on `[0, 1]`, so the integrand is
at most `1 ≤ 2 √n`. -/
theorem lintegral_exp_mul_klBin_le {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsZeroOrProbabilityMeasure P] {g : Z → ℝ} (hg01 : ∀ᵐ z ∂P, g z ∈ Icc 0 1)
    {n : ℕ} (hn : n ≠ 0) :
    ∫⁻ S, ENNReal.ofReal (exp (n * klBin ((∑ i, g (S i)) / n) (∫ z, g z ∂P)))
        ∂(Measure.pi fun _ : Fin n ↦ P) ≤ ENNReal.ofReal (2 * √n) := by
  rcases eq_zero_or_isProbabilityMeasure P with rfl | hP
  · rw [pi_zero_eq_zero hn, lintegral_zero_measure]; simp
  by_cases hg : AEMeasurable g P
  · set g' : Z → ℝ := fun z ↦ max 0 (min 1 (hg.mk g z))
    have hg'_meas : Measurable g' := measurable_const.max (measurable_const.min hg.measurable_mk)
    have hg'_01 (z : Z) : g' z ∈ Icc 0 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hg_eq : g =ᵐ[P] g' := by
      filter_upwards [hg.ae_eq_mk, hg01] with z hmk hz
      simp [g', ← hmk, min_eq_right hz.2, max_eq_right hz.1]
    have hpi_eq : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P), ∀ i : Fin n, g (S i) = g' (S i) :=
      ae_all_iff.2 fun i ↦
        (measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving.ae hg_eq
    have hcongr : (fun S : Fin n → Z ↦
          ENNReal.ofReal (exp (n * klBin ((∑ i, g (S i)) / n) (∫ z, g z ∂P)))) =ᵐ[
          Measure.pi fun _ : Fin n ↦ P]
        fun S ↦ ENNReal.ofReal (exp (n * klBin ((∑ i, g' (S i)) / n) (∫ z, g' z ∂P))) :=
      hpi_eq.mono fun S hS ↦ by simp [hS, integral_congr_ae hg_eq]
    rw [lintegral_congr_ae hcongr]
    exact lintegral_exp_mul_klBin_le_of_measurable P hg'_meas hg'_01 hn
  · have hzero : ∫ z, g z ∂P = 0 := integral_undef fun hint ↦ hg hint.aemeasurable
    rw [hzero]
    have hae_pi : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P), ∀ i : Fin n, g (S i) ∈ Icc 0 1 :=
      ae_all_iff.2 fun i ↦
        (measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving.ae hg01
    have hle1 : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P),
        ENNReal.ofReal (exp (n * klBin ((∑ i, g (S i)) / n) 0)) ≤ 1 := by
      filter_upwards [hae_pi] with S hS
      have ha0 : 0 ≤ (∑ i, g (S i)) / n :=
        div_nonneg (Finset.sum_nonneg fun i _ ↦ (hS i).1) (Nat.cast_nonneg n)
      have ha1 : (∑ i, g (S i)) / n ≤ 1 :=
        div_le_one_of_le₀ ((Finset.sum_le_sum fun i _ ↦ (hS i).2).trans (by simp))
          (Nat.cast_nonneg n)
      have hkl : klBin ((∑ i, g (S i)) / n) 0 ≤ 0 := by
        rw [klBin_zero_right]
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ha1)
          (Real.log_nonpos (sub_nonneg.2 ha1) (by linarith))
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hkl))
    refine (lintegral_mono_ae hle1).trans ?_
    simp only [lintegral_const, measure_univ, mul_one]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by
      have : (1 : ℝ) ≤ √n := Real.one_le_sqrt.2 (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn))
      linarith)

/-! ### Binary Pinsker inequality and affine support of `klBin` -/

/-- **Binary Pinsker inequality.** For `a ∈ [0, 1]` and `b ∈ (0, 1)`, `2 (a - b)² ≤ klBin a b`. -/
theorem two_mul_sq_sub_le_klBin {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Ioo 0 1) :
    2 * (a - b) ^ 2 ≤ klBin a b := by
  let μ := bernoulliMeasure true false ⟨a, ha⟩
  let ν := bernoulliMeasure true false ⟨b, Ioo_subset_Icc_self hb⟩
  have hP := two_mul_sq_measureReal_sub_le_klDiv (μ := μ) (ν := ν) (measurableSet_singleton true)
  rw [klDiv_bernoulliMeasure (measurableSet_singleton true) rfl (by decide) ha hb] at hP
  have hμ : μ.real {true} = a := by simp [μ, Measure.real, bernoulliMeasure]
  have hν : ν.real {true} = b := by simp [ν, Measure.real, bernoulliMeasure]
  rw [hμ, hν] at hP
  exact (ENNReal.ofReal_le_ofReal_iff (klBin_nonneg ha hb)).1 hP

/-- **Variational affine lower bound for `klBin`.** For every `(a, b)` in the finite-divergence
domain `([0, 1] × (0, 1)) ∪ {(0, 0), (1, 1)}` and all `u > 0`, `v > 0`,
`a log u + (1 - a) log v + 1 - b u - (1 - b) v ≤ klBin a b`. -/
private lemma affine_support_le_klBin {a b u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hab : (a, b) ∈ Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)}) :
    a * log u + (1 - a) * log v + 1 - b * u - (1 - b) * v ≤ klBin a b := by
  have hlog (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) : x - y ≤ x * log (x / y) := by
    rcases hx.eq_or_lt with rfl | _
    · simp [hy.le]
    · have hkl := mul_nonneg hy.le (klFun_nonneg (div_nonneg hx hy.le))
      rw [klFun] at hkl
      have : y * (x / y * log (x / y) + 1 - x / y) = x * log (x / y) + y - x := by
        field_simp [hy.ne']
      linarith
  rcases hab with ⟨ha, hb⟩ | hdiag
  · have h1 := hlog a (b * u) ha.1 (mul_pos hb.1 hu)
    have h2 := hlog (1 - a) ((1 - b) * v) (sub_nonneg.2 ha.2) (mul_pos (sub_pos.2 hb.2) hv)
    have heq1 : a * log (a / (b * u)) = a * log (a / b) - a * log u := by
      rcases ha.1.eq_or_lt with rfl | ha0
      · simp
      · rw [div_mul_eq_div_div, Real.log_div (div_pos ha0 hb.1).ne' hu.ne']; ring
    have heq2 : (1 - a) * log ((1 - a) / ((1 - b) * v)) =
        (1 - a) * log ((1 - a) / (1 - b)) - (1 - a) * log v := by
      rcases ha.2.eq_or_lt with rfl | ha1
      · simp
      · rw [div_mul_eq_div_div, Real.log_div (div_pos (sub_pos.2 ha1) (sub_pos.2 hb.2)).ne' hv.ne']
        ring
    rw [klBin_def]; linarith
  · rcases hdiag with h | h
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp only [zero_mul, sub_zero, one_mul, zero_add, klBin_self]
      linarith [Real.log_le_sub_one_of_pos hv]
    · rcases Prod.mk.inj (Set.mem_singleton_iff.1 h) with ⟨rfl, rfl⟩
      simp only [one_mul, sub_self, zero_mul, add_zero, sub_zero, klBin_self]
      linarith [Real.log_le_sub_one_of_pos hu]

/-- Pointwise consequence of the affine lower bound: if
`a log u + (1 - a) log v + 1 - b u - (1 - b) v ≤ C` holds for all `u > 0, v > 0`, then
`klBin a b ≤ C` whenever `a ∈ [0, 1]` and `b ∈ (0, 1)`. -/
private lemma klBin_le_of_forall_affine_support_le {a b C : ℝ} (ha : a ∈ Icc 0 1)
    (hb : b ∈ Ioo 0 1)
    (h : ∀ u v : ℝ, 0 < u → 0 < v →
      a * log u + (1 - a) * log v + 1 - b * u - (1 - b) * v ≤ C) :
    klBin a b ≤ C := by
  have hb1 : 0 < 1 - b := sub_pos.2 hb.2
  rcases ha.1.eq_or_lt with rfl | ha0
  · by_contra! hgt
    set ε := (klBin 0 b - C) / (2 * b)
    have hspec := h ε ((1 - b)⁻¹) (div_pos (sub_pos.2 hgt) (mul_pos two_pos hb.1)) (inv_pos.2 hb1)
    have hval : 0 * log ε + (1 - 0) * log (1 - b)⁻¹ + 1 - b * ε - (1 - b) * (1 - b)⁻¹ =
        klBin 0 b - b * ε := by
      rw [klBin_zero_left, Real.log_inv, mul_inv_cancel₀ hb1.ne']; ring
    have hbe : b * ε = (klBin 0 b - C) / 2 := by dsimp [ε]; field_simp [hb.1.ne']
    linarith
  rcases ha.2.eq_or_lt with rfl | ha1
  · by_contra! hgt
    set ε := (klBin 1 b - C) / (2 * (1 - b))
    have hspec := h (b⁻¹) ε (inv_pos.2 hb.1) (div_pos (sub_pos.2 hgt) (mul_pos two_pos hb1))
    have hval : 1 * log b⁻¹ + (1 - 1) * log ε + 1 - b * b⁻¹ - (1 - b) * ε =
        klBin 1 b - (1 - b) * ε := by
      rw [klBin_one_left, Real.log_inv, mul_inv_cancel₀ hb.1.ne']; ring
    have hbe : (1 - b) * ε = (klBin 1 b - C) / 2 := by dsimp [ε]; field_simp [hb1.ne']
    linarith
  have hspec := h (a / b) ((1 - a) / (1 - b)) (div_pos ha0 hb.1) (div_pos (sub_pos.2 ha1) hb1)
  have hval : a * log (a / b) + (1 - a) * log ((1 - a) / (1 - b)) + 1 -
      b * (a / b) - (1 - b) * ((1 - a) / (1 - b)) = klBin a b := by
    rw [klBin_def, mul_div_cancel₀ _ hb.1.ne', mul_div_cancel₀ _ hb1.ne']; ring
  linarith

/-! ### The Seeger–Maurer and McAllester PAC-Bayesian bounds -/

section PACBayes

variable {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z] (P : Measure Z)
  [IsZeroOrProbabilityMeasure P] (π : Measure Θ) [IsProbabilityMeasure π]
  {ℓ : Θ → Z → ℝ} {n : ℕ}

/-- Almost every sample `S` under `Pⁿ` has the property that for `π`-almost every hypothesis `θ`,
`(empiricalRisk ℓ S θ, risk P ℓ θ)` lies in the finite-divergence domain
`([0, 1] × (0, 1)) ∪ {(0, 0), (1, 1)}`. -/
private lemma ae_pi_ae_mem_klBin_domain (hn : n ≠ 0) (hℓ : Measurable (uncurry ℓ))
    (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) :
    ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P), ∀ᵐ θ ∂π,
      (empiricalRisk ℓ S θ, risk P ℓ θ) ∈ Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)} := by
  rcases eq_zero_or_isProbabilityMeasure P with rfl | hP
  · rw [pi_zero_eq_zero hn]; simp
  set Pn := Measure.pi fun _ : Fin n ↦ P
  let D : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)}
  let B : Set ((Fin n → Z) × Θ) := {p | (empiricalRisk ℓ p.1 p.2, risk P ℓ p.2) ∉ D}
  have hD_meas : MeasurableSet D :=
    (measurableSet_Icc.prod measurableSet_Ioo).union
      ((measurableSet_singleton _).union (measurableSet_singleton _))
  have hB_meas : MeasurableSet B :=
    (hD_meas.preimage (((measurable_empiricalRisk hℓ).comp measurable_swap).prodMk
      ((measurable_risk hℓ).comp measurable_snd))).compl
  have hslice (θ : Θ) : Pn {S | (S, θ) ∈ B} = 0 := by
    have hR : risk P ℓ θ ∈ Icc 0 1 := risk_mem_Icc (ae_of_all _ (hb θ))
    rcases hR.1.eq_or_lt with h0 | h0
    · have hae := ae_emp_eq_mean_of_mean_eq_zero_or_one P hℓ.of_uncurry_left.aemeasurable
        (ae_of_all _ (hb θ)) hn (Or.inl (by rw [← risk_def, ← h0]))
      refine measure_mono_null (t := {S | empiricalRisk ℓ S θ ≠ 0}) (fun S hS hEq ↦ ?_) ?_
      · exact hS (Or.inr (Or.inl (Prod.ext hEq h0.symm)))
      · rw [← ae_iff]
        exact hae.mono fun S hS ↦ by
          simpa only [not_not, empiricalRisk_def, ← risk_def, ← h0] using hS
    rcases hR.2.eq_or_lt with h1 | h1
    · have hae := ae_emp_eq_mean_of_mean_eq_zero_or_one P hℓ.of_uncurry_left.aemeasurable
        (ae_of_all _ (hb θ)) hn (Or.inr (by rw [← risk_def, h1]))
      refine measure_mono_null (t := {S | empiricalRisk ℓ S θ ≠ 1}) (fun S hS hEq ↦ ?_) ?_
      · exact hS (Or.inr (Or.inr (Set.mem_singleton_iff.2 (Prod.ext hEq h1))))
      · rw [← ae_iff]
        exact hae.mono fun S hS ↦ by
          simpa only [not_not, empiricalRisk_def, ← risk_def, h1] using hS
    · have hempty : {S | (S, θ) ∈ B} = ∅ := by
        ext S
        simp only [B, D, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        exact Or.inl ⟨⟨empiricalRisk_nonneg (fun z ↦ (hb θ z).1) S,
          empiricalRisk_le_one (fun z ↦ (hb θ z).2) S⟩, h0, h1⟩
      rw [hempty, measure_empty]
  have hprod : (Pn.prod π) B = 0 := by
    rw [Measure.prod_apply_symm hB_meas]
    have hpre (θ : Θ) : Pn ((fun S ↦ (S, θ)) ⁻¹' B) = 0 := hslice θ
    simp [hpre]
  have hae_prod : ∀ᵐ p ∂(Pn.prod π), p ∉ B := by
    rwa [ae_iff, show {p | ¬ p ∉ B} = B by ext; simp]
  exact (Measure.ae_ae_of_ae_prod hae_prod).mono fun S hS ↦
    hS.mono fun θ hθ ↦ not_not.1 hθ

/-- Integrability of the truncated `klBin` exponent under any probability measure `ρ`. -/
private lemma integrable_trunc_klBin (hℓ : Measurable (uncurry ℓ)) {S : Fin n → Z} (K : ℕ)
    {ρ : Measure Θ} [IsProbabilityMeasure ρ] :
    Integrable (fun θ ↦
      min (max 0 (n * klBin (empiricalRisk ℓ S θ) (risk P ℓ θ)) - log (2 * √n)) (K : ℝ)) ρ := by
  have hmeas : Measurable (fun θ ↦
      min (max 0 (n * klBin (empiricalRisk ℓ S θ) (risk P ℓ θ)) - log (2 * √n)) (K : ℝ)) := by
    have hr_m : Measurable (empiricalRisk ℓ S) := (measurable_empiricalRisk hℓ).of_uncurry_right
    have hR_m : Measurable (risk P ℓ) := measurable_risk hℓ
    simp_rw [klBin_def]; fun_prop
  refine .of_bound hmeas.aestronglyMeasurable (max |log (2 * √n)| (K : ℝ)) (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨le_min ?_ ?_, (min_le_right _ _).trans (le_max_right _ _)⟩
  · linarith [le_max_left (0 : ℝ) (n * klBin (empiricalRisk ℓ S θ) (risk P ℓ θ)),
      le_abs_self (log (2 * √n)), le_max_left |log (2 * √n)| (K : ℝ)]
  · linarith [Nat.cast_nonneg (α := ℝ) K, le_max_right |log (2 * √n)| (K : ℝ)]

/-- If `∫ risk dρ = 0` or `1` and `(empiricalRisk, risk)` lies in the finite-divergence domain
`ρ`-almost everywhere, then `∫ empiricalRisk dρ = ∫ risk dρ`. -/
private lemma integral_empiricalRisk_eq_of_integral_risk_eq_zero_or_one
    (hℓ : Measurable (uncurry ℓ)) (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) {S : Fin n → Z}
    {ρ : Measure Θ} [IsProbabilityMeasure ρ]
    (hρ_dom : ∀ᵐ θ ∂ρ,
      (empiricalRisk ℓ S θ, risk P ℓ θ) ∈ Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)})
    (hR : ∫ θ, risk P ℓ θ ∂ρ = 0 ∨ ∫ θ, risk P ℓ θ ∂ρ = 1) :
    ∫ θ, empiricalRisk ℓ S θ ∂ρ = ∫ θ, risk P ℓ θ ∂ρ := by
  have hint_R : Integrable (risk P ℓ) ρ :=
    integrable_risk hℓ fun θ ↦ ae_of_all _ (norm_le_one_of_mem_Icc hb θ)
  rcases hR with hR0 | hR1
  · have hRae : ∀ᵐ θ ∂ρ, risk P ℓ θ = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun θ ↦ risk_nonneg (ae_of_all _ fun z ↦ (hb θ z).1)) hint_R).1 hR0
    have hrae : ∀ᵐ θ ∂ρ, empiricalRisk ℓ S θ = 0 := by
      filter_upwards [hRae, hρ_dom] with θ hθ0 hθd
      rcases hθd with ⟨_, h0, _⟩ | hdiag
      · exact absurd hθ0 h0.ne'
      · rcases hdiag with h | h
        · exact (Prod.mk.inj h).1
        · exact absurd (hθ0.symm.trans (Prod.mk.inj (Set.mem_singleton_iff.1 h)).2) zero_ne_one
    rw [integral_congr_ae hrae, integral_zero, hR0]
  · have hsub0 : ∫ θ, (1 - risk P ℓ θ) ∂ρ = 0 := by
      rw [integral_sub (integrable_const 1) hint_R, integral_const, probReal_univ, one_smul,
        hR1, sub_self]
    have hRae : ∀ᵐ θ ∂ρ, risk P ℓ θ = 1 :=
      ((integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun θ ↦ sub_nonneg.2 (risk_le_one (ae_of_all _ fun z ↦ (hb θ z).2)))
        ((integrable_const 1).sub hint_R)).1 hsub0).mono fun θ hθ ↦ by dsimp at hθ; linarith
    have hrae : ∀ᵐ θ ∂ρ, empiricalRisk ℓ S θ = 1 := by
      filter_upwards [hRae, hρ_dom] with θ hθ1 hθd
      rcases hθd with ⟨_, _, h1⟩ | hdiag
      · exact absurd hθ1 h1.ne
      · rcases hdiag with h | h
        · exact absurd (hθ1.symm.trans (Prod.mk.inj h).2) one_ne_zero
        · exact (Prod.mk.inj (Set.mem_singleton_iff.1 h)).1
    rw [integral_congr_ae hrae, integral_const, probReal_univ, one_smul, hR1]

/-- Posterior averages of `empiricalRisk` and `risk` stay in `[0, 1]`. -/
private lemma integral_empiricalRisk_mem_Icc (hℓ : Measurable (uncurry ℓ))
    (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) {S : Fin n → Z} {ρ : Measure Θ} [IsProbabilityMeasure ρ] :
    ∫ θ, empiricalRisk ℓ S θ ∂ρ ∈ Icc 0 1 :=
  ⟨integral_nonneg fun θ ↦ empiricalRisk_nonneg (fun z ↦ (hb θ z).1) S,
    (integral_mono (integrable_empiricalRisk_of_norm_le hℓ (norm_le_one_of_mem_Icc hb) S)
      (integrable_const 1) fun θ ↦ empiricalRisk_le_one (fun z ↦ (hb θ z).2) S).trans (by simp)⟩

private lemma integral_risk_mem_Icc (hℓ : Measurable (uncurry ℓ))
    (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) {ρ : Measure Θ} [IsProbabilityMeasure ρ] :
    ∫ θ, risk P ℓ θ ∂ρ ∈ Icc 0 1 :=
  ⟨integral_nonneg fun θ ↦ risk_nonneg (ae_of_all _ fun z ↦ (hb θ z).1),
    (integral_mono (integrable_risk hℓ fun θ ↦ ae_of_all _ (norm_le_one_of_mem_Icc hb θ))
      (integrable_const 1) fun θ ↦ risk_le_one (ae_of_all _ fun z ↦ (hb θ z).2)).trans (by simp)⟩

omit [IsProbabilityMeasure π] in
/-- Affine integration step for `seeger_maurer_bound`: bounding the `ρ`-average of the variational
support `Φ_{u, v}` by a single truncated change-of-measure bound. -/
private lemma affine_support_integral_le (hn : n ≠ 0) (hℓ : Measurable (uncurry ℓ))
    (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) {δ : ℝ} (hδ0 : 0 < δ) {S : Fin n → Z}
    {ρ : Measure Θ} [IsProbabilityMeasure ρ]
    (hρ_dom : ∀ᵐ θ ∂ρ,
      (empiricalRisk ℓ S θ, risk P ℓ θ) ∈ Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)})
    (htrunc : ∀ K : ℕ,
      ∫ θ, min (max 0 (n * klBin (empiricalRisk ℓ S θ) (risk P ℓ θ)) - log (2 * √n)) (K : ℝ) ∂ρ ≤
        (klDiv ρ π).toReal + log (1 / δ))
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∫ θ, empiricalRisk ℓ S θ ∂ρ) * log u + (1 - ∫ θ, empiricalRisk ℓ S θ ∂ρ) * log v + 1 -
        (∫ θ, risk P ℓ θ ∂ρ) * u - (1 - ∫ θ, risk P ℓ θ ∂ρ) * v ≤
      ((klDiv ρ π).toReal + log (2 * √n / δ)) / n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have h2sqrt : 0 < 2 * √n := by positivity
  let Φ : ℝ → ℝ → ℝ := fun a b ↦ a * (log u - log v) + b * (v - u) + (log v + 1 - v)
  have hΦ_eq_orig (a b : ℝ) :
      a * log u + (1 - a) * log v + 1 - b * u - (1 - b) * v = Φ a b := by dsimp [Φ]; ring
  set M : ℝ := max 0 (log u) + max 0 (log v) + 1
  obtain ⟨K, hK⟩ := exists_nat_ge (n * M - log (2 * √n))
  have hΦ_le_M (a b : ℝ) (ha : a ∈ Icc 0 1) (hb' : b ∈ Icc 0 1) : Φ a b ≤ M := by
    rw [← hΦ_eq_orig]
    have h1 : a * log u ≤ max 0 (log u) :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ha.1).trans
        ((mul_le_mul_of_nonneg_right ha.2 (le_max_left _ _)).trans_eq (one_mul _))
    have h2 : (1 - a) * log v ≤ max 0 (log v) :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.2 ha.2)).trans
        ((mul_le_mul_of_nonneg_right (by linarith [ha.1]) (le_max_left _ _)).trans_eq (one_mul _))
    dsimp [M]; linarith [mul_nonneg hb'.1 hu.le, mul_nonneg (sub_nonneg.2 hb'.2) hv.le]
  have hint_r := integrable_empiricalRisk_of_norm_le hℓ (norm_le_one_of_mem_Icc hb) S (ρ := ρ)
  have hint_R :=
    integrable_risk (P := P) (ρ := ρ) hℓ fun θ ↦ ae_of_all _ (norm_le_one_of_mem_Icc hb θ)
  have hΦ_int0 : Integrable (fun θ ↦ Φ (empiricalRisk ℓ S θ) (risk P ℓ θ)) ρ :=
    ((hint_r.mul_const _).add (hint_R.mul_const _)).add (integrable_const _)
  have hpt : ∀ᵐ θ ∂ρ, n * Φ (empiricalRisk ℓ S θ) (risk P ℓ θ) - log (2 * √n) ≤
      min (max 0 (n * klBin (empiricalRisk ℓ S θ) (risk P ℓ θ)) - log (2 * √n)) (K : ℝ) := by
    filter_upwards [hρ_dom] with θ hθ
    have hrθ : empiricalRisk ℓ S θ ∈ Icc 0 1 :=
      ⟨empiricalRisk_nonneg (fun z ↦ (hb θ z).1) S, empiricalRisk_le_one (fun z ↦ (hb θ z).2) S⟩
    have hRθ : risk P ℓ θ ∈ Icc 0 1 := risk_mem_Icc (ae_of_all _ (hb θ))
    have hsup := affine_support_le_klBin hu hv hθ
    rw [hΦ_eq_orig] at hsup
    exact le_min
      (by linarith [mul_le_mul_of_nonneg_left hsup hn0.le,
        le_max_right (0 : ℝ) (n * klBin (empiricalRisk ℓ S θ) (risk P ℓ θ))])
      (by linarith [mul_le_mul_of_nonneg_left (hΦ_le_M _ _ hrθ hRθ) hn0.le, hK])
  have hΦ_eq : ∫ θ, Φ (empiricalRisk ℓ S θ) (risk P ℓ θ) ∂ρ =
      Φ (∫ θ, empiricalRisk ℓ S θ ∂ρ) (∫ θ, risk P ℓ θ ∂ρ) := by
    have h1 : Integrable (fun θ ↦ empiricalRisk ℓ S θ * (log u - log v) +
        risk P ℓ θ * (v - u)) ρ := (hint_r.mul_const _).add (hint_R.mul_const _)
    dsimp [Φ]
    rw [integral_add h1 (integrable_const _),
      integral_add (hint_r.mul_const _) (hint_R.mul_const _), integral_mul_const,
      integral_mul_const, integral_const, probReal_univ, one_smul]
  have hbound : ∫ θ, (n * Φ (empiricalRisk ℓ S θ) (risk P ℓ θ) - log (2 * √n)) ∂ρ ≤
      (klDiv ρ π).toReal + log (1 / δ) :=
    (integral_mono_ae ((hΦ_int0.const_mul n).sub (integrable_const _))
      (integrable_trunc_klBin P hℓ K) hpt).trans (htrunc K)
  rw [integral_sub (hΦ_int0.const_mul n) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul, hΦ_eq] at hbound
  have hlog_eq : log (2 * √n / δ) = log (2 * √n) + log (1 / δ) := by
    rw [Real.log_div h2sqrt.ne' hδ0.ne', Real.log_div one_ne_zero hδ0.ne', Real.log_one]; ring
  rw [hΦ_eq_orig, le_div_iff₀' hn0, hlog_eq]; linarith

/-- Exponential moment bound `≤ 1` for each truncated `klBin` exponent. -/
private lemma lintegral_exp_trunc_klBin_le_one [IsProbabilityMeasure P] (hn : n ≠ 0)
    (hℓ : Measurable (uncurry ℓ)) (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) (K : ℕ) (θ : Θ) :
    ∫⁻ S, ENNReal.ofReal (exp
        (min (max 0 (n * klBin (empiricalRisk ℓ S θ) (risk P ℓ θ)) - log (2 * √n)) (K : ℝ)))
      ∂(Measure.pi fun _ : Fin n ↦ P) ≤ 1 := by
  set Pn := Measure.pi fun _ : Fin n ↦ P
  have h2sqrt : (0 : ℝ) < 2 * √n := by positivity
  have hR : risk P ℓ θ ∈ Icc 0 1 := risk_mem_Icc (ae_of_all _ (hb θ))
  have hae_kl : ∀ᵐ S ∂Pn, 0 ≤ n * klBin (empiricalRisk ℓ S θ) (risk P ℓ θ) := by
    rcases hR.1.eq_or_lt with h0 | h0
    · exact (ae_emp_eq_mean_of_mean_eq_zero_or_one P hℓ.of_uncurry_left.aemeasurable
        (ae_of_all _ (hb θ)) hn (Or.inl (by rw [← risk_def, ← h0]))).mono fun S hS ↦ by
        simp [empiricalRisk_def, risk_def, hS]
    rcases hR.2.eq_or_lt with h1 | h1
    · exact (ae_emp_eq_mean_of_mean_eq_zero_or_one P hℓ.of_uncurry_left.aemeasurable
        (ae_of_all _ (hb θ)) hn (Or.inr (by rw [← risk_def, h1]))).mono fun S hS ↦ by
        simp [empiricalRisk_def, risk_def, hS]
    exact ae_of_all _ fun S ↦ mul_nonneg (Nat.cast_nonneg n)
      (klBin_nonneg ⟨empiricalRisk_nonneg (fun z ↦ (hb θ z).1) S,
        empiricalRisk_le_one (fun z ↦ (hb θ z).2) S⟩ ⟨h0, h1⟩)
  calc _ ≤ ∫⁻ S, ENNReal.ofReal (exp (n * klBin (empiricalRisk ℓ S θ) (risk P ℓ θ) - log (2 * √n)))
          ∂Pn := lintegral_mono_ae (hae_kl.mono fun S hS ↦ ENNReal.ofReal_le_ofReal
            (Real.exp_le_exp.2 ((min_le_left _ _).trans (by rw [max_eq_right hS]))))
    _ = (ENNReal.ofReal (2 * √n))⁻¹ *
          ∫⁻ S, ENNReal.ofReal (exp (n * klBin (empiricalRisk ℓ S θ) (risk P ℓ θ))) ∂Pn := by
        rw [← lintegral_const_mul']
        · refine lintegral_congr fun S ↦ ?_
          rw [Real.exp_sub, Real.exp_log h2sqrt, div_eq_inv_mul,
            ENNReal.ofReal_mul (inv_nonneg.2 h2sqrt.le), ENNReal.ofReal_inv_of_pos h2sqrt]
        · exact ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 h2sqrt).ne'
    _ ≤ (ENNReal.ofReal (2 * √n))⁻¹ * ENNReal.ofReal (2 * √n) := by
        gcongr
        simpa [empiricalRisk_def, risk_def] using
          lintegral_exp_mul_klBin_le P (g := ℓ θ) (ae_of_all _ (hb θ)) hn
    _ = 1 := ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 h2sqrt).ne' ENNReal.ofReal_ne_top

omit [IsProbabilityMeasure π] in
/-- Pointwise implication turning all truncated bounds into the `klBin` PAC-Bayes bound. -/
private lemma klBin_integral_le_of_trunc (hn : n ≠ 0) (hℓ : Measurable (uncurry ℓ))
    (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {S : Fin n → Z}
    {ρ : Measure Θ} [IsProbabilityMeasure ρ]
    (hρ_dom : ∀ᵐ θ ∂ρ,
      (empiricalRisk ℓ S θ, risk P ℓ θ) ∈ Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)})
    (htrunc : ∀ K : ℕ,
      ∫ θ, min (max 0 (n * klBin (empiricalRisk ℓ S θ) (risk P ℓ θ)) - log (2 * √n)) (K : ℝ) ∂ρ ≤
        (klDiv ρ π).toReal + log (1 / δ)) :
    klBin (∫ θ, empiricalRisk ℓ S θ ∂ρ) (∫ θ, risk P ℓ θ ∂ρ) ≤
      ((klDiv ρ π).toReal + log (2 * √n / δ)) / n := by
  have hr01 := integral_empiricalRisk_mem_Icc hℓ hb (S := S) (ρ := ρ)
  have hR01 := integral_risk_mem_Icc P hℓ hb (ρ := ρ)
  have hRHS_nn : 0 ≤ ((klDiv ρ π).toReal + log (2 * √n / δ)) / n :=
    div_nonneg (add_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by
      rw [one_le_div hδ]
      have : (1 : ℝ) ≤ √n := Real.one_le_sqrt.2 (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn))
      linarith))) (Nat.cast_nonneg n)
  rcases hR01.1.eq_or_lt with hR0 | hR0
  · rw [integral_empiricalRisk_eq_of_integral_risk_eq_zero_or_one P hℓ hb hρ_dom (Or.inl hR0.symm),
      klBin_self]; exact hRHS_nn
  rcases hR01.2.eq_or_lt with hR1 | hR1
  · rw [integral_empiricalRisk_eq_of_integral_risk_eq_zero_or_one P hℓ hb hρ_dom (Or.inr hR1),
      klBin_self]; exact hRHS_nn
  exact klBin_le_of_forall_affine_support_le hr01 ⟨hR0, hR1⟩ fun u v hu hv ↦
    affine_support_integral_le P π hn hℓ hb hδ hρ_dom htrunc hu hv

/-- **The Seeger–Maurer PAC-Bayesian bound.** For a jointly measurable loss `ℓ` with values in
`[0, 1]`, a prior `π`, a sample of size `n ≠ 0` drawn from the product of `P`, and `δ > 0`, the
samples on which some posterior `ρ` of finite relative entropy to `π` satisfies
`(KL(ρ‖π) + log (2 √n / δ)) / n < klBin (r(ρ)) (R(ρ))` have outer probability at most `δ`. -/
theorem seeger_maurer_bound (hn : n ≠ 0) (hℓ : Measurable (uncurry ℓ))
    (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) {δ : ℝ} (hδ : 0 < δ) :
    Measure.pi (fun _ : Fin n ↦ P) {S | ∃ ρ : Measure Θ, IsProbabilityMeasure ρ ∧
      klDiv ρ π ≠ ∞ ∧ ((klDiv ρ π).toReal + log (2 * √n / δ)) / n <
        klBin (∫ θ, empiricalRisk ℓ S θ ∂ρ) (∫ θ, risk P ℓ θ ∂ρ)} ≤ ENNReal.ofReal δ := by
  rcases eq_zero_or_isProbabilityMeasure P with rfl | hP
  · rw [pi_zero_eq_zero hn]; simp
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact prob_le_one.trans (by simpa using ENNReal.ofReal_le_ofReal hδ1)
  set Pn := Measure.pi fun _ : Fin n ↦ P
  let f (K : ℕ) (θ : Θ) (S : Fin n → Z) : ℝ :=
    min (max 0 (n * klBin (empiricalRisk ℓ S θ) (risk P ℓ θ)) - log (2 * √n)) (K : ℝ)
  let E (K : ℕ) : Set (Fin n → Z) :=
    {S | ∃ ρ : Measure Θ, IsProbabilityMeasure ρ ∧ klDiv ρ π ≠ ∞ ∧
      (klDiv ρ π).toReal + log (1 / δ) < ∫ θ, f K θ S ∂ρ}
  let Nbad : Set (Fin n → Z) :=
    {S | ¬ ∀ᵐ θ ∂π, (empiricalRisk ℓ S θ, risk P ℓ θ) ∈ Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)}}
  have hE_le (K : ℕ) : Pn (E K) ≤ ENNReal.ofReal δ := by
    refine measure_exists_integral_gt_klDiv_add_log_le Pn π (f := f K) ?_
      (ae_of_all _ fun θ ↦ lintegral_exp_trunc_klBin_le_one P hn hℓ hb K θ) hδ
    have h1 := measurable_empiricalRisk (n := n) hℓ
    have h2 : Measurable (fun p : Θ × (Fin n → Z) ↦ risk P ℓ p.1) :=
      (measurable_risk (P := P) hℓ).comp measurable_fst
    simp_rw [uncurry_def, f, klBin_def]; fun_prop
  have hmono : Monotone E := fun K₁ K₂ hle S ⟨ρ, hρ, hKL, hbad⟩ ↦
    ⟨ρ, hρ, hKL, hbad.trans_le (integral_mono (integrable_trunc_klBin P hℓ K₁)
      (integrable_trunc_klBin P hℓ K₂) fun θ ↦ min_le_min_left _ (Nat.cast_le.2 hle))⟩
  have hsub : {S | ∃ ρ : Measure Θ, IsProbabilityMeasure ρ ∧ klDiv ρ π ≠ ∞ ∧
      ((klDiv ρ π).toReal + log (2 * √n / δ)) / n <
        klBin (∫ θ, empiricalRisk ℓ S θ ∂ρ) (∫ θ, risk P ℓ θ ∂ρ)} ⊆ (⋃ K, E K) ∪ Nbad := by
    intro S ⟨ρ, hρ, hKL, hbad⟩
    by_contra hnot
    rw [Set.mem_union, not_or, Set.mem_iUnion, not_exists] at hnot
    have hπ_dom : ∀ᵐ θ ∂π, (empiricalRisk ℓ S θ, risk P ℓ θ) ∈
        Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)} := not_not.1 hnot.2
    have hρ_dom : ∀ᵐ θ ∂ρ, (empiricalRisk ℓ S θ, risk P ℓ θ) ∈
        Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)} :=
      hπ_dom.filter_mono (klDiv_ne_top_iff.1 hKL).1.ae_le
    have hle := klBin_integral_le_of_trunc P π hn hℓ hb hδ hδ1 hρ_dom
      (fun K ↦ by by_contra! hgt; exact hnot.1 K ⟨ρ, hρ, hKL, hgt⟩)
    linarith
  have hNbad : Pn Nbad = 0 := by
    simpa only [Nbad, ae_iff] using ae_pi_ae_mem_klBin_domain P π hn hℓ hb
  calc Pn _ ≤ Pn ((⋃ K, E K) ∪ Nbad) := measure_mono hsub
    _ ≤ Pn (⋃ K, E K) + Pn Nbad := measure_union_le _ _
    _ = ⨆ K, Pn (E K) := by rw [hNbad, add_zero, hmono.measure_iUnion]
    _ ≤ ENNReal.ofReal δ := iSup_le hE_le

/-- **McAllester's PAC-Bayesian bound** with Maurer's constant. For a jointly measurable loss `ℓ`
with values in `[0, 1]`, a prior `π`, a sample of size `n ≠ 0` drawn from the product of `P`, and
`δ > 0`, the samples on which some posterior `ρ` of finite relative entropy to `π` satisfies
`r(ρ) + √((KL(ρ‖π) + log (2 √n / δ)) / (2n)) < R(ρ)` have outer probability at most `δ`. -/
theorem mcallester_bound (hn : n ≠ 0) (hℓ : Measurable (uncurry ℓ))
    (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) {δ : ℝ} (hδ : 0 < δ) :
    Measure.pi (fun _ : Fin n ↦ P) {S | ∃ ρ : Measure Θ, IsProbabilityMeasure ρ ∧
      klDiv ρ π ≠ ∞ ∧ ∫ θ, empiricalRisk ℓ S θ ∂ρ +
        √(((klDiv ρ π).toReal + log (2 * √n / δ)) / (2 * n)) <
        ∫ θ, risk P ℓ θ ∂ρ} ≤ ENNReal.ofReal δ := by
  set Pn := Measure.pi fun _ : Fin n ↦ P
  let Esm : Set (Fin n → Z) :=
    {S | ∃ ρ : Measure Θ, IsProbabilityMeasure ρ ∧ klDiv ρ π ≠ ∞ ∧
      ((klDiv ρ π).toReal + log (2 * √n / δ)) / n <
        klBin (∫ θ, empiricalRisk ℓ S θ ∂ρ) (∫ θ, risk P ℓ θ ∂ρ)}
  let Nbad : Set (Fin n → Z) :=
    {S | ¬ ∀ᵐ θ ∂π, (empiricalRisk ℓ S θ, risk P ℓ θ) ∈ Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)}}
  have hsub : {S | ∃ ρ : Measure Θ, IsProbabilityMeasure ρ ∧ klDiv ρ π ≠ ∞ ∧
      ∫ θ, empiricalRisk ℓ S θ ∂ρ + √(((klDiv ρ π).toReal + log (2 * √n / δ)) / (2 * n)) <
        ∫ θ, risk P ℓ θ ∂ρ} ⊆ Esm ∪ Nbad := by
    intro S ⟨ρ, hρ, hKL, hbad⟩
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hsm : klBin (∫ θ, empiricalRisk ℓ S θ ∂ρ) (∫ θ, risk P ℓ θ ∂ρ) ≤
        ((klDiv ρ π).toReal + log (2 * √n / δ)) / n := by
      by_contra! hgt; exact hnot.1 ⟨ρ, hρ, hKL, hgt⟩
    have hr01 := integral_empiricalRisk_mem_Icc hℓ hb (S := S) (ρ := ρ)
    have hR01 := integral_risk_mem_Icc P hℓ hb (ρ := ρ)
    rcases hR01.1.eq_or_lt with hR0 | hR0
    · linarith [hr01.1, Real.sqrt_nonneg (((klDiv ρ π).toReal + log (2 * √n / δ)) / (2 * n))]
    rcases hR01.2.eq_or_lt with hR1 | hR1
    · have hπ_dom : ∀ᵐ θ ∂π, (empiricalRisk ℓ S θ, risk P ℓ θ) ∈
          Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)} := not_not.1 hnot.2
      have hρ_dom : ∀ᵐ θ ∂ρ, (empiricalRisk ℓ S θ, risk P ℓ θ) ∈
          Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)} :=
        hπ_dom.filter_mono (klDiv_ne_top_iff.1 hKL).1.ae_le
      have hEq :=
        integral_empiricalRisk_eq_of_integral_risk_eq_zero_or_one P hℓ hb hρ_dom (Or.inr hR1)
      linarith [Real.sqrt_nonneg (((klDiv ρ π).toReal + log (2 * √n / δ)) / (2 * n))]
    have hpinsk := (two_mul_sq_sub_le_klBin hr01 ⟨hR0, hR1⟩).trans hsm
    have hsq : (∫ θ, risk P ℓ θ ∂ρ - ∫ θ, empiricalRisk ℓ S θ ∂ρ) ^ 2 ≤
        ((klDiv ρ π).toReal + log (2 * √n / δ)) / (2 * n) := by
      have hdiv : ((klDiv ρ π).toReal + log (2 * √n / δ)) / n / 2 =
          ((klDiv ρ π).toReal + log (2 * √n / δ)) / (2 * n) := by ring
      linarith [show (∫ θ, risk P ℓ θ ∂ρ - ∫ θ, empiricalRisk ℓ S θ ∂ρ) ^ 2 =
        (∫ θ, empiricalRisk ℓ S θ ∂ρ - ∫ θ, risk P ℓ θ ∂ρ) ^ 2 by ring]
    linarith [Real.le_sqrt_of_sq_le hsq]
  have hNbad : Pn Nbad = 0 := by
    simpa only [Nbad, ae_iff] using ae_pi_ae_mem_klBin_domain P π hn hℓ hb
  calc Pn _ ≤ Pn (Esm ∪ Nbad) := measure_mono hsub
    _ ≤ Pn Esm + Pn Nbad := measure_union_le _ _
    _ = Pn Esm := by rw [hNbad, add_zero]
    _ ≤ ENNReal.ofReal δ := seeger_maurer_bound P π hn hℓ hb hδ

end PACBayes

end TauCeti.PACBayes
