/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.InformationTheory.KullbackLeibler.KLFun

/-!
# Proper losses: the logarithmic and the Brier loss

A forecaster reports a vector `q` of probabilities for the outcomes `j` of a finite type, and is
charged a loss depending on the report and on the outcome that occurs. The loss is *proper* when,
for outcomes drawn from a probability vector `p`, the expected loss is smallest for the honest
report `q = p`. This file proves that the two classical losses are proper, by writing the excess
expected loss of a report as a divergence of `q` from `p`.

* The **logarithmic loss** charges `-log (q j)`. Its expected value `-∑ j, p j * log (q j)` is
  the cross-entropy of `q` relative to `p`, which is the entropy `∑ j, negMulLog (p j)` of `p`
  plus the relative entropy `∑ j, p j * log (p j / q j)`, whenever `q` vanishes only where `p`
  does. The cross-entropy is therefore at least the entropy (Gibbs' inequality), with equality
  only for `q = p`. The inequality and its equality case allow `q` to have total mass below
  that of `p`.
* The **Brier loss** `TauCeti.brierScore q j = ∑ k, (q k - Pi.single j 1 k) ^ 2` is the squared
  Euclidean distance from the report to the one-hot vector of the outcome. Its expected excess
  over the honest report is the squared Euclidean distance `∑ k, (q k - p k) ^ 2`.

For the logarithmic loss with `q` the softmax of a score vector, these are the bounds that make
the softmax cross-entropy at least the entropy of the label, with equality exactly at the scores
whose softmax is the label.

## Main definitions

* `TauCeti.brierScore q j`: the Brier loss of the report `q` when the outcome is `j`.

## Main results

* `TauCeti.neg_sum_mul_log_eq_sum_negMulLog_add_sum_mul_log_div`: the cross-entropy is the
  entropy plus the relative entropy.
* `TauCeti.sum_negMulLog_le_neg_sum_mul_log`: Gibbs' inequality, the cross-entropy is at least
  the entropy.
* `TauCeti.sum_negMulLog_eq_neg_sum_mul_log_iff`: equality holds exactly for `q = p`.
* `TauCeti.sum_mul_brierScore_sub_sum_mul_brierScore`: the expected Brier loss of `q` exceeds
  that of `p` by `∑ k, (q k - p k) ^ 2`.

## References

* I. Goodfellow, Y. Bengio, A. Courville, *Deep Learning*, MIT Press, 2016, §3.13,
  equations (3.50) and (3.51): cross-entropy, entropy and the Kullback–Leibler divergence.
* T. M. Cover, J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  Theorem 2.6.3 (information inequality).
* L. Breiman, J. H. Friedman, R. A. Olshen, C. J. Stone, *Classification and Regression Trees*,
  Wadsworth, 1984, Proposition 4.19, p. 122: the Brier identity in mean-squared-error form.
* T. Gneiting, A. E. Raftery, *Strictly proper scoring rules, prediction, and estimation*,
  J. Amer. Statist. Assoc. 102 (2007), 359–378, §2: proper scoring rules.
-/

public section

open Finset Real InformationTheory

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-! ### The logarithmic loss -/

section LogLoss

variable {p q : ι → ℝ}

/-- One term of the decomposition of the cross-entropy: when `q = 0` forces `p = 0`,
`-p log q = negMulLog p + p log (p / q)`. -/
private theorem neg_mul_log_eq_negMulLog_add_mul_log_div {p q : ℝ} (hpq : q = 0 → p = 0) :
    -(p * log q) = negMulLog p + p * log (p / q) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rw [negMulLog, log_div hp fun hq ↦ hp (hpq hq)]
  ring

/-- One term of the gap between the cross-entropy and the entropy: when `q = 0` forces `p = 0`,
`-p log q - negMulLog p = q klFun (p / q) + (p - q)`. -/
private theorem neg_mul_log_sub_negMulLog {p q : ℝ} (hpq : q = 0 → p = 0) :
    -(p * log q) - negMulLog p = q * klFun (p / q) + (p - q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [hpq rfl]
  rw [mul_klFun_div hq, negMulLog]
  ring

/-- The **cross-entropy is the entropy plus the relative entropy**: when `q` vanishes only where
`p` does, `-∑ j, p j * log (q j) = ∑ j, negMulLog (p j) + ∑ j, p j * log (p j / q j)`. -/
theorem neg_sum_mul_log_eq_sum_negMulLog_add_sum_mul_log_div (hpq : ∀ j, q j = 0 → p j = 0) :
    -∑ j, p j * log (q j) = ∑ j, negMulLog (p j) + ∑ j, p j * log (p j / q j) := by
  rw [← sum_neg_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ neg_mul_log_eq_negMulLog_add_mul_log_div (hpq j)

/-- **Gibbs' inequality**: the logarithmic loss is proper. For nonnegative `p` and `q` with
`∑ q ≤ ∑ p`, where `q` vanishes only where `p` does, the cross-entropy
`-∑ j, p j * log (q j)` is at least the entropy `∑ j, negMulLog (p j)`. -/
theorem sum_negMulLog_le_neg_sum_mul_log (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j)
    (hpq : ∀ j, q j = 0 → p j = 0) (hsum : ∑ j, q j ≤ ∑ j, p j) :
    ∑ j, negMulLog (p j) ≤ -∑ j, p j * log (q j) := by
  have h := sum_le_sum fun j (_ : j ∈ univ) ↦ sub_le_mul_log_sub_mul_log (hp j) (hq j) (hpq j)
  simp only [sum_sub_distrib, negMulLog] at h ⊢
  simp only [neg_mul, sum_neg_distrib]
  linarith

/-- The equality case of **Gibbs' inequality**: the logarithmic loss is strictly proper. For
nonnegative `p` and `q` with `∑ q ≤ ∑ p`, where `q` vanishes only where `p` does, the
cross-entropy `-∑ j, p j * log (q j)` equals the entropy `∑ j, negMulLog (p j)` exactly when
`q = p`. -/
theorem sum_negMulLog_eq_neg_sum_mul_log_iff (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j)
    (hpq : ∀ j, q j = 0 → p j = 0) (hsum : ∑ j, q j ≤ ∑ j, p j) :
    ∑ j, negMulLog (p j) = -∑ j, p j * log (q j) ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, negMulLog]⟩
  -- The gap is `∑ j, q j * klFun (p j / q j) + (∑ p - ∑ q)`, a sum of nonnegative terms.
  have hgap : ∑ j, q j * klFun (p j / q j) + (∑ j, p j - ∑ j, q j) = 0 := by
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_congr rfl fun j _ ↦
      neg_mul_log_sub_negMulLog (hpq j), sum_sub_distrib, sum_neg_distrib, ← h, sub_self]
  have hkl : ∀ j ∈ univ, 0 ≤ q j * klFun (p j / q j) := fun j _ ↦
    mul_nonneg (hq j) (klFun_nonneg (div_nonneg (hp j) (hq j)))
  have hzero := (sum_eq_zero_iff_of_nonneg hkl).1 (by linarith [sum_nonneg hkl])
  funext j
  rcases (hq j).eq_or_lt with hqj | hqj
  · rw [← hqj, hpq j hqj.symm]
  have hj := (mul_eq_zero.1 (hzero j (mem_univ j))).resolve_left hqj.ne'
  rw [klFun_eq_zero_iff (div_nonneg (hp j) hqj.le), div_eq_one_iff_eq hqj.ne'] at hj
  exact hj

end LogLoss

/-! ### The Brier loss -/

section Brier

variable {R : Type*} [CommRing R] [DecidableEq ι]

/-- The **Brier loss** `∑ k, (q k - Pi.single j 1 k) ^ 2` of a report `q` when the outcome is `j`:
the squared Euclidean distance from `q` to the one-hot vector of `j`. -/
def brierScore (q : ι → R) (j : ι) : R :=
  ∑ k, (q k - (Pi.single j 1 : ι → R) k) ^ 2

/-- The defining formula of `TauCeti.brierScore`. -/
theorem brierScore_def (q : ι → R) (j : ι) :
    brierScore q j = ∑ k, (q k - (Pi.single j 1 : ι → R) k) ^ 2 :=
  (rfl)

/-- The Brier loss expanded: `brierScore q j = ∑ k, q k ^ 2 - 2 * q j + 1`. -/
theorem brierScore_eq (q : ι → R) (j : ι) :
    brierScore q j = ∑ k, q k ^ 2 - 2 * q j + 1 := by
  -- Only the outcome `j` changes the sum of squares, and it changes it by `1 - 2 * q j`.
  have h : ∑ k, ((q k - (Pi.single j 1 : ι → R) k) ^ 2 - q k ^ 2) = 1 - 2 * q j := by
    rw [Fintype.sum_eq_single j fun k hk ↦ by simp [Pi.single_eq_of_ne hk], Pi.single_eq_same]
    ring
  rw [sum_sub_distrib] at h
  rw [brierScore_def]
  linear_combination h

/-- The **Brier loss is proper**: for a vector `p` with `∑ p = 1` and any report `q`, the expected
Brier loss of `q` under `p` exceeds that of `p` by the squared Euclidean distance
`∑ k, (q k - p k) ^ 2`. -/
theorem sum_mul_brierScore_sub_sum_mul_brierScore {p : ι → R} (hp : ∑ j, p j = 1)
    (q : ι → R) :
    ∑ j, p j * brierScore q j - ∑ j, p j * brierScore p j = ∑ k, (q k - p k) ^ 2 := by
  simp only [brierScore_eq]
  calc _ = ∑ j, (p j * (∑ k, q k ^ 2 - ∑ k, p k ^ 2) + (2 * p j ^ 2 - 2 * (q j * p j))) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun j _ ↦ by ring
    _ = (∑ j, p j) * (∑ k, q k ^ 2 - ∑ k, p k ^ 2) + ∑ j, (2 * p j ^ 2 - 2 * (q j * p j)) := by
        rw [sum_add_distrib, sum_mul]
    _ = ∑ k, (q k - p k) ^ 2 := by
        rw [hp, one_mul, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun k _ ↦ by ring

end Brier

end TauCeti
