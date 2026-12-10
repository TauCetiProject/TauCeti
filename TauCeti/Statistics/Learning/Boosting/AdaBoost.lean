/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Extr
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Analysis.SpecialFunctions.Exp.CenteredBound

/-!
# AdaBoost on a finite sample

Let `y : Fin m → ℝ` be labels and `H t : Fin m → ℝ` the predictions of the base learner of round
`t` on the sample, all with values `±1`. AdaBoost keeps a score `F t : Fin m → ℝ`, with
`F 0 = 0`, and the distribution `D_t(i) ∝ exp (-yᵢ F_t(i))` on the sample. The weighted error of
round `t` is `ε_t = ∑ᵢ D_t(i) 1{H t i ≠ yᵢ}`, the coefficient is
`α_t = (1/2) log ((1 - ε_t) / ε_t)`, and `F (t + 1) = F t + α_t H t`.

## Main definitions

* `TauCeti.adaDist y F`: the distribution `exp (-yᵢ Fᵢ) / ∑ⱼ exp (-yⱼ Fⱼ)` on the sample.
* `TauCeti.adaScore y H t`: the score after `t` rounds.
* `TauCeti.adaError y H t`: the weighted error `ε_t` of round `t`.
* `TauCeti.adaAlpha y H t`: the coefficient `α_t` of round `t`.

## Main results

Let the labels and the base predictions of the rounds `t < T` take values `±1`, and let
`0 < ε_t < 1` for every `t < T`.

* `TauCeti.adaBoost_margin_le`: for every real `ρ`, the fraction of sample points with
  `yᵢ F_T(i) ≤ ρ ∑_{t<T} α_t` is at most `2^T ∏_{t<T} √(ε_t^(1-ρ) (1 - ε_t)^(1+ρ))`.
* `TauCeti.adaBoost_trainingError_le`: the fraction of sample points with `yᵢ F_T(i) ≤ 0`, the
  training error of the sign of `F T` whatever the sign of `0`, is at most
  `∏_{t<T} 2 √(ε_t (1 - ε_t))`.
* `TauCeti.adaAlpha_isMinOn`: `α_t` minimizes the exponential loss
  `a ↦ ∑ᵢ exp (-yᵢ (F_t(i) + a H_t(i)))` along `H t`.
* `TauCeti.adaBoost_bounds`: the four statements together, with
  `∏_{t<T} 2 √(ε_t (1 - ε_t)) ≤ exp (-2 ∑_{t<T} (1/2 - ε_t)²)`.

The proofs follow the standard route: with `S_t = ∑ᵢ exp (-yᵢ F_t(i))`, the exponential loss
along `H t` is `(e^{-a} (1 - ε_t) + e^a ε_t) S_t`, which at `a = α_t` is `2 √(ε_t (1 - ε_t)) S_t`,
so `S_T / m` telescopes into a product, and `1{u ≤ c} ≤ exp (c - u)`.

## References

* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press, 2018, Theorem 7.2, p. 149, and Theorem 7.7, p. 159.

The telescoping of the normalizers and the value `2 √(ε (1 - ε))` of the normalizer at `α_t` are
adapted from B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>), file
`CKSD/Learning/Algorithms.lean` (`prod_boostingNormalizer`, `boostingNormalizer_eq`,
`boosting_training_error_le`), restated for the recursively defined scores.
-/

public section

noncomputable section

open Real Set

namespace TauCeti

variable {m : ℕ}

/-- The AdaBoost distribution `D(i) = exp (-yᵢ Fᵢ) / ∑ⱼ exp (-yⱼ Fⱼ)` on the sample, for labels
`y` and a current score `F`. On the empty sample it is the junk value `0`. -/
def adaDist (y F : Fin m → ℝ) (i : Fin m) : ℝ :=
  exp (-(y i * F i)) / ∑ j, exp (-(y j * F j))

/-- The AdaBoost scores on the sample: `F 0 = 0` and `F (t + 1) = F t + α_t H t`, with
`α_t = (1/2) log ((1 - ε_t) / ε_t)` for the weighted error `ε_t` of the base predictions `H t`.
-/
def adaScore (y : Fin m → ℝ) (H : ℕ → Fin m → ℝ) : ℕ → Fin m → ℝ
  | 0 => 0
  | t + 1 =>
    adaScore y H t +
      ((1 / 2 : ℝ) * log ((1 - ∑ i, adaDist y (adaScore y H t) i *
          (if H t i = y i then 0 else 1)) /
        ∑ i, adaDist y (adaScore y H t) i * (if H t i = y i then 0 else 1))) • H t

/-- The weighted error `ε_t = ∑ᵢ D_t(i) 1{H t i ≠ yᵢ}` of round `t`. -/
def adaError (y : Fin m → ℝ) (H : ℕ → Fin m → ℝ) (t : ℕ) : ℝ :=
  ∑ i, adaDist y (adaScore y H t) i * (if H t i = y i then 0 else 1)

/-- The coefficient `α_t = (1/2) log ((1 - ε_t) / ε_t)` of round `t`. At `ε_t = 0` and
`ε_t = 1` it is the junk value `0`. -/
def adaAlpha (y : Fin m → ℝ) (H : ℕ → Fin m → ℝ) (t : ℕ) : ℝ :=
  (1 / 2) * log ((1 - adaError y H t) / adaError y H t)

/-- The defining formula of `TauCeti.adaDist`. -/
theorem adaDist_def (y F : Fin m → ℝ) (i : Fin m) :
    adaDist y F i = exp (-(y i * F i)) / ∑ j, exp (-(y j * F j)) :=
  (rfl)

/-- The defining formula of `TauCeti.adaError`. -/
theorem adaError_def (y : Fin m → ℝ) (H : ℕ → Fin m → ℝ) (t : ℕ) :
    adaError y H t = ∑ i, adaDist y (adaScore y H t) i * (if H t i = y i then 0 else 1) :=
  (rfl)

/-- The defining formula of `TauCeti.adaAlpha`. -/
theorem adaAlpha_def (y : Fin m → ℝ) (H : ℕ → Fin m → ℝ) (t : ℕ) :
    adaAlpha y H t = (1 / 2) * log ((1 - adaError y H t) / adaError y H t) :=
  (rfl)

/-- The AdaBoost score starts at `0`. -/
@[simp]
theorem adaScore_zero (y : Fin m → ℝ) (H : ℕ → Fin m → ℝ) : adaScore y H 0 = 0 := by
  rw [adaScore]

/-- The AdaBoost score is updated by `F (t + 1) = F t + α_t H t`. -/
theorem adaScore_succ (y : Fin m → ℝ) (H : ℕ → Fin m → ℝ) (t : ℕ) :
    adaScore y H (t + 1) = adaScore y H t + adaAlpha y H t • H t := by
  rw [adaScore, adaAlpha_def, adaError_def]

/-- The AdaBoost distribution is nonnegative. -/
theorem adaDist_nonneg (y F : Fin m → ℝ) (i : Fin m) : 0 ≤ adaDist y F i := by
  rw [adaDist_def]
  positivity

/-- On a nonempty sample the AdaBoost distribution sums to `1`. -/
theorem sum_adaDist (hm : 0 < m) (y F : Fin m → ℝ) : ∑ i, adaDist y F i = 1 := by
  simp only [adaDist_def, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun j _ ↦ exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩).ne'

/-- At the score `0` the AdaBoost distribution is uniform. -/
@[simp]
theorem adaDist_zero_right (y : Fin m → ℝ) (i : Fin m) : adaDist y 0 i = (m : ℝ)⁻¹ := by
  simp [adaDist_def]

/-- The weighted error times the total weight `∑ᵢ exp (-yᵢ F_t(i))` is the total weight of the
misclassified points. -/
private theorem adaError_mul_sum (y : Fin m → ℝ) (H : ℕ → Fin m → ℝ) (t : ℕ) :
    adaError y H t * ∑ i, exp (-(y i * adaScore y H t i)) =
      ∑ i, exp (-(y i * adaScore y H t i)) * (if H t i = y i then 0 else 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hS : ∑ i, exp (-(y i * adaScore y H t i)) ≠ 0 :=
    (Finset.sum_pos (fun j _ ↦ exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩).ne'
  simp only [adaError_def, adaDist_def, div_mul_eq_mul_div, ← Finset.sum_div]
  exact mul_div_cancel_right₀ _ hS

/-- For labels and predictions `±1`, `exp (-y (f + a h))` is `exp (-y f)` times `e^{-a}` when
`h = y` and times `e^a` otherwise. -/
private theorem exp_neg_mul_add_mul {y h : ℝ} (hy : y = 1 ∨ y = -1) (hh : h = 1 ∨ h = -1)
    (f a : ℝ) :
    exp (-(y * (f + a * h))) =
      exp (-(y * f)) * (exp (-a) - (exp (-a) - exp a) * (if h = y then 0 else 1)) := by
  rcases hy with rfl | rfl <;> rcases hh with rfl | rfl <;> norm_num <;> rw [← exp_add] <;>
    ring_nf

/-- The exponential loss along the base predictions of round `t`:
`∑ᵢ exp (-yᵢ (F_t(i) + a H_t(i))) = (e^{-a} (1 - ε_t) + e^a ε_t) ∑ᵢ exp (-yᵢ F_t(i))`. -/
private theorem sum_exp_neg_mul_adaScore_add {y : Fin m → ℝ} {H : ℕ → Fin m → ℝ} {t : ℕ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hH : ∀ i, H t i = 1 ∨ H t i = -1) (a : ℝ) :
    ∑ i, exp (-(y i * (adaScore y H t i + a * H t i))) =
      (exp (-a) * (1 - adaError y H t) + exp a * adaError y H t) *
        ∑ i, exp (-(y i * adaScore y H t i)) := by
  have h := adaError_mul_sum y H t
  simp only [exp_neg_mul_add_mul (hy _) (hH _), mul_sub, Finset.sum_sub_distrib,
    ← Finset.mul_sum, mul_left_comm _ (exp (-a) - exp a), ← h]
  rw [← Finset.sum_mul]
  ring

/-- For `0 < ε < 1` and `α = (1/2) log ((1 - ε) / ε)`, and every real `ρ`,
`e^{ρ α} (e^{-α} (1 - ε) + e^α ε) = 2 √(ε^(1-ρ) (1 - ε)^(1+ρ))`. -/
private theorem exp_mul_mul_exp_neg_mul_add {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (ρ : ℝ) :
    exp (ρ * ((1 / 2) * log ((1 - ε) / ε))) *
        (exp (-((1 / 2) * log ((1 - ε) / ε))) * (1 - ε) +
          exp ((1 / 2) * log ((1 - ε) / ε)) * ε) =
      2 * √(ε ^ (1 - ρ) * (1 - ε) ^ (1 + ρ)) := by
  obtain ⟨a, rfl⟩ : ∃ a, exp a = ε := ⟨log ε, exp_log h0⟩
  obtain ⟨b, hb⟩ : ∃ b, exp b = 1 - exp a := ⟨log (1 - exp a), exp_log (by linarith)⟩
  rw [← hb, ← exp_sub, log_exp, ← exp_mul, ← exp_mul, ← exp_add (a * (1 - ρ)), ← exp_half,
    ← exp_add (-(1 / 2 * (b - a))), ← exp_add (1 / 2 * (b - a)) a, mul_add, ← exp_add,
    ← exp_add]
  rw [show ρ * (1 / 2 * (b - a)) + (-(1 / 2 * (b - a)) + b) = (a * (1 - ρ) + b * (1 + ρ)) / 2 by
      ring,
    show ρ * (1 / 2 * (b - a)) + (1 / 2 * (b - a) + a) = (a * (1 - ρ) + b * (1 + ρ)) / 2 by ring]
  ring

/-- AM–GM for the exponential loss of one round: for `0 ≤ ε ≤ 1` and every `a`,
`2 √(ε (1 - ε)) ≤ e^{-a} (1 - ε) + e^a ε`. -/
private theorem two_mul_sqrt_le_exp_neg_mul_add {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (a : ℝ) :
    2 * √(ε * (1 - ε)) ≤ exp (-a) * (1 - ε) + exp a * ε := by
  have hu : 0 ≤ exp (-a) * (1 - ε) := mul_nonneg (exp_pos _).le (by linarith)
  have hv : 0 ≤ exp a * ε := mul_nonneg (exp_pos _).le h0
  have h : ε * (1 - ε) = exp (-a) * (1 - ε) * (exp a * ε) := by
    rw [mul_mul_mul_comm, ← exp_add, neg_add_cancel, exp_zero, one_mul, mul_comm]
  rw [h, sqrt_mul hu]
  nlinarith [sq_sqrt hu, sq_sqrt hv, sq_nonneg (√(exp (-a) * (1 - ε)) - √(exp a * ε))]

/-- The total weight `∑ᵢ exp (-yᵢ F_T(i))` after `T` rounds is `m` times the product of the
normalizers `e^{-α_t} (1 - ε_t) + e^{α_t} ε_t` of the rounds `t < T`. -/
private theorem sum_exp_neg_mul_adaScore_eq {y : Fin m → ℝ} {H : ℕ → Fin m → ℝ} {T : ℕ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hH : ∀ t < T, ∀ i, H t i = 1 ∨ H t i = -1) :
    ∑ i, exp (-(y i * adaScore y H T i)) =
      m * ∏ t ∈ Finset.range T, (exp (-adaAlpha y H t) * (1 - adaError y H t) +
        exp (adaAlpha y H t) * adaError y H t) := by
  induction T with
  | zero => simp
  | succ T ih =>
    simp only [adaScore_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_exp_neg_mul_adaScore_add hy (hH T T.lt_succ_self),
      ih fun t ht ↦ hH t (ht.trans T.lt_succ_self), Finset.prod_range_succ]
    ring

/-- **AdaBoost margin bound.** If the labels and the base predictions of the rounds `t < T` take
values `±1` and `0 < ε_t < 1` for every `t < T`, then for every real `ρ` the fraction of sample
points with `yᵢ F_T(i) ≤ ρ ∑_{t<T} α_t` is at most `2^T ∏_{t<T} √(ε_t^(1-ρ) (1 - ε_t)^(1+ρ))`.
-/
theorem adaBoost_margin_le (y : Fin m → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (H : ℕ → Fin m → ℝ) (T : ℕ) (hH : ∀ t < T, ∀ i, H t i = 1 ∨ H t i = -1)
    (hε : ∀ t < T, 0 < adaError y H t ∧ adaError y H t < 1) (ρ : ℝ) :
    ((Finset.univ.filter fun i ↦
        y i * adaScore y H T i ≤ ρ * ∑ t ∈ Finset.range T, adaAlpha y H t).card : ℝ) / m ≤
      2 ^ T * ∏ t ∈ Finset.range T,
        √(adaError y H t ^ (1 - ρ) * (1 - adaError y H t) ^ (1 + ρ)) := by
  set c := ρ * ∑ t ∈ Finset.range T, adaAlpha y H t with hc
  -- `1{u ≤ c} ≤ exp (c - u)`, summed over the sample.
  have hcard : ((Finset.univ.filter fun i ↦ y i * adaScore y H T i ≤ c).card : ℝ) ≤
      exp c * ∑ i, exp (-(y i * adaScore y H T i)) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← exp_add]
    split_ifs with h
    · rw [Nat.cast_one]
      exact one_le_exp (by linarith)
    · rw [Nat.cast_zero]
      exact (exp_pos _).le
  have hprod : 2 ^ T * ∏ t ∈ Finset.range T,
        √(adaError y H t ^ (1 - ρ) * (1 - adaError y H t) ^ (1 + ρ)) =
      exp c * ∏ t ∈ Finset.range T, (exp (-adaAlpha y H t) * (1 - adaError y H t) +
        exp (adaAlpha y H t) * adaError y H t) := by
    have h2 : (2 : ℝ) ^ T = ∏ _t ∈ Finset.range T, 2 := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hc, Finset.mul_sum, exp_sum, ← Finset.prod_mul_distrib, h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    obtain ⟨h0, h1⟩ := hε t (Finset.mem_range.1 ht)
    rw [adaAlpha_def, exp_mul_mul_exp_neg_mul_add h0 h1]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.cast_zero, div_zero]
    positivity
  rw [div_le_iff₀ (Nat.cast_pos.2 hm), hprod]
  calc _ ≤ _ := hcard
    _ = _ := by rw [sum_exp_neg_mul_adaScore_eq hy hH]; ring

/-- **AdaBoost training-error bound.** If the labels and the base predictions of the rounds
`t < T` take values `±1` and `0 < ε_t < 1` for every `t < T`, then the fraction of sample points
with `yᵢ F_T(i) ≤ 0` is at most `∏_{t<T} 2 √(ε_t (1 - ε_t))`. -/
theorem adaBoost_trainingError_le (y : Fin m → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (H : ℕ → Fin m → ℝ) (T : ℕ) (hH : ∀ t < T, ∀ i, H t i = 1 ∨ H t i = -1)
    (hε : ∀ t < T, 0 < adaError y H t ∧ adaError y H t < 1) :
    ((Finset.univ.filter fun i ↦ y i * adaScore y H T i ≤ 0).card : ℝ) / m ≤
      ∏ t ∈ Finset.range T, 2 * √(adaError y H t * (1 - adaError y H t)) := by
  have h := adaBoost_margin_le y hy H T hH hε 0
  simp only [zero_mul, sub_zero, add_zero, rpow_one] at h
  rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

/-- **The AdaBoost coefficient is a line search.** If the labels and the base predictions of
round `t` take values `±1` and `0 < ε_t < 1`, then `α_t` minimizes the exponential loss
`a ↦ ∑ᵢ exp (-yᵢ (F_t(i) + a H_t(i)))` along `H t`. -/
theorem adaAlpha_isMinOn (y : Fin m → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (H : ℕ → Fin m → ℝ) {t : ℕ} (hH : ∀ i, H t i = 1 ∨ H t i = -1)
    (hε : 0 < adaError y H t ∧ adaError y H t < 1) :
    IsMinOn (fun a : ℝ ↦ ∑ i, exp (-(y i * (adaScore y H t i + a * H t i)))) univ
      (adaAlpha y H t) := by
  refine isMinOn_univ_iff.2 fun a ↦ ?_
  simp only [sum_exp_neg_mul_adaScore_add hy hH]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ (exp_pos _).le)
  have h := exp_mul_mul_exp_neg_mul_add hε.1 hε.2 0
  simp only [zero_mul, exp_zero, one_mul, sub_zero, add_zero, rpow_one] at h
  rw [adaAlpha_def, h]
  exact two_mul_sqrt_le_exp_neg_mul_add hε.1.le hε.2.le a

/-- **AdaBoost** (Mohri–Rostamizadeh–Talwalkar, Theorems 7.2 and 7.7). If the labels and the base
predictions of the rounds `t < T` take values `±1` and `0 < ε_t < 1` for every `t < T`, then the
training error after `T` rounds is at most `∏ 2√(ε_t(1 - ε_t))`, which is at most
`exp(-2 ∑ (1/2 - ε_t)²)`; for every real `ρ` the fraction of margins `yᵢ F_T(i)` at most
`ρ ∑ α_t` is at most `2^T ∏ √(ε_t^(1-ρ)(1 - ε_t)^(1+ρ))`; and each `α_t` minimizes the
exponential loss along `H t`. -/
theorem adaBoost_bounds (y : Fin m → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (H : ℕ → Fin m → ℝ) (T : ℕ) (hH : ∀ t < T, ∀ i, H t i = 1 ∨ H t i = -1)
    (hε : ∀ t < T, 0 < adaError y H t ∧ adaError y H t < 1) :
    ((Finset.univ.filter fun i ↦ y i * adaScore y H T i ≤ 0).card : ℝ) / m ≤
        ∏ t ∈ Finset.range T, 2 * √(adaError y H t * (1 - adaError y H t)) ∧
      ∏ t ∈ Finset.range T, 2 * √(adaError y H t * (1 - adaError y H t)) ≤
        exp (-(2 * ∑ t ∈ Finset.range T, (1 / 2 - adaError y H t) ^ 2)) ∧
      (∀ ρ : ℝ,
        ((Finset.univ.filter fun i ↦
            y i * adaScore y H T i ≤ ρ * ∑ t ∈ Finset.range T, adaAlpha y H t).card : ℝ) / m ≤
          2 ^ T * ∏ t ∈ Finset.range T,
            √(adaError y H t ^ (1 - ρ) * (1 - adaError y H t) ^ (1 + ρ))) ∧
      ∀ t < T, IsMinOn (fun a : ℝ ↦ ∑ i, exp (-(y i * (adaScore y H t i + a * H t i)))) univ
        (adaAlpha y H t) := by
  refine ⟨adaBoost_trainingError_le y hy H T hH hε, ?_, adaBoost_margin_le y hy H T hH hε,
    fun t ht ↦ adaAlpha_isMinOn y hy H (hH t ht) (hε t ht)⟩
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, exp_sum]
  exact Finset.prod_le_prod₀ (fun t _ ↦ by positivity) fun t _ ↦
    two_mul_sqrt_mul_one_sub_le_exp _

end TauCeti
