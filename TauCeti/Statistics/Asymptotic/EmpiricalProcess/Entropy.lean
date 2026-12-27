/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Real

/-!
# Metric and bracketing entropy integrands

In empirical process theory, both the bracketing entropy integral and the uniform covering entropy
integral integrate the transform `N ↦ √(log N)` applied to extended-natural covering or bracketing
numbers `N : ℕ∞`, sending `⊤` to `⊤` and finite values `n : ℕ` to `ENNReal.ofReal √(log n)`.

This module exports `ENat.sqrtLog` together with its basic evaluation, vanishing, infinity and
monotonicity lemmas for reuse across bracketing and covering entropy developments.

## Main definitions

* `ENat.sqrtLog n`: the extended-nonnegative-real transform `√(log n)` on `ℕ∞`, with `⊤ ↦ ⊤`.

## Main results

* `ENat.sqrtLog_def`, `ENat.sqrtLog_top`, `ENat.sqrtLog_natCast`, `ENat.sqrtLog_zero`,
  `ENat.sqrtLog_one`: evaluation rules.
* `ENat.sqrtLog_eq_top_iff`, `ENat.sqrtLog_lt_top_iff`, `ENat.sqrtLog_eq_zero_iff`:
  characterizations of `∞`, finiteness and vanishing.
* `ENat.sqrtLog_mono`: monotonicity of `ENat.sqrtLog`.
-/

public section

noncomputable section

open scoped ENNReal

namespace ENat

/-- The entropy integrand `√(log n)` of an extended natural number `n : ℕ∞`, valued in `ℝ≥0∞`,
sending `⊤` to `⊤` and a finite `n : ℕ` to `ENNReal.ofReal (Real.sqrt (Real.log n))`. -/
def sqrtLog (n : ℕ∞) : ℝ≥0∞ :=
  if n = ⊤ then ⊤ else ENNReal.ofReal (Real.sqrt (Real.log n.toNat))

/-- Unfolding lemma for `ENat.sqrtLog`. -/
theorem sqrtLog_def (n : ℕ∞) :
    n.sqrtLog = if n = ⊤ then ⊤ else ENNReal.ofReal (Real.sqrt (Real.log n.toNat)) :=
  (rfl)

/-- The entropy integrand at `⊤` is `⊤`. -/
@[simp]
theorem sqrtLog_top : (⊤ : ℕ∞).sqrtLog = ⊤ := by
  simp [sqrtLog_def]

/-- The entropy integrand at a natural number `n` is `ENNReal.ofReal (Real.sqrt (Real.log n))`. -/
@[simp]
theorem sqrtLog_natCast {n : ℕ} :
    (n : ℕ∞).sqrtLog = ENNReal.ofReal (Real.sqrt (Real.log n)) := by
  simp [sqrtLog_def]

/-- The entropy integrand at `0` is `0`. -/
@[simp]
theorem sqrtLog_zero : (0 : ℕ∞).sqrtLog = 0 := by
  simpa using sqrtLog_natCast (n := 0)

/-- The entropy integrand at `1` is `0`. -/
@[simp]
theorem sqrtLog_one : (1 : ℕ∞).sqrtLog = 0 := by
  simpa using sqrtLog_natCast (n := 1)

/-- The entropy integrand is `⊤` if and only if its argument is `⊤`. -/
@[simp]
theorem sqrtLog_eq_top_iff {n : ℕ∞} : n.sqrtLog = ⊤ ↔ n = ⊤ := by
  induction n using ENat.recTopCoe <;> simp

/-- The entropy integrand is finite if and only if its argument is finite. -/
theorem sqrtLog_lt_top_iff {n : ℕ∞} : n.sqrtLog < ⊤ ↔ n < ⊤ := by
  simp [lt_top_iff_ne_top]

/-- The entropy integrand vanishes if and only if its argument is at most `1`. -/
@[simp]
theorem sqrtLog_eq_zero_iff {n : ℕ∞} : n.sqrtLog = 0 ↔ n ≤ 1 := by
  induction n using ENat.recTopCoe with
  | top => simp
  | coe k =>
    rw [sqrtLog_natCast, ENNReal.ofReal_eq_zero, Nat.cast_le_one]
    rcases le_or_gt k 1 with hk | hk
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl <;> simp
    · have h1 : (1 : ℝ) < k := by exact_mod_cast hk
      simp [hk.not_ge, (Real.sqrt_pos.2 (Real.log_pos h1)).not_ge]

/-- The entropy integrand `n ↦ √(log n)` is monotone on `ℕ∞`. -/
theorem sqrtLog_mono : Monotone ENat.sqrtLog := by
  intro a b hab
  induction b using ENat.recTopCoe with
  | top => simp
  | coe n =>
    induction a using ENat.recTopCoe with
    | top => exact absurd hab (not_le.2 (ENat.natCast_lt_top n))
    | coe m =>
      rw [sqrtLog_natCast, sqrtLog_natCast]
      refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
      have hmn : m ≤ n := Nat.cast_le.1 hab
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [Nat.cast_zero, Real.log_zero]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · exact Real.log_nonneg (Nat.one_le_cast.2 hn)
      · exact Real.log_le_log (Nat.cast_pos.2 hm) (Nat.cast_le.2 hmn)

end ENat
