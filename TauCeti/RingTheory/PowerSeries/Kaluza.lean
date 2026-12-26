/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Kaluza's lemma

Let `f = ∑ aₙ Xⁿ` be a power series over a linearly ordered commutative ring with nonnegative
coefficients that are log-convex, `aₙ₊₁² ≤ aₙ aₙ₊₂`. Then all coefficients of its inverse, except
the constant one, are nonpositive. If the coefficients are strictly log-convex, they are negative.

If one of the coefficients is `0`, then `f` is constant. Otherwise, for `g = ∑ bₙ Xⁿ` with
`f g = 1`, comparing the coefficients `n + 1` and `n` of `f g` gives
`aₙ a₀ bₙ₊₁ = ∑_{1 ≤ i ≤ n} (aₙ₊₁ aₙ₋ᵢ - aₙ aₙ₊₁₋ᵢ) bᵢ` for `n ≥ 1`, and log-convexity makes the
weights nonnegative, so the claim follows by induction.

## Main results

* `PowerSeries.coeff_nonpos_of_mul_eq_one_of_sq_le`: **Kaluza's lemma**.
* `PowerSeries.coeff_neg_of_mul_eq_one_of_sq_lt`: its strict form.

## References

* T. Kaluza, *Über die Koeffizienten reziproker Potenzreihen*, Math. Z. 28 (1928), 161–170.
-/

public section

open Finset

namespace PowerSeries

variable {R : Type*} [CommRing R] {f g : R⟦X⟧}

-- The recursion for the coefficients of the inverse of `f`, multiplied by `aₙ`.
private theorem coeff_mul_coeff_zero_mul_coeff_succ (h : f * g = 1) (n : ℕ) :
    coeff n f * coeff 0 f * coeff (n + 1) g =
      ∑ i ∈ range n, (coeff (n + 1) f * coeff (n - 1 - i) f - coeff n f * coeff (n - i) f) *
        coeff (i + 1) g - coeff (n + 1) f * coeff n (1 : R⟦X⟧) := by
  have h₀ := congrArg (coeff n) h
  have h₁ := congrArg (coeff (n + 1)) h
  rw [mul_comm, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ'] at h₀ h₁
  rw [sum_range_succ, coeff_one (n + 1), ite_eq_right n.succ_ne_zero] at h₁
  simp only [Nat.sub_zero, Nat.sub_self, Nat.add_sub_add_right] at h₀ h₁
  have hsum : ∑ i ∈ range n, (coeff (n + 1) f * coeff (n - 1 - i) f - coeff n f * coeff (n - i) f) *
      coeff (i + 1) g = coeff (n + 1) f * ∑ i ∈ range n, coeff (i + 1) g * coeff (n - (i + 1)) f -
        coeff n f * ∑ i ∈ range n, coeff (i + 1) g * coeff (n - i) f := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Nat.sub_sub, add_comm 1 i]
    ring
  rw [hsum]
  linear_combination coeff n f * h₁ - coeff (n + 1) f * h₀

variable [LinearOrder R] [IsStrictOrderedRing R]

-- Log-convexity of neighbouring coefficients gives it for all pairs.
private theorem coeff_mul_coeff_succ_le (hf : ∀ n, 0 < coeff n f)
    (hlog : ∀ n, coeff (n + 1) f ^ 2 ≤ coeff n f * coeff (n + 2) f) {i n : ℕ} (hin : i ≤ n) :
    coeff n f * coeff (i + 1) f ≤ coeff (n + 1) f * coeff i f := by
  induction n, hin using Nat.le_induction with
  | base => rw [mul_comm]
  | succ n _ ih =>
    refine le_of_mul_le_mul_left ?_ (hf n)
    have h₁ := mul_le_mul_of_nonneg_left ih (hf (n + 1)).le
    have h₂ := mul_le_mul_of_nonneg_right (hlog n) (hf i).le
    linarith

private theorem coeff_mul_coeff_succ_lt (hf : ∀ n, 0 < coeff n f)
    (hlog : ∀ n, coeff (n + 1) f ^ 2 < coeff n f * coeff (n + 2) f) {i n : ℕ} (hin : i < n) :
    coeff n f * coeff (i + 1) f < coeff (n + 1) f * coeff i f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hin)
  refine lt_of_mul_lt_mul_left ?_ (hf n).le
  have h₁ := mul_le_mul_of_nonneg_left
    (coeff_mul_coeff_succ_le hf (fun n ↦ (hlog n).le) (Nat.lt_succ_iff.1 hin)) (hf (n + 1)).le
  have h₂ := mul_lt_mul_of_pos_right (hlog n) (hf i)
  linarith

private theorem coeff_zero_ne_zero_of_mul_eq_one (h : f * g = 1) :
    coeff 0 f ≠ 0 := by
  intro h₀
  have := congrArg (coeff 0) h
  rw [coeff_zero_eq_constantCoeff_apply] at h₀ this
  rw [map_mul, h₀, zero_mul, coeff_zero_one] at this
  exact zero_ne_one this

-- If one coefficient of `f` vanishes, then `f` is constant.
private theorem forall_coeff_pos_or_forall_coeff_succ_eq_zero (hf : ∀ n, 0 ≤ coeff n f)
    (hlog : ∀ n, coeff (n + 1) f ^ 2 ≤ coeff n f * coeff (n + 2) f) (h : f * g = 1) :
    (∀ n, 0 < coeff n f) ∨ ∀ n, coeff (n + 1) f = 0 := by
  have hsq {n : ℕ} (hn : coeff n f * coeff (n + 2) f = 0) : coeff (n + 1) f = 0 :=
    (pow_eq_zero_iff two_ne_zero).1 (((hlog n).trans_eq hn).antisymm (sq_nonneg _))
  by_cases h₁ : coeff 1 f = 0
  · refine Or.inr fun n ↦ ?_
    induction n with
    | zero => exact h₁
    | succ n ih => exact hsq (by rw [ih, zero_mul])
  · have H (n : ℕ) : coeff n f ≠ 0 ∧ coeff (n + 1) f ≠ 0 := by
      induction n with
      | zero => exact ⟨coeff_zero_ne_zero_of_mul_eq_one h, h₁⟩
      | succ n ih => exact ⟨ih.2, fun h₂ ↦ ih.2 (hsq (by rw [h₂, mul_zero]))⟩
    exact Or.inl fun n ↦ (hf n).lt_of_ne' (H n).1

/-- **Kaluza's lemma.** If `f` has nonnegative log-convex coefficients, then the coefficients of its
inverse `g`, except the constant one, are nonpositive. -/
theorem coeff_nonpos_of_mul_eq_one_of_sq_le (hf : ∀ n, 0 ≤ coeff n f)
    (hlog : ∀ n, coeff (n + 1) f ^ 2 ≤ coeff n f * coeff (n + 2) f) (h : f * g = 1) {n : ℕ}
    (hn : n ≠ 0) : coeff n g ≤ 0 := by
  rcases forall_coeff_pos_or_forall_coeff_succ_eq_zero hf hlog h with hpos | hzero
  · induction n using Nat.strong_induction_on with
    | _ n ih =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
      refine nonpos_of_mul_nonpos_right ?_ (mul_pos (hpos n) (hpos 0))
      rw [coeff_mul_coeff_zero_mul_coeff_succ h]
      have hone : 0 ≤ coeff n (1 : R⟦X⟧) := by
        rw [coeff_one]
        split_ifs <;> simp
      refine sub_nonpos_of_le ((sum_nonpos fun i hi ↦ ?_).trans (mul_nonneg (hf _) hone))
      have hi := mem_range.1 hi
      have hw := coeff_mul_coeff_succ_le hpos hlog (show n - 1 - i ≤ n by lia)
      rw [show n - 1 - i + 1 = n - i by lia] at hw
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hw) (ih _ (by lia) (by lia))
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    have hf₀ : f = C (coeff 0 f) := by
      ext (_ | n)
      · simp
      · rw [hzero, coeff_C, ite_eq_right n.succ_ne_zero]
    have hg := congrArg (coeff (n + 1)) h
    rw [hf₀, coeff_C_mul, coeff_one, ite_eq_right n.succ_ne_zero] at hg
    exact ((mul_eq_zero.1 hg).resolve_left (coeff_zero_ne_zero_of_mul_eq_one h)).le

/-- **Kaluza's lemma, strict form.** If `f` has nonnegative strictly log-convex coefficients, then
the coefficients of its inverse `g`, except the constant one, are negative. -/
theorem coeff_neg_of_mul_eq_one_of_sq_lt (hf : ∀ n, 0 ≤ coeff n f)
    (hlog : ∀ n, coeff (n + 1) f ^ 2 < coeff n f * coeff (n + 2) f) (h : f * g = 1) {n : ℕ}
    (hn : n ≠ 0) : coeff n g < 0 := by
  replace hf (n : ℕ) : 0 < coeff n f := (hf n).lt_of_ne' fun h₀ ↦ by
    have := hlog n
    rw [h₀, zero_mul] at this
    exact this.not_ge (sq_nonneg _)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    refine neg_of_mul_neg_right ?_ (mul_pos (hf n) (hf 0)).le
    rw [coeff_mul_coeff_zero_mul_coeff_succ h, coeff_one]
    rcases eq_or_ne n 0 with rfl | hn₀
    · simpa using hf 1
    rw [ite_eq_right hn₀, mul_zero, sub_zero]
    refine sum_neg (fun i hi ↦ ?_) (nonempty_range_iff.2 hn₀)
    have hi := mem_range.1 hi
    have hw := coeff_mul_coeff_succ_lt hf hlog (show n - 1 - i < n by lia)
    rw [show n - 1 - i + 1 = n - i by lia] at hw
    exact mul_neg_of_pos_of_neg (sub_pos.2 hw) (ih _ (by lia) (by lia))

end PowerSeries
