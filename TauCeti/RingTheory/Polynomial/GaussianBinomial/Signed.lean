/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Binomial
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Nat.Choose.Basic

/-!
# Gaussian binomial coefficients with integer indices

For a unit `t` of a commutative ring, the Gaussian binomial coefficient `[n k]_t` extends to every
integer `n` by the reflection formula

`[-a k]_t = (-1)^k t^(-(a k + k (k - 1) / 2)) [a+k-1 k]_t` for `a > 0`.

For a negative lower index `k` the coefficient is zero, as for `TauCeti.gaussianBinomialInt`.

With this extension the product formula `[n k]_t (t;t)_k = ∏_{i<k} (1 - t^(n-i))` holds for every
integer `n` and every natural number `k`, with integer powers of `t`.
So for a negative upper index the coefficient is in general
not zero: `[-1 1]_t = -t⁻¹`. At `t = 1` it is the integer-valued binomial coefficient
`Ring.choose n k`.

Such coefficients occur in the product of a Nahm series with its image under `q ↦ q⁻¹`. The
coefficient of that product is a Gaussian binomial whose upper index is a linear form in the
summation variables, and this form can be negative.

The parameter is the standard one. `TauCeti.signedLaurentQuantumBinomial` is the corresponding
coefficient in the symmetric parameter `v`, with `t = v²`.

## Main definitions

* `TauCeti.signedGaussianBinomial t n k`: the coefficient `[n k]_t` for `n k : ℤ`.

## Main results

* `TauCeti.signedGaussianBinomial_mul_qPochhammer`: the product formula for every integer `n`.
* `TauCeti.eq_signedGaussianBinomial_of_mul_qPochhammer_eq`: the product formula determines the
  coefficient if `(t;t)_k` is not a zero divisor.
* `TauCeti.qPochhammer_zpow`: `(t^a;t)_k = [a+k-1 k]_t (t;t)_k` for every integer `a`.
* `TauCeti.signedGaussianBinomial_neg`, `TauCeti.signedGaussianBinomial_inv`: the reflection formula
  at every integer upper index, and inversion of the parameter `t`.
* `TauCeti.signedGaussianBinomial_succ`, `TauCeti.signedGaussianBinomial_succ'`: the two Pascal
  recursions in the upper index, for all integer indices.
* `TauCeti.signedGaussianBinomial_one_right`: the value `[n 1]_t` as a sum of powers of `t`.
* `TauCeti.signedGaussianBinomial_one`: the value at `t = 1`.

## References

* S. Formichella and A. Straub, *Gaussian binomial coefficients with negative arguments*,
  arXiv:1802.02684, Lemma 1.3.
-/

public section

open Finset

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The **Gaussian binomial coefficient** `[n k]_t` with integer indices, for a unit `t`. It is zero
for `k < 0`. For `n ≥ 0` and `k ≥ 0` it is `TauCeti.gaussianBinomial t n k`. For `n = -(a+1)` and
`k ≥ 0` it is `(-1)^k t^(-((a+1) k + k (k-1) / 2)) [a+k k]_t`. -/
noncomputable def signedGaussianBinomial (t : Rˣ) : ℤ → ℤ → R
  | .ofNat n, k => gaussianBinomialInt (t : R) n k
  | .negSucc a, .ofNat k => (-1) ^ k * ↑(t ^ (-((a + 1) * k + k.choose 2 : ℤ))) *
      gaussianBinomial (t : R) (a + k) k
  | .negSucc _, .negSucc _ => 0

/-- At a nonnegative upper index, this is the Gaussian binomial coefficient with an integer lower
index. -/
@[simp]
theorem signedGaussianBinomial_natCast_left (t : Rˣ) (n : ℕ) (k : ℤ) :
    signedGaussianBinomial t n k = gaussianBinomialInt (t : R) n k :=
  (rfl)

/-- At a numeric literal as upper index, this is the Gaussian binomial coefficient with an integer
lower index. -/
@[simp]
theorem signedGaussianBinomial_ofNat_left (t : Rˣ) (n : ℕ) [n.AtLeastTwo] (k : ℤ) :
    signedGaussianBinomial t (no_index (OfNat.ofNat n)) k =
      gaussianBinomialInt (t : R) (OfNat.ofNat n) k := by
  rw [← Nat.cast_ofNat (R := ℤ), signedGaussianBinomial_natCast_left]

/-- At natural indices, this is the ordinary Gaussian binomial coefficient. Not `@[simp]`: `simp`
proves it through `signedGaussianBinomial_natCast_left`. -/
theorem signedGaussianBinomial_natCast (t : Rˣ) (n k : ℕ) :
    signedGaussianBinomial t n k = gaussianBinomial (t : R) n k := by
  rw [signedGaussianBinomial_natCast_left, gaussianBinomialInt_natCast]

/-- The coefficient is zero at a negative lower index. -/
@[simp]
theorem signedGaussianBinomial_of_neg (t : Rˣ) (n : ℤ) {k : ℤ} (hk : k < 0) :
    signedGaussianBinomial t n k = 0 := by
  obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero hk
  cases n with
  | ofNat n => exact gaussianBinomialInt_negSucc _ n m
  | negSucc a => rfl

/-- The **reflection formula**, which defines the coefficient at a negative upper index. -/
theorem signedGaussianBinomial_neg_succ (t : Rˣ) (a k : ℕ) :
    signedGaussianBinomial t (-((a : ℤ) + 1)) k =
      (-1) ^ k * ↑(t ^ (-((a + 1) * k + k.choose 2 : ℤ))) * gaussianBinomial (t : R) (a + k) k := by
  rw [← Int.negSucc_eq]
  rfl

/-- `[n 0]_t = 1` for every integer `n`. -/
@[simp]
theorem signedGaussianBinomial_zero_right (t : Rˣ) (n : ℤ) : signedGaussianBinomial t n 0 = 1 := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, signedGaussianBinomial_natCast_left,
      gaussianBinomialInt_zero_right]
  | negSucc a =>
    rw [Int.negSucc_eq, ← Nat.cast_zero, signedGaussianBinomial_neg_succ]
    simp

/-- The reflection formula at `n = -a` for every natural number `a`. For `a = 0` both sides are
zero. -/
private theorem signedGaussianBinomial_neg_natCast_succ (t : Rˣ) (a k : ℕ) :
    signedGaussianBinomial t (-(a : ℤ)) (k + 1 : ℕ) =
      (-1) ^ (k + 1) * ↑(t ^ (-(a * (k + 1 : ℕ) + (k + 1).choose 2 : ℤ))) *
        gaussianBinomial (t : R) (a + k) (k + 1) := by
  cases a with
  | zero =>
    have h0 : -((0 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) := by simp
    rw [h0, signedGaussianBinomial_natCast, gaussianBinomial_eq_zero_of_lt (t : R) k.succ_pos,
      gaussianBinomial_eq_zero_of_lt (t : R) (show 0 + k < k + 1 by omega), mul_zero]
  | succ a =>
    have ha : ((a + 1 : ℕ) : ℤ) = a + 1 := by simp
    rw [ha, signedGaussianBinomial_neg_succ, show a + 1 + k = a + (k + 1) by omega]

/-- The **reflection formula** at every integer upper index:
`[-n k]_t = (-1)^k t^(-(n k + k (k-1) / 2)) [n+k-1 k]_t`. -/
theorem signedGaussianBinomial_neg (t : Rˣ) (n : ℤ) (k : ℕ) :
    signedGaussianBinomial t (-n) k =
      (-1) ^ k * ↑(t ^ (-(n * k + k.choose 2 : ℤ))) * signedGaussianBinomial t (n + k - 1) k := by
  rcases k with _ | k
  · simp
  obtain ⟨a, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [signedGaussianBinomial_neg_natCast_succ, ← signedGaussianBinomial_natCast]
    congr 2
    push_cast
    ring
  · rw [neg_neg, signedGaussianBinomial_natCast]
    rcases le_or_gt a k with h | h
    · have hk : -(a : ℤ) + (k + 1 : ℕ) - 1 = ((k - a : ℕ) : ℤ) := by omega
      rw [hk, signedGaussianBinomial_natCast, gaussianBinomial_eq_zero_of_lt _ (by omega),
        gaussianBinomial_eq_zero_of_lt _ (by omega), mul_zero]
    · have hk : -(a : ℤ) + (k + 1 : ℕ) - 1 = -((a - k : ℕ) : ℤ) := by omega
      have hsq : ((k + 1 : ℕ) : ℤ) ^ 2 = (k + 1 : ℕ) + 2 * (k + 1).choose 2 := by
        exact_mod_cast Nat.sq_eq_add_two_mul_choose_two (k + 1)
      have hexp : t ^ (-(-(a : ℤ) * (k + 1 : ℕ) + (k + 1).choose 2)) *
          t ^ (-((a - k : ℕ) * (k + 1 : ℕ) + (k + 1).choose 2 : ℤ)) = 1 := by
        rw [← zpow_add, ← zpow_zero t]
        congr 1
        push_cast [Nat.cast_sub h.le] at hsq ⊢
        linear_combination hsq
      have hexp' := congrArg (Units.val (α := R)) hexp
      simp only [Units.val_mul, Units.val_one] at hexp'
      have hsign : ((-1 : R) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by simp [← mul_pow]
      rw [hk, signedGaussianBinomial_neg_natCast_succ, Nat.sub_add_cancel h.le]
      linear_combination (-(1 : R)) * gaussianBinomial (t : R) a (k + 1) * hsign -
        (-1) ^ (k + 1) * (-1) ^ (k + 1) * gaussianBinomial (t : R) a (k + 1) *
          hexp'

/-- Inversion of the parameter: `[n k]_{t⁻¹} = t^(-k (n-k)) [n k]_t` for all integers `n` and
`k`. -/
theorem signedGaussianBinomial_inv (t : Rˣ) (n k : ℤ) :
    signedGaussianBinomial t⁻¹ n k = ↑(t ^ (-(k * (n - k)))) * signedGaussianBinomial t n k := by
  rcases lt_or_ge k 0 with hk | hk
  · simp [signedGaussianBinomial_of_neg _ _ hk]
  lift k to ℕ using hk
  have hnat (m : ℕ) : gaussianBinomial (↑t⁻¹ : R) (m + k) k =
      ↑(t ^ (-(k * m : ℤ))) * gaussianBinomial (t : R) (m + k) k := by
    rw [← pow_mul_gaussianBinomial_inv t m k, ← mul_assoc, ← Units.val_pow_eq_pow_val,
      ← Units.val_mul, ← zpow_natCast, ← zpow_add]
    simp [mul_comm]
  rcases n with n | a
  · rw [Int.ofNat_eq_natCast, signedGaussianBinomial_natCast, signedGaussianBinomial_natCast]
    rcases lt_or_ge n k with h | h
    · simp [gaussianBinomial_eq_zero_of_lt _ h]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [hnat]
      simp
  · have hsq : (k : ℤ) ^ 2 = k + 2 * k.choose 2 := by
      exact_mod_cast Nat.sq_eq_add_two_mul_choose_two k
    have hexp : t⁻¹ ^ (-((a + 1) * k + k.choose 2 : ℤ)) * t ^ (-(k * a : ℤ)) =
        t ^ (-(k * (-((a : ℤ) + 1) - k))) * t ^ (-((a + 1) * k + k.choose 2 : ℤ)) := by
      rw [inv_zpow', ← zpow_add, ← zpow_add]
      congr 1
      linear_combination -hsq
    rw [Int.negSucc_eq, signedGaussianBinomial_neg_succ, signedGaussianBinomial_neg_succ, hnat]
    have h := congrArg Units.val hexp
    simp only [Units.val_mul] at h
    linear_combination (-1) ^ k * gaussianBinomial (t : R) (a + k) k * h

/-- The **Pascal recursion** `[n+1 k]_t = [n k-1]_t + t^k [n k]_t` for all integers `n` and `k`. -/
theorem signedGaussianBinomial_succ (t : Rˣ) (n k : ℤ) :
    signedGaussianBinomial t (n + 1) k =
      signedGaussianBinomial t n (k - 1) + ↑(t ^ k) * signedGaussianBinomial t n k := by
  rcases lt_or_ge k 0 with hk | hk
  · simp [signedGaussianBinomial_of_neg _ _ hk,
      signedGaussianBinomial_of_neg _ _ (show k - 1 < 0 by omega)]
  lift k to ℕ using hk
  rcases k with _ | k
  · simp [signedGaussianBinomial_of_neg]
  rw [show ((k + 1 : ℕ) : ℤ) - 1 = k by omega]
  rcases n with m | a
  · have hm : Int.ofNat m + 1 = ((m + 1 : ℕ) : ℤ) := by simp
    rw [hm, Int.ofNat_eq_natCast, signedGaussianBinomial_natCast, signedGaussianBinomial_natCast,
      signedGaussianBinomial_natCast, gaussianBinomial_succ_succ, zpow_natCast,
      Units.val_pow_eq_pow_val]
  · have hn : Int.negSucc a + 1 = -(a : ℤ) := by
      rw [Int.negSucc_eq]
      ring
    -- The three powers of `t` are `P`, `P t^a` and `P t^(-(k+1))`.
    have h₁ : ((t ^ (-((a + 1) * k + k.choose 2 : ℤ)) : Rˣ) : R) =
        ↑(t ^ (-(a * (k + 1 : ℕ) + (k + 1).choose 2 : ℤ))) * (t : R) ^ a := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
        Nat.succ_choose_two]
      congr 2
      push_cast
      ring
    have h₂ : ((t ^ ((k + 1 : ℕ) : ℤ) : Rˣ) : R) *
        ↑(t ^ (-((a + 1) * (k + 1 : ℕ) + (k + 1).choose 2 : ℤ))) =
          ↑(t ^ (-(a * (k + 1 : ℕ) + (k + 1).choose 2 : ℤ))) := by
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      ring
    have hP := gaussianBinomial_succ_succ' (t : R) (a + k) k
    rw [Nat.add_sub_cancel] at hP
    rw [hn, Int.negSucc_eq, signedGaussianBinomial_neg_natCast_succ,
      signedGaussianBinomial_neg_succ, signedGaussianBinomial_neg_succ, ← add_assoc, hP, h₁]
    linear_combination ((-1) ^ k * ((t : R) ^ a * gaussianBinomial (t : R) (a + k) k +
      gaussianBinomial (t : R) (a + k) (k + 1))) * h₂

/-- The mirrored **Pascal recursion** `[n+1 k]_t = t^(n+1-k) [n k-1]_t + [n k]_t` for all integers
`n` and `k`. -/
theorem signedGaussianBinomial_succ' (t : Rˣ) (n k : ℤ) :
    signedGaussianBinomial t (n + 1) k =
      ↑(t ^ (n + 1 - k)) * signedGaussianBinomial t n (k - 1) + signedGaussianBinomial t n k := by
  rcases lt_or_ge k 0 with hk | hk
  · simp [signedGaussianBinomial_of_neg _ _ hk,
      signedGaussianBinomial_of_neg _ _ (show k - 1 < 0 by omega)]
  lift k to ℕ using hk
  rcases k with _ | k
  · simp [signedGaussianBinomial_of_neg]
  rw [show ((k + 1 : ℕ) : ℤ) - 1 = k by omega]
  rcases n with m | a
  · have hm : Int.ofNat m + 1 = ((m + 1 : ℕ) : ℤ) := by simp
    rw [hm, Int.ofNat_eq_natCast, signedGaussianBinomial_natCast, signedGaussianBinomial_natCast,
      signedGaussianBinomial_natCast, gaussianBinomial_succ_succ']
    rcases lt_or_ge m k with h | h
    · rw [gaussianBinomial_eq_zero_of_lt (t : R) h, mul_zero, mul_zero]
    · rw [show ((m + 1 : ℕ) : ℤ) - (k + 1 : ℕ) = (m - k : ℕ) by omega, zpow_natCast,
        Units.val_pow_eq_pow_val]
  · have hn : Int.negSucc a + 1 = -(a : ℤ) := by
      rw [Int.negSucc_eq]
      ring
    have h₁ : ((t ^ (-(a : ℤ) - (k + 1 : ℕ)) : Rˣ) : R) *
        ↑(t ^ (-((a + 1) * k + k.choose 2 : ℤ))) =
          ↑(t ^ (-((a + 1) * (k + 1 : ℕ) + (k + 1).choose 2 : ℤ))) := by
      rw [← Units.val_mul, ← zpow_add, Nat.succ_choose_two]
      congr 2
      push_cast
      ring
    have h₂ : ((t ^ (-((a + 1) * (k + 1 : ℕ) + (k + 1).choose 2 : ℤ)) : Rˣ) : R) *
        (t : R) ^ (k + 1) = ↑(t ^ (-(a * (k + 1 : ℕ) + (k + 1).choose 2 : ℤ))) := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
      congr 2
      ring
    rw [hn, Int.negSucc_eq, signedGaussianBinomial_neg_natCast_succ,
      signedGaussianBinomial_neg_succ, signedGaussianBinomial_neg_succ, ← add_assoc,
      gaussianBinomial_succ_succ]
    linear_combination (-(-1 : R) ^ k * gaussianBinomial (t : R) (a + k) k) * h₁ +
      ((-1) ^ k * gaussianBinomial (t : R) (a + k) (k + 1)) * h₂

/-- The value `[n 1]_t` is `1 + t + ⋯ + t^(n-1)` for `n ≥ 0` and `-(t⁻¹ + ⋯ + t^n)` for `n ≤ 0`. One
of the two sums is empty. -/
theorem signedGaussianBinomial_one_right (t : Rˣ) (n : ℤ) :
    signedGaussianBinomial t n 1 =
      ∑ i ∈ range n.toNat, (t : R) ^ i - ∑ i ∈ range (-n).toNat, ((t⁻¹ : Rˣ) : R) ^ (i + 1) := by
  have key (m : ℤ) : signedGaussianBinomial t (m + 1) 1 =
      1 + (t : R) * signedGaussianBinomial t m 1 := by
    simpa using signedGaussianBinomial_succ t m 1
  have h0 : signedGaussianBinomial t 0 1 = 0 := by
    simpa using signedGaussianBinomial_natCast t 0 1
  have hpos (m : ℕ) : signedGaussianBinomial t m 1 = ∑ i ∈ range m, (t : R) ^ i := by
    induction m with
    | zero => simpa using h0
    | succ m ih =>
      rw [Nat.cast_succ, key, ih, sum_range_succ', pow_zero, mul_sum, add_comm]
      simp only [pow_succ']
  have hneg (a : ℕ) : signedGaussianBinomial t (-(a : ℤ)) 1 =
      -∑ i ∈ range a, ((t⁻¹ : Rˣ) : R) ^ (i + 1) := by
    induction a with
    | zero => simpa using h0
    | succ a ih =>
      have hk := key (-((a + 1 : ℕ) : ℤ))
      rw [show -((a + 1 : ℕ) : ℤ) + 1 = -(a : ℤ) by omega, ih] at hk
      have hs : ∑ i ∈ range a, ((t⁻¹ : Rˣ) : R) ^ (i + 1 + 1) =
          ((t⁻¹ : Rˣ) : R) * ∑ i ∈ range a, ((t⁻¹ : Rˣ) : R) ^ (i + 1) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ ↦ pow_succ' _ _
      rw [sum_range_succ', hs]
      linear_combination (-signedGaussianBinomial t (-((a + 1 : ℕ) : ℤ)) 1) * t.inv_mul -
        ((t⁻¹ : Rˣ) : R) * hk
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [hpos]
    simp
  · rw [hneg]
    simp

/-- Ring homomorphisms preserve the coefficient. -/
@[simp]
theorem map_signedGaussianBinomial {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (t : Rˣ) (n k : ℤ) : f (signedGaussianBinomial t n k) =
      signedGaussianBinomial (Units.map (f : R →* S) t) n k := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [signedGaussianBinomial_of_neg _ _ hk, signedGaussianBinomial_of_neg _ _ hk, map_zero]
  lift k to ℕ using hk
  cases n with
  | ofNat n => simp
  | negSucc a =>
    rw [Int.negSucc_eq, signedGaussianBinomial_neg_succ, signedGaussianBinomial_neg_succ]
    simp [← map_zpow]

/-- The product formula at a negative upper index: the inverse-parameter formula
`TauCeti.qPochhammer_inv` at `x = t^(a+1)`, with the power of `t` from the reflection formula. -/
private theorem prod_one_sub_zpow_neg (t : Rˣ) (a k : ℕ) :
    ∏ i ∈ range k, (1 - ((t ^ (-((a : ℤ) + 1) - i) : Rˣ) : R)) =
      (-1) ^ k * ↑(t ^ (-((a + 1) * k + k.choose 2 : ℤ))) *
        ∏ i ∈ range k, (1 - (t : R) ^ (a + 1 + i)) := by
  have hfactor (i : ℕ) : t ^ (-((a : ℤ) + 1) - i) = (t ^ (a + 1))⁻¹ * t⁻¹ ^ i := by
    rw [inv_pow, ← mul_inv, ← pow_add, ← zpow_natCast, ← zpow_neg]
    congr 1
    push_cast
    ring
  have hscalar : (t ^ (a + 1))⁻¹ ^ k * t⁻¹ ^ (k * (k - 1) / 2) =
      t ^ (-((a + 1) * k + k.choose 2 : ℤ)) := by
    rw [← Nat.choose_two_right, inv_pow, inv_pow, ← mul_inv, ← pow_mul, ← pow_add, ← zpow_natCast,
      ← zpow_neg]
    congr 1
  have h := qPochhammer_inv (t ^ (a + 1)) t k
  rw [mul_assoc ((-1 : R) ^ k), ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val t⁻¹,
    ← Units.val_mul, hscalar, qPochhammer_def, qPochhammer_def] at h
  simpa only [hfactor, Units.val_mul, Units.val_pow_eq_pow_val, ← pow_add] using h

/-- **The product formula for an integer upper index**: `[n k]_t (t;t)_k = ∏_{i<k} (1 - t^(n-i))`
for every integer `n`. -/
theorem signedGaussianBinomial_mul_qPochhammer (t : Rˣ) (n : ℤ) (k : ℕ) :
    signedGaussianBinomial t n k * qPochhammer (t : R) t k =
      ∏ i ∈ range k, (1 - ((t ^ (n - i) : Rˣ) : R)) := by
  rcases n with m | m
  · rw [Int.ofNat_eq_natCast, signedGaussianBinomial_natCast, gaussianBinomial_mul_qPochhammer]
    rcases le_or_gt k m with h | h
    · refine prod_congr rfl fun i hi ↦ ?_
      rw [← Nat.cast_sub (by have := mem_range.1 hi; omega), zpow_natCast, Units.val_pow_eq_pow_val]
    · -- Both products contain the factor `1 - t^0` with `i = m`.
      rw [prod_eq_zero (mem_range.2 h) (by simp), prod_eq_zero (mem_range.2 h) (by simp)]
  · rw [Int.negSucc_eq, signedGaussianBinomial_neg_succ, mul_assoc,
      gaussianBinomial_mul_qPochhammer, prod_one_sub_zpow_neg, ← prod_range_reflect]
    congr 1
    refine prod_congr rfl fun i hi ↦ ?_
    have := mem_range.1 hi
    congr 2
    omega

/-- For every integer `a`, `(t^a;t)_k = [a+k-1 k]_t (t;t)_k`. -/
theorem qPochhammer_zpow (t : Rˣ) (a : ℤ) (k : ℕ) :
    qPochhammer ((t ^ a : Rˣ) : R) t k =
      signedGaussianBinomial t (a + k - 1) k * qPochhammer (t : R) t k := by
  rw [signedGaussianBinomial_mul_qPochhammer, qPochhammer_def, ← prod_range_reflect]
  refine prod_congr rfl fun i hi ↦ ?_
  have := mem_range.1 hi
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
  congr 3
  omega

/-- The product formula determines the coefficient if `(t;t)_k` is not a zero divisor. This applies
to the variable of the ring of Laurent polynomials over `ℤ`. -/
theorem eq_signedGaussianBinomial_of_mul_qPochhammer_eq {t : Rˣ} {n : ℤ} {k : ℕ} {x : R}
    (ht : IsRightRegular (qPochhammer (t : R) t k))
    (hx : x * qPochhammer (t : R) t k = ∏ i ∈ range k, (1 - ((t ^ (n - i) : Rˣ) : R))) :
    x = signedGaussianBinomial t n k :=
  ht (hx.trans (signedGaussianBinomial_mul_qPochhammer t n k).symm)

/-- At `t = 1` the coefficient is the integer-valued binomial coefficient `Ring.choose n k`. -/
@[simp]
theorem signedGaussianBinomial_one (n : ℤ) (k : ℕ) :
    signedGaussianBinomial (1 : Rˣ) n k = ((Ring.choose n k : ℤ) : R) := by
  rcases n with m | m
  · simp [Ring.choose_natCast]
  · have he : (m : ℤ) + 1 + k - 1 = (m + k : ℕ) := by
      push_cast
      ring
    rw [Int.negSucc_eq, signedGaussianBinomial_neg_succ, Ring.choose_neg, he, Ring.choose_natCast]
    simp [Int.negOnePow_def, Units.smul_def]

/-- `[-1 1]_t = -t⁻¹`: at a negative upper index the coefficient need not vanish. -/
theorem signedGaussianBinomial_neg_one_one (t : Rˣ) :
    signedGaussianBinomial t (-1) 1 = -((t⁻¹ : Rˣ) : R) := by
  rw [signedGaussianBinomial_one_right]
  simp

end TauCeti
