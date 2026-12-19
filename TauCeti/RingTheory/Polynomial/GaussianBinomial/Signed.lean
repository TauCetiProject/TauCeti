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

/-!
# Gaussian binomial coefficients with an integer upper index

For a unit `t` of a commutative ring, the Gaussian binomial coefficient `[n k]_t` extends to every
integer `n` by the reflection formula

`[-a k]_t = (-1)^k t^(-(a k + k (k - 1) / 2)) [a+k-1 k]_t` for `a > 0`.

With this extension the product formula `[n k]_t (t;t)_k = ∏_{i<k} (1 - t^(n-i))` holds for every
integer `n`, with integer powers of `t`. So for a negative upper index the coefficient is in general
not zero: `[-1 1]_t = -t⁻¹`. At `t = 1` it is the integer-valued binomial coefficient
`Ring.choose n k`.

Such coefficients occur in the product of a Nahm series with its image under `q ↦ q⁻¹`. The
coefficient of that product is a Gaussian binomial whose upper index is a linear form in the
summation variables, and this form can be negative.

The parameter is the standard one. `TauCeti.signedLaurentQuantumBinomial` is the corresponding
coefficient in the symmetric parameter `v`, with `t = v²`.

## Main definitions

* `TauCeti.signedGaussianBinomial t n k`: the coefficient `[n k]_t` for `n : ℤ`.

## Main results

* `TauCeti.signedGaussianBinomial_mul_qPochhammer`: the product formula for every integer `n`.
* `TauCeti.eq_signedGaussianBinomial_of_mul_qPochhammer_eq`: the product formula determines the
  coefficient if `(t;t)_k` is not a zero divisor.
* `TauCeti.signedGaussianBinomial_one_left`: the value at `t = 1`.

## References

* S. Formichella and A. Straub, *Gaussian binomial coefficients with negative arguments*,
  arXiv:1802.02684, Lemma 1.3.
-/

public section

open Finset

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The **Gaussian binomial coefficient** `[n k]_t` with an integer upper index `n`, for a unit `t`.
For `n ≥ 0` it is `TauCeti.gaussianBinomial t n k`. For `n = -(a+1)` it is
`(-1)^k t^(-((a+1) k + k (k-1) / 2)) [a+k k]_t`. -/
noncomputable def signedGaussianBinomial (t : Rˣ) : ℤ → ℕ → R
  | .ofNat n, k => gaussianBinomial (t : R) n k
  | .negSucc a, k => (-1) ^ k * ↑(t ^ (-((a + 1) * k + k.choose 2 : ℤ))) *
      gaussianBinomial (t : R) (a + k) k

/-- At a nonnegative upper index, this is the ordinary Gaussian binomial coefficient. -/
@[simp]
theorem signedGaussianBinomial_natCast (t : Rˣ) (n k : ℕ) :
    signedGaussianBinomial t n k = gaussianBinomial (t : R) n k :=
  (rfl)

/-- The **reflection formula**, which defines the coefficient at a negative upper index. -/
theorem signedGaussianBinomial_neg_succ (t : Rˣ) (a k : ℕ) :
    signedGaussianBinomial t (-((a : ℤ) + 1)) k =
      (-1) ^ k * ↑(t ^ (-((a + 1) * k + k.choose 2 : ℤ))) * gaussianBinomial (t : R) (a + k) k :=
  (rfl)

/-- `[n 0]_t = 1` for every integer `n`. -/
@[simp]
theorem signedGaussianBinomial_zero_right (t : Rˣ) (n : ℤ) : signedGaussianBinomial t n 0 = 1 := by
  rcases n with n | a
  · simp [signedGaussianBinomial]
  · simp [signedGaussianBinomial]

/-- Ring homomorphisms preserve the coefficient. -/
theorem map_signedGaussianBinomial {S : Type*} [CommRing S] (f : R →+* S) (t : Rˣ) (n : ℤ)
    (k : ℕ) : f (signedGaussianBinomial t n k) =
      signedGaussianBinomial (Units.map (f : R →* S) t) n k := by
  rcases n with n | a
  · simp [signedGaussianBinomial, map_gaussianBinomial]
  · simp [signedGaussianBinomial, map_gaussianBinomial, ← map_zpow]

/-- The factors of the product formula at a negative upper index: `1 - t^(-b)` is `-t^(-b)` times
`1 - t^b`, and the powers of `t` multiply to the power in the reflection formula. -/
private theorem prod_one_sub_zpow_neg (t : Rˣ) (a k : ℕ) :
    ∏ i ∈ range k, (1 - ((t ^ (-((a : ℤ) + 1) - i) : Rˣ) : R)) =
      (-1) ^ k * ↑(t ^ (-((a + 1) * k + k.choose 2 : ℤ))) *
        ∏ i ∈ range k, (1 - (t : R) ^ (a + 1 + i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hchoose : ((k + 1).choose 2 : ℤ) = k + k.choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
      push_cast
      ring
    have hexp : (-((a + 1) * (k + 1 : ℕ) + (k + 1).choose 2 : ℤ)) =
        -((a + 1) * k + k.choose 2 : ℤ) + (-((a : ℤ) + 1) - k) := by
      rw [hchoose]
      push_cast
      ring
    have hinv : ((t ^ (-((a : ℤ) + 1) - k) : Rˣ) : R) * (t : R) ^ (a + 1 + k) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
      simp
    rw [prod_range_succ, prod_range_succ, ih, hexp, zpow_add, Units.val_mul, pow_succ]
    linear_combination (-(-1 : R) ^ k * ↑(t ^ (-((a + 1) * k + k.choose 2 : ℤ))) *
      ∏ i ∈ range k, (1 - (t : R) ^ (a + 1 + i))) * hinv

/-- **The product formula for an integer upper index**: `[n k]_t (t;t)_k = ∏_{i<k} (1 - t^(n-i))`
for every integer `n`. -/
theorem signedGaussianBinomial_mul_qPochhammer (t : Rˣ) (n : ℤ) (k : ℕ) :
    signedGaussianBinomial t n k * qPochhammer (t : R) t k =
      ∏ i ∈ range k, (1 - ((t ^ (n - i) : Rˣ) : R)) := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m : ℕ, n = m ∨ n = -((m : ℤ) + 1) := by
    rcases n with m | m
    · exact ⟨m, .inl rfl⟩
    · exact ⟨m, .inr (Int.negSucc_eq m)⟩
  · rw [signedGaussianBinomial_natCast, gaussianBinomial_mul_qPochhammer]
    rcases le_or_gt k m with h | h
    · refine prod_congr rfl fun i hi ↦ ?_
      rw [← Nat.cast_sub (by have := mem_range.1 hi; omega), zpow_natCast, Units.val_pow_eq_pow_val]
    · -- Both products contain the factor `1 - t^0` with `i = m`.
      rw [prod_eq_zero (mem_range.2 h) (by simp), prod_eq_zero (mem_range.2 h) (by simp)]
  · rw [signedGaussianBinomial_neg_succ, mul_assoc, gaussianBinomial_mul_qPochhammer,
      prod_one_sub_zpow_neg, ← prod_range_reflect]
    congr 1
    refine prod_congr rfl fun i hi ↦ ?_
    have := mem_range.1 hi
    congr 2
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
theorem signedGaussianBinomial_one_left (n : ℤ) (k : ℕ) :
    signedGaussianBinomial (1 : Rˣ) n k = (Ring.choose n k : ℤ) := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m : ℕ, n = m ∨ n = -((m : ℤ) + 1) := by
    rcases n with m | m
    · exact ⟨m, .inl rfl⟩
    · exact ⟨m, .inr (Int.negSucc_eq m)⟩
  · simp [Ring.choose_natCast]
  · have he : (m : ℤ) + 1 + k - 1 = (m + k : ℕ) := by
      push_cast
      ring
    rw [signedGaussianBinomial_neg_succ, Ring.choose_neg, he, Ring.choose_natCast]
    simp [Int.negOnePow_def, Units.smul_def]

/-- `[-1 1]_t = -t⁻¹`: at a negative upper index the coefficient need not vanish. -/
theorem signedGaussianBinomial_neg_one_one (t : Rˣ) :
    signedGaussianBinomial t (-1) 1 = -((t⁻¹ : Rˣ) : R) := by
  have h := signedGaussianBinomial_neg_succ t 0 1
  simpa using h

end TauCeti
