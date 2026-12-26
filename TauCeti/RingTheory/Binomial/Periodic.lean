/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.Binomial
public import TauCeti.Data.Nat.Bit.Reverse
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.ZMod.Basic
import TauCeti.RingTheory.Binomial

/-!
# Periodicity of binomial coefficients modulo a prime

For a prime `p` and `k < p ^ n`, the function `x ↦ binom(x, k)` on the integers is periodic modulo
`p` with period `p ^ n`. This follows from the Chu–Vandermonde identity, since `p` divides
`binom(p ^ n, j)` for `0 < j < p ^ n`.

## Main results

* `TauCeti.Ring.choose_modEq_of_modEq`: for `k < p ^ n`, the residue of `binom(x, k)` modulo `p`
  depends only on the integer `x` modulo `p ^ n`.
* `TauCeti.Ring.choose_pow_mul_sub_one_modEq`, `TauCeti.Ring.odd_choose_two_pow_mul_sub_one`:
  `binom(p ^ n * m - 1, k) ≡ (-1) ^ k` modulo `p` for `k < p ^ n` and every integer `m`, and so it
  is odd for `p = 2`.
* `TauCeti.Ring.bitReverse_add_lt_of_odd_choose`: if `binom(r, s)` is odd for some `0 < s < 2 ^ n`,
  then adding `s` to the integer `r` lowers the reversal of the `n` lowest binary digits.
-/

public section

namespace TauCeti.Ring

/-- **Periodicity of binomial coefficients modulo a prime.** For `k < p ^ n`, the binomial
coefficient `binom(x, k)` modulo `p` depends only on the integer `x` modulo `p ^ n`. -/
theorem choose_modEq_of_modEq {p : ℕ} [hp : Fact p.Prime] {n k : ℕ} (hk : k < p ^ n)
    {x y : ℤ} (h : x ≡ y [ZMOD (p : ℤ) ^ n]) :
    _root_.Ring.choose x k ≡ _root_.Ring.choose y k [ZMOD p] := by
  have key : Function.Periodic (fun r : ℤ ↦ ((_root_.Ring.choose r k : ℤ) : ZMod p)) (p ^ n) := by
    intro r
    -- In the Chu–Vandermonde sum all terms but one are divisible by `p`.
    rw [ZMod.intCast_eq_intCast_iff, ← Nat.cast_pow, _root_.Ring.add_choose_eq _ (.all _ _),
      ← Finset.sum_erase_add _ _ (a := (k, 0)) (by simp), _root_.Ring.choose_zero_right, mul_one]
    refine Int.add_modEq_right_iff.2 (Finset.dvd_sum fun ij hij ↦ ?_)
    simp only [Finset.mem_erase, Finset.mem_antidiagonal, ne_eq, Prod.ext_iff] at hij
    rw [_root_.Ring.choose_natCast]
    exact (Int.natCast_dvd_natCast.2 (hp.out.dvd_choose_pow (by lia) (by lia))).mul_left _
  obtain ⟨m, hm⟩ := h.dvd
  obtain rfl : y = x + m * p ^ n := by lia
  exact (ZMod.intCast_eq_intCast_iff _ _ _).1 (key.int_mul m x).symm

/-- For `k < p ^ n` and every integer `m`, the binomial coefficient `binom(p ^ n * m - 1, k)` is
congruent to `binom(-1, k) = (-1) ^ k` modulo `p`. -/
theorem choose_pow_mul_sub_one_modEq {p : ℕ} [Fact p.Prime] {n k : ℕ}
    (hk : k < p ^ n) (m : ℤ) : _root_.Ring.choose ((p : ℤ) ^ n * m - 1) k ≡ (-1) ^ k [ZMOD p] := by
  simpa using choose_modEq_of_modEq hk (Int.modEq_iff_dvd.2 ⟨-m, by ring⟩ :
    (p : ℤ) ^ n * m - 1 ≡ -1 [ZMOD (p : ℤ) ^ n])

/-- For `k < 2 ^ n`, the binomial coefficient `binom(2 ^ n * m - 1, k)` is odd for every integer
`m`. -/
theorem odd_choose_two_pow_mul_sub_one {n k : ℕ} (hk : k < 2 ^ n) (m : ℤ) :
    Odd (_root_.Ring.choose (2 ^ n * m - 1) k) := by
  have h : _root_.Ring.choose (2 ^ n * m - 1) k ≡ (-1) ^ k [ZMOD 2] := by
    exact_mod_cast choose_pow_mul_sub_one_modEq (p := 2) hk m
  rw [Int.odd_iff, h.eq, ← Int.odd_iff]
  exact Odd.pow (by decide)

/-- If `binom(r, s)` is odd for an integer `r` and some `0 < s < 2 ^ n`, then adding `s` to `r`
lowers the reversal of the residue modulo `2 ^ n`, regarded as a number with `n` binary digits. -/
theorem bitReverse_add_lt_of_odd_choose {n s : ℕ} {r : ℤ} (hs : s < 2 ^ n) (hs₀ : s ≠ 0)
    (h : Odd (_root_.Ring.choose r s)) :
    Nat.bitReverse n ((r + s) % 2 ^ n).toNat < Nat.bitReverse n (r % 2 ^ n).toNat := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg r (b := 2 ^ n) (by positivity))
  have h₁ : Odd (m.choose s) := by
    have h₂ : _root_.Ring.choose r s ≡ _root_.Ring.choose (m : ℤ) s [ZMOD 2] := by
      exact_mod_cast choose_modEq_of_modEq (p := 2) hs (by simp [← hm, Int.ModEq])
    rwa [Int.odd_iff, h₂.eq, ← Int.odd_iff, _root_.Ring.choose_natCast, Int.odd_natCast] at h
  have h₃ : (r + s) % 2 ^ n = ((m + s) % 2 ^ n : ℕ) := by
    push_cast
    rw [← hm, Int.emod_add_emod]
  simp only [h₃, hm, Int.toNat_natCast, Nat.bitReverse_mod]
  exact Nat.bitReverse_add_lt_of_odd_choose hs hs₀ h₁

end TauCeti.Ring
