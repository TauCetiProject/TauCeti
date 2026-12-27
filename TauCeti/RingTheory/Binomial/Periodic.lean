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
import TauCeti.Data.Nat.Choose.Lucas
import TauCeti.RingTheory.Binomial

/-!
# Periodicity of binomial coefficients modulo a prime

For a prime `p` and `k < p ^ n`, the function `x ↦ binom(x, k)` on the integers is periodic modulo
`p` with period `p ^ n`. This follows from the Chu–Vandermonde identity, since `p` divides
`binom(p ^ n, j)` for `0 < j < p ^ n`.

Periodicity extends Lucas' theorem from natural numbers to integers: the binomial coefficient
`binom(x, p ^ n)` of an integer `x` is congruent modulo `p` to `⌊x / p ^ n⌋`.

## Main results

* `TauCeti.Ring.choose_modEq_of_modEq`: for `k < p ^ n`, the residue of `binom(x, k)` modulo `p`
  depends only on the integer `x` modulo `p ^ n`.
* `TauCeti.Ring.choose_pow_mul_sub_one_modEq`, `TauCeti.Ring.odd_choose_two_pow_mul_sub_one`:
  `binom(p ^ n * m - 1, k) ≡ (-1) ^ k` modulo `p` for `k < p ^ n` and every integer `m`, and so it
  is odd for `p = 2`.
* `TauCeti.Ring.bitReverse_add_lt_of_odd_choose`: if `binom(r, s)` is odd for some `0 < s < 2 ^ n`,
  then adding `s` to the integer `r` lowers the reversal of the `n` lowest binary digits.
* `TauCeti.Ring.intCast_choose_pow_of_modEq`: `binom(x, p ^ k) ≡ ⌊n / p ^ k⌋` modulo `p` for an
  integer `x` and a natural number `n` with `x ≡ n` modulo `p ^ (k + 1)`.
* `TauCeti.Ring.intCast_choose_pow`: `binom(x, p ^ n) ≡ ⌊x / p ^ n⌋` modulo `p` for every integer
  `x`.
* `TauCeti.Ring.intCast_choose_pow_mul_sub_one`: `binom(p ^ n * c - 1, p ^ n) ≡ c - 1` modulo `p`
  for every integer `c`.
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

/-- **Lucas' theorem for an integer.** If `x ≡ n` modulo `p ^ (k + 1)` for a natural number `n`,
then the binomial coefficient `binom(x, p ^ k)` of the possibly negative integer `x` is congruent to
`⌊n / p ^ k⌋` modulo `p`. -/
theorem intCast_choose_pow_of_modEq {p : ℕ} [Fact p.Prime] {x : ℤ} {n k : ℕ}
    (h : x ≡ n [ZMOD (p : ℤ) ^ (k + 1)]) :
    ((_root_.Ring.choose x (p ^ k) : ℤ) : ZMod p) = ((n / p ^ k : ℕ) : ZMod p) := by
  -- By periodicity `x` may be replaced by `n`, for which this is Lucas' theorem.
  rw [(ZMod.intCast_eq_intCast_iff _ _ _).2 (choose_modEq_of_modEq
    (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt k.lt_succ_self) h),
    _root_.Ring.choose_natCast, Int.cast_natCast, ZMod.natCast_eq_natCast_iff]
  simpa using Choose.choose_pow_mul_modEq_choose_div_nat n k 1

/-- **Lucas' theorem for an integer, in floor-division form.** The binomial coefficient
`binom(x, p ^ n)` of an arbitrary integer `x` is congruent modulo `p` to `⌊x / p ^ n⌋`, whose
residue is the digit of `x` in position `n`. -/
theorem intCast_choose_pow {p : ℕ} [Fact p.Prime] (x : ℤ) (n : ℕ) :
    ((_root_.Ring.choose x (p ^ n) : ℤ) : ZMod p) = ((x / (p : ℤ) ^ n : ℤ) : ZMod p) := by
  have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hr₀ : 0 ≤ x % (p : ℤ) ^ (n + 1) := Int.emod_nonneg _ (pow_pos hp _).ne'
  have hr : x ≡ (x % (p : ℤ) ^ (n + 1)).toNat [ZMOD (p : ℤ) ^ (n + 1)] := by
    rw [Int.toNat_of_nonneg hr₀]
    exact (Int.mod_modEq _ _).symm
  -- With `x = r + p ^ (n + 1) q`, the quotient `⌊x / p ^ n⌋` is `⌊r / p ^ n⌋ + p q`.
  rw [intCast_choose_pow_of_modEq hr, ← Int.cast_natCast, Int.natCast_div,
    Nat.cast_pow, Int.toNat_of_nonneg hr₀]
  conv_rhs => rw [← Int.emod_add_mul_ediv x ((p : ℤ) ^ (n + 1)), pow_succ, mul_assoc,
    Int.add_mul_ediv_left _ _ (pow_pos hp n).ne']
  simp [pow_succ]

/-- For every integer `c`, the number `p ^ n * c - 1` has digit `c - 1` modulo `p` in position `n`,
so that `binom(p ^ n * c - 1, p ^ n)` is congruent to `c - 1` modulo `p`. -/
theorem intCast_choose_pow_mul_sub_one {p : ℕ} [Fact p.Prime] (n : ℕ) (c : ℤ) :
    ((_root_.Ring.choose ((p : ℤ) ^ n * c - 1) (p ^ n) : ℤ) : ZMod p) = c - 1 := by
  have hpow : (0 : ℤ) < (p : ℤ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
  -- `⌊(p ^ n * c - 1) / p ^ n⌋ = c - 1`.
  rw [intCast_choose_pow, show (p : ℤ) ^ n * c - 1 = (p ^ n - 1) + p ^ n * (c - 1)
    by ring, Int.add_mul_ediv_left _ _ hpow.ne', Int.ediv_eq_zero_of_lt (by lia) (by lia)]
  push_cast
  ring

end TauCeti.Ring
