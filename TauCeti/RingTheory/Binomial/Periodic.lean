/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.Binomial
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Nat.Choose.Digits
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
* `TauCeti.Ring.dvd_choose_iff`: Lucas' theorem for the divisibility of `binom(r, s)` by `p`, for an
  integer `r`.
* `TauCeti.Ring.exists_forall_add_mul_lt_of_not_dvd_choose`: there is a bounded function of the
  integer `r` which decreases if `(p - 1) * s` is added to `r`, for `0 < s < p ^ n` such that `p`
  does not divide `binom(r, s)`.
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

/-- **Lucas' theorem for divisibility and an integer upper argument, one digit at a time.** A prime
`p` divides `binom(r, s)` if and only if the last base-`p` digit of the integer `r` is less than
that of `s`, or `p` divides the binomial coefficient of `⌊r / p⌋` and `⌊s / p⌋`. -/
theorem dvd_choose_iff {p : ℕ} [hp : Fact p.Prime] {r : ℤ} {s : ℕ} :
    (p : ℤ) ∣ _root_.Ring.choose r s ↔
      r % p < (s % p : ℕ) ∨ (p : ℤ) ∣ _root_.Ring.choose (r / p) (s / p) := by
  have hp₀ : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  -- Replace `r` by its residue `m` modulo a large power of `p`.
  have hs : s < p ^ (s + 1) := s.lt_succ_self.trans (Nat.lt_pow_self hp.out.one_lt)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg r (b := (p : ℤ) ^ (s + 1))
    (by positivity))
  have h₁ : r ≡ m [ZMOD (p : ℤ) ^ (s + 1)] := by simp [← hm, Int.ModEq]
  have h₂ : r / p ≡ (m / p : ℕ) [ZMOD (p : ℤ) ^ s] := by
    obtain ⟨c, hc⟩ := h₁.symm.dvd
    obtain rfl : r = m + p * (p ^ s * c) := by linear_combination hc
    rw [Int.add_mul_ediv_left _ _ hp₀.ne', Int.natCast_div]
    simp [Int.ModEq]
  have h₃ : r % p = (m % p : ℕ) := by
    exact_mod_cast h₁.of_dvd (dvd_pow_self _ s.succ_ne_zero)
  have h₄ : s / p < p ^ s := (Nat.div_le_self _ _).trans_lt (Nat.lt_pow_self hp.out.one_lt)
  rw [(choose_modEq_of_modEq hs h₁).dvd_iff, (choose_modEq_of_modEq h₄ h₂).dvd_iff,
    _root_.Ring.choose_natCast, _root_.Ring.choose_natCast, h₃]
  norm_cast
  conv_lhs => rw [← Nat.mod_add_div m p, ← Nat.mod_add_div s p]
  exact Nat.dvd_choose_add_mul_iff (Nat.mod_lt _ hp.out.pos) (Nat.mod_lt _ hp.out.pos)

/-- For a prime `p` there is a bounded function `f` on the integers with
`f (r + (p - 1) * s) < f r` for all `r` and all `0 < s < p ^ n` for which `p` does not divide
`binom(r, s)`. So a walk on the integers with such steps is finite. The function constructed in the
proof reverses the order of the `n` lowest base-`p` digits. -/
theorem exists_forall_add_mul_lt_of_not_dvd_choose (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    ∃ f : ℤ → ℕ, (∀ r, f r < p ^ n) ∧ ∀ (r : ℤ) (s : ℕ), s < p ^ n → s ≠ 0 →
      ¬ (p : ℤ) ∣ _root_.Ring.choose r s → f (r + (p - 1) * s) < f r := by
  have hp₀ : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  induction n with
  | zero => exact ⟨0, by simp, fun r s hs hs₀ ↦ by simp at hs; contradiction⟩
  | succ n ih =>
    obtain ⟨f, hf, hf'⟩ := ih
    refine ⟨fun r ↦ (r % p).toNat * p ^ n + f (r / p), fun r ↦ ?_, fun r s hs hs₀ h ↦ ?_⟩
    · have h₀ := Int.emod_lt_of_pos r hp₀
      rw [pow_succ']
      have h₁ : (r % p).toNat + 1 ≤ p := by lia
      calc _ < (r % p).toNat * p ^ n + p ^ n := Nat.add_lt_add_left (hf _) _
        _ = ((r % p).toNat + 1) * p ^ n := by ring
        _ ≤ _ := by gcongr
    rw [dvd_choose_iff, not_or, not_lt] at h
    have hr := Int.emod_add_mul_ediv r p
    have hs' : (s : ℤ) = (s % p : ℕ) + p * (s / p : ℕ) := by
      exact_mod_cast (Nat.mod_add_div s p).symm
    have hr' := Int.emod_lt_of_pos r hp₀
    have h₁ : r + (p - 1) * s =
        r % p - (s % p : ℕ) + p * (r / p + (s % p : ℕ) + (p - 1) * (s / p : ℕ)) := by
      linear_combination -hr + (p - 1) * hs'
    have h₂ : (r + (p - 1) * s) % p = r % p - (s % p : ℕ) := by
      rw [h₁, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by lia) (by lia)]
    have h₃ : (r + (p - 1) * s) / p = r / p + (s % p : ℕ) + (p - 1) * (s / p : ℕ) := by
      rw [h₁, Int.add_mul_ediv_left _ _ hp₀.ne', Int.ediv_eq_zero_of_lt (by lia) (by lia), zero_add]
    simp only [h₂, h₃]
    obtain h₀ | h₀ := (s % p).eq_zero_or_pos
    · simp only [h₀, Nat.cast_zero, sub_zero, add_zero]
      refine Nat.add_lt_add_left (hf' _ _ (Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])) ?_ h.2) _
      intro h₄
      exact hs₀ (by simpa [h₀, h₄] using (Nat.mod_add_div s p).symm)
    · have h₄ : (r % p - (s % p : ℕ)).toNat + 1 ≤ (r % p).toNat := by lia
      calc _ < (r % p - (s % p : ℕ)).toNat * p ^ n + p ^ n := by gcongr; exact hf _
        _ = ((r % p - (s % p : ℕ)).toNat + 1) * p ^ n := by ring
        _ ≤ (r % p).toNat * p ^ n := by gcongr
        _ ≤ _ := Nat.le_add_right _ _

end TauCeti.Ring
