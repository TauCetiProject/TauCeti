/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Data.Nat.Factorial.Field

/-!
# Generating functions of polynomial sequences

A sequence `f : ℕ → R` is given by a polynomial of degree at most `d` if and only if
`(1 - X) ^ (d + 1) * ∑ f(n) Xⁿ` is a polynomial of degree at most `d`, and if and only if its
forward difference of order `d + 1` vanishes. The last two conditions are equivalent over every
commutative ring, because the coefficient of `X ^ (n + N)` in `(1 - X) ^ N * ∑ f(n) Xⁿ` is
`Δ^N f(n)`. The equivalence with the first needs division by `d!`, for the Newton series
`f(n) = ∑_{j ≤ d} (n choose j) Δ^j f(0)`; it is proved over commutative `ℚ`-algebras.

The numerator `P = (1 - X) ^ (d + 1) * ∑ p(n) Xⁿ` of a polynomial `p` of degree at most `d` has
`P(1) = d! * [X ^ d] p`, over every commutative ring. In characteristic zero, therefore, `p` has
degree exactly `d` if and only if `P(1) ≠ 0`.

## Main results

* `PowerSeries.coeff_add_one_sub_X_pow_mul_mk`: the coefficients of `(1 - X) ^ N * ∑ f(n) Xⁿ` from
  `X ^ N` on are the `N`-th forward differences of `f`.
* `PowerSeries.exists_one_sub_X_pow_mul_mk_eq_iff`: the numerator is a polynomial of degree at most
  `d` if and only if `Δ^(d + 1) f = 0`.
* `PowerSeries.exists_eq_eval_iff`: the three descriptions of polynomial sequences.
* `PowerSeries.eval_one_eq_factorial_mul_coeff` and
  `PowerSeries.eval_one_eq_factorial_mul_leadingCoeff`: the value of the numerator at `1`.
* `PowerSeries.degree_eq_iff_eval_one_ne_zero`: the degree is `d` if and only if `P(1) ≠ 0`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Corollary 4.3.1 and the remark
  after it, p. 472.
* B. Braams, `lean-COMB`, file `COMB/GeneratingFunctions/Rational.lean`,
  <https://github.com/bjbraams/lean-COMB>.
-/

public section

open Finset fwdDiff Polynomial

namespace PowerSeries

section CommRing

variable {R : Type*} [CommRing R]

/-- The coefficient of `X ^ (n + N)` in `(1 - X) ^ N * ∑ f(n) Xⁿ` is the `N`-th forward difference
of `f` at `n`. -/
theorem coeff_add_one_sub_X_pow_mul_mk (f : ℕ → R) (N n : ℕ) :
    coeff (n + N) ((1 - X : R⟦X⟧) ^ N * mk f) = Δ_[1]^[N] f n := by
  induction N generalizing n with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', mul_assoc, sub_mul, one_mul, map_sub, ← add_assoc, coeff_succ_X_mul, ih,
      add_right_comm, ih, Function.iterate_succ_apply', fwdDiff]

/-- `(1 - X) ^ (d + 1) * ∑ f(n) Xⁿ` is a polynomial of degree at most `d` if and only if the forward
difference of order `d + 1` of `f` vanishes. -/
theorem exists_one_sub_X_pow_mul_mk_eq_iff (f : ℕ → R) (d : ℕ) :
    (∃ P : R[X], P.natDegree ≤ d ∧ (1 - X : R⟦X⟧) ^ (d + 1) * mk f = P) ↔
      ∀ n, Δ_[1]^[d + 1] f n = 0 := by
  simp_rw [← coeff_add_one_sub_X_pow_mul_mk]
  refine ⟨?_, fun h ↦ ⟨trunc (d + 1) ((1 - X : R⟦X⟧) ^ (d + 1) * mk f),
    Nat.lt_succ_iff.1 (natDegree_trunc_lt _ d), ?_⟩⟩
  · rintro ⟨P, hP, h⟩ n
    rw [h, Polynomial.coeff_coe, coeff_eq_zero_of_natDegree_lt (by omega)]
  · ext m
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hm
    · rfl
    · simpa [Nat.sub_add_cancel (not_lt.1 hm)] using h (m - (d + 1))

/-- If `(1 - X) ^ (d + 1) * ∑ f(n) Xⁿ` is a polynomial `P` of degree at most `d`, then `P(1)` is the
`d`-th forward difference of `f` at `0`. -/
theorem eval_one_eq_fwdDiff_iter {f : ℕ → R} {d : ℕ} {P : R[X]} (hP : P.natDegree ≤ d)
    (h : (1 - X : R⟦X⟧) ^ (d + 1) * mk f = P) : P.eval 1 = Δ_[1]^[d] f 0 := by
  -- `P(1)` is the sum of the coefficients of `P`, that is `[X ^ d] (P / (1 - X))`.
  have hdiv : (1 - X : R⟦X⟧) ^ d * mk f = (P : R⟦X⟧) * mk 1 := by
    rw [← h, pow_succ, mul_right_comm _ _ (mk f), mul_assoc _ _ (mk 1), mul_comm _ (mk 1),
      mk_one_mul_one_sub_eq_one, mul_one]
  rw [← coeff_add_one_sub_X_pow_mul_mk, zero_add, hdiv, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, eval_eq_sum_range' (Nat.lt_succ_iff.2 hP)]
  simp

/-- **The numerator at `1`**: if `p` is a polynomial of degree at most `d` and
`(1 - X) ^ (d + 1) * ∑ p(n) Xⁿ = P`, then `P(1)` is `d!` times the coefficient of `X ^ d` in `p`. -/
theorem eval_one_eq_factorial_mul_coeff {p P : R[X]} {d : ℕ} (hp : p.natDegree ≤ d)
    (h : (1 - X : R⟦X⟧) ^ (d + 1) * mk (fun n ↦ p.eval (n : R)) = P) :
    P.eval 1 = d.factorial * p.coeff d := by
  have hP : P.natDegree ≤ d := by
    obtain ⟨Q, hQ, hQP⟩ := (exists_one_sub_X_pow_mul_mk_eq_iff (fun n ↦ p.eval (n : R)) d).2
      fun n ↦ by
        rw [fwdDiff_iter_eval_natCast, fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_iff.2 hp),
          Pi.zero_apply]
    rwa [← Polynomial.coe_injective R (hQP.symm.trans h)]
  rw [eval_one_eq_fwdDiff_iter hP h, fwdDiff_iter_eval_natCast]
  obtain rfl | hlt := hp.eq_or_lt
  · simp [fwdDiff_iter_degree_eq_factorial, mul_comm]
  · simp [fwdDiff_iter_eq_zero_of_degree_lt hlt, coeff_eq_zero_of_natDegree_lt hlt]

/-- If `(1 - X) ^ (d + 1) * ∑ p(n) Xⁿ = P` for a polynomial `p` of degree `d`, then
`P(1) = d! * p.leadingCoeff`. -/
theorem eval_one_eq_factorial_mul_leadingCoeff (p P : R[X])
    (h : (1 - X : R⟦X⟧) ^ (p.natDegree + 1) * mk (fun n ↦ p.eval (n : R)) = P) :
    P.eval 1 = p.natDegree.factorial * p.leadingCoeff :=
  eval_one_eq_factorial_mul_coeff le_rfl h

/-- **Exact degree**: in characteristic zero, a polynomial `p` for which
`(1 - X) ^ (d + 1) * ∑ p(n) Xⁿ` is a polynomial `P` has degree `d` if and only if `P(1) ≠ 0`.
Its degree is at most `d` in every case. -/
theorem degree_eq_iff_eval_one_ne_zero [NoZeroDivisors R] [CharZero R] {p P : R[X]} {d : ℕ}
    (h : (1 - X : R⟦X⟧) ^ (d + 1) * mk (fun n ↦ p.eval (n : R)) = P) :
    p.degree = d ↔ P.eval 1 ≠ 0 := by
  have hp : p.natDegree ≤ d := by
    -- If `p` has degree `d + k + 1`, its numerator `(1 - X) ^ (k + 1) * P` vanishes at `1`.
    by_contra! hlt
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    have h0 := eval_one_eq_factorial_mul_leadingCoeff p ((1 - Polynomial.X) ^ (k + 1) * P) <| by
      rw [hk, Polynomial.coe_mul, ← h, ← mul_assoc, Polynomial.coe_pow, Polynomial.coe_sub,
        Polynomial.coe_one, Polynomial.coe_X, ← pow_add]
      congr 2
      omega
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp at hlt
    simp [Nat.factorial_ne_zero, hp0] at h0
  rw [eval_one_eq_factorial_mul_coeff hp h, mul_ne_zero_iff_left
    (Nat.cast_ne_zero.2 d.factorial_ne_zero)]
  exact ⟨coeff_ne_zero_of_eq_degree,
    fun hc ↦ degree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_degree_le.1 hp) hc⟩

end CommRing

/-- If the forward difference of order `d + 1` of `f` vanishes, then `f` is its Newton series, a
polynomial of degree at most `d`. -/
private theorem exists_eq_eval_of_fwdDiff_iter_eq_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    {f : ℕ → R} {d : ℕ} (h : Δ_[1]^[d + 1] f = 0) :
    ∃ p : R[X], p.natDegree ≤ d ∧ ∀ n : ℕ, f n = p.eval (n : R) := by
  refine ⟨∑ j ∈ range (d + 1), Polynomial.C (algebraMap ℚ R (1 / j.factorial) * Δ_[1]^[j] f 0) *
    descPochhammer R j, natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_, fun n ↦ ?_⟩
  · refine (natDegree_C_mul_le _ _).trans ?_
    rw [← descPochhammer_map (Int.castRingHom R)]
    exact natDegree_map_le.trans ((descPochhammer_natDegree ℤ j).trans_le
      (Nat.lt_succ_iff.1 (mem_range.1 hj)))
  · have hterm (j : ℕ) : (Polynomial.C (algebraMap ℚ R (1 / j.factorial) * Δ_[1]^[j] f 0) *
        descPochhammer R j).eval (n : R) = n.choose j • Δ_[1]^[j] f 0 := by
      rw [eval_C_mul, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, nsmul_eq_mul, Nat.cast_mul]
      linear_combination (n.choose j : R) * Δ_[1]^[j] f 0 *
        Nat.algebraMap_one_div_mul_natCast_factorial (K := ℚ) (A := R) j
    have hn := shift_eq_sum_fwdDiff_iter 1 f n 0
    rw [zero_add, smul_eq_mul, mul_one] at hn
    rw [eval_finsetSum, hn]
    refine sum_congr_of_eq_on_inter (fun j _ hj ↦ ?_) (fun j _ hj ↦ ?_) fun j _ _ ↦ (hterm j).symm
    · rw [TauCeti.fwdDiff_iter_eq_zero_of_le h (by simpa using hj), Pi.zero_apply, smul_zero]
    · rw [hterm, Nat.choose_eq_zero_of_lt (by simpa using hj), zero_smul]

/-- **Polynomial sequences**: over a commutative `ℚ`-algebra, for a sequence `f` and `d : ℕ` the
following are equivalent: `f` is given by a polynomial of degree at most `d`; the product
`(1 - X) ^ (d + 1) * ∑ f(n) Xⁿ` is a polynomial of degree at most `d`; the forward difference of
order `d + 1` of `f` vanishes. -/
theorem exists_eq_eval_iff {R : Type*} [CommRing R] [Algebra ℚ R] (f : ℕ → R) (d : ℕ) :
    ((∃ p : R[X], p.natDegree ≤ d ∧ ∀ n : ℕ, f n = p.eval (n : R)) ↔
      ∃ P : R[X], P.natDegree ≤ d ∧ (1 - X : R⟦X⟧) ^ (d + 1) * mk f = P) ∧
    ((∃ p : R[X], p.natDegree ≤ d ∧ ∀ n : ℕ, f n = p.eval (n : R)) ↔
      ∀ n, Δ_[1]^[d + 1] f n = 0) := by
  rw [exists_one_sub_X_pow_mul_mk_eq_iff, and_self]
  refine ⟨?_, fun h ↦ exists_eq_eval_of_fwdDiff_iter_eq_zero (funext h)⟩
  rintro ⟨p, hp, hf⟩ n
  rw [funext hf, fwdDiff_iter_eval_natCast,
    fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_iff.2 hp), Pi.zero_apply]

end PowerSeries
