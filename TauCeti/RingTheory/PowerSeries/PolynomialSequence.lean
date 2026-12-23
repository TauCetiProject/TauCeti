/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.Algebra.Group.ForwardDiff

/-!
# Generating functions of polynomial sequences

A sequence `f : ℕ → R` is given by a polynomial of degree at most `d` if and only if
`(1 - X) ^ (d + 1) * ∑ f(n) Xⁿ` is a polynomial of degree at most `d`, and if and only if its
forward difference of order `d + 1` vanishes. The last two conditions are equivalent over every
ring, because the coefficient of `X ^ (n + N)` in `(1 - X) ^ N * ∑ f(n) Xⁿ` is
`Δ^N f(n)`. The equivalence with the first needs division by `d!`, for the Newton series
`f(n) = ∑_{j ≤ d} (n choose j) Δ^j f(0)`; it is proved over rings where `d!` is a unit.

The numerator `P = (1 - X) ^ (d + 1) * ∑ p(n) Xⁿ` of a polynomial `p` of degree at most `d` has
`P(1) = d! * [X ^ d] p`, over every ring. If the additive group of `R` is torsion-free,
`p` has degree exactly `d` if and only if `P(1) ≠ 0`.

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

section Ring

variable {R : Type*} [Ring R]

/-- The coefficient of `X ^ (n + N)` in `(1 - X) ^ N * ∑ f(n) Xⁿ` is the `N`-th forward difference
of `f` at `n`. -/
theorem coeff_add_one_sub_X_pow_mul_mk (f : ℕ → R) (N n : ℕ) :
    coeff (n + N) ((1 - X : R⟦X⟧) ^ N * mk f) = Δ_[1]^[N] f n := by
  induction N generalizing n with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', mul_assoc, sub_mul]
    simp only [one_mul, map_sub, ← add_assoc, coeff_succ_X_mul, ih]
    simp [add_right_comm n N 1, ih, Function.iterate_succ_apply', fwdDiff]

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
  have hinv : invUnitsSub (1 : Rˣ) * (1 - X) = 1 := by simpa using invUnitsSub_mul_sub (1 : Rˣ)
  have hdiv : (1 - X : R⟦X⟧) ^ d * mk f = invUnitsSub 1 * (P : R⟦X⟧) := by
    rw [← h, pow_succ', ← mul_assoc, ← mul_assoc, hinv, one_mul]
  rw [← coeff_add_one_sub_X_pow_mul_mk, zero_add, hdiv, coeff_mul, ← Nat.sum_antidiagonal_swap,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, eval_eq_sum_range' (Nat.lt_succ_iff.2 hP)]
  simp

/-- **The numerator at `1`**: if `p` is a polynomial of degree at most `d` and
`(1 - X) ^ (d + 1) * ∑ p(n) Xⁿ = P`, then `P(1)` is `d!` times the coefficient of `X ^ d` in `p`. -/
theorem eval_one_eq_factorial_mul_coeff {p P : R[X]} {d : ℕ} (hp : p.natDegree ≤ d)
    (h : (1 - X : R⟦X⟧) ^ (d + 1) * mk (fun n ↦ p.eval (n : R)) = P) :
    P.eval 1 = d.factorial * p.coeff d := by
  have hP : P.natDegree ≤ d := by
    obtain ⟨Q, hQ, hQP⟩ := (exists_one_sub_X_pow_mul_mk_eq_iff (fun n ↦ p.eval (n : R)) d).2 <|
      congrFun (fwdDiff_iter_eval_natCast_eq_zero_of_natDegree_lt (Nat.lt_succ_iff.2 hp))
    rwa [← Polynomial.coe_injective R (hQP.symm.trans h)]
  rw [eval_one_eq_fwdDiff_iter hP h, fwdDiff_iter_eval_natCast_of_natDegree_le hp]

/-- If `(1 - X) ^ (d + 1) * ∑ p(n) Xⁿ = P` for a polynomial `p` of degree `d`, then
`P(1) = d! * p.leadingCoeff`. -/
theorem eval_one_eq_factorial_mul_leadingCoeff (p P : R[X])
    (h : (1 - X : R⟦X⟧) ^ (p.natDegree + 1) * mk (fun n ↦ p.eval (n : R)) = P) :
    P.eval 1 = p.natDegree.factorial * p.leadingCoeff :=
  eval_one_eq_factorial_mul_coeff le_rfl h

/-- **Exact degree**. Over a ring without additive torsion, a polynomial `p` for which
`(1 - X) ^ (d + 1) * ∑ p(n) Xⁿ` is a polynomial `P` has degree `d` if and only if `P(1) ≠ 0`. -/
theorem degree_eq_iff_eval_one_ne_zero [HasUniqueDiv R] {p P : R[X]} {d : ℕ}
    (h : (1 - X : R⟦X⟧) ^ (d + 1) * mk (fun n ↦ p.eval (n : R)) = P) :
    p.degree = d ↔ P.eval 1 ≠ 0 := by
  have factorial_mul_eq_zero (n : ℕ) (a : R) : (n.factorial : R) * a = 0 ↔ a = 0 := by
    rw [← nsmul_eq_mul, nsmul_eq_zero_iff_right n.factorial_ne_zero]
  have hp : p.natDegree ≤ d := by
    -- The difference of order `natDegree p > d` is the constant `(natDegree p)! * leadingCoeff p`,
    -- and it vanishes far out, as the difference of order `d + 1` consists of coefficients of `P`.
    by_contra! hlt
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hlt)
    have hz (n : ℕ) (hn : P.natDegree ≤ n) :
        Δ_[1]^[d + 1] (fun n : ℕ ↦ p.eval (n : R)) n = 0 := by
      rw [← coeff_add_one_sub_X_pow_mul_mk, h, Polynomial.coeff_coe,
        coeff_eq_zero_of_natDegree_lt (by omega)]
    have h0 : (p.natDegree.factorial : R) * p.leadingCoeff = 0 := by
      rw [leadingCoeff, ← fwdDiff_iter_eval_natCast_of_natDegree_le le_rfl P.natDegree, hk,
        Function.iterate_add_apply, fwdDiff_iter_eq_sum_shift]
      exact sum_eq_zero fun j _ ↦ by rw [hz _ (Nat.le_add_right _ _), smul_zero]
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp at hlt
    exact hp0 (leadingCoeff_eq_zero.mp ((factorial_mul_eq_zero _ _).mp h0))
  rw [eval_one_eq_factorial_mul_coeff hp h, Ne, factorial_mul_eq_zero]
  exact ⟨coeff_ne_zero_of_eq_degree,
    fun hc ↦ degree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_degree_le.1 hp) hc⟩

/-- **Polynomial sequences**: when `d!` is a unit in the ring `R`, the
following are equivalent: `f` is given by a polynomial of degree at most `d`; the product
`(1 - X) ^ (d + 1) * ∑ f(n) Xⁿ` is a polynomial of degree at most `d`; the forward difference of
order `d + 1` of `f` vanishes. -/
theorem exists_eq_eval_iff_of_isUnit_factorial (f : ℕ → R) (d : ℕ)
    (hd : IsUnit (d.factorial : R)) :
    ((∃ p : R[X], p.natDegree ≤ d ∧ ∀ n : ℕ, f n = p.eval (n : R)) ↔
      ∃ P : R[X], P.natDegree ≤ d ∧ (1 - X : R⟦X⟧) ^ (d + 1) * mk f = P) ∧
    ((∃ p : R[X], p.natDegree ≤ d ∧ ∀ n : ℕ, f n = p.eval (n : R)) ↔
      ∀ n, Δ_[1]^[d + 1] f n = 0) := by
  rw [exists_one_sub_X_pow_mul_mk_eq_iff, and_self]
  refine ⟨?_, fun h ↦ exists_eq_eval_natCast_of_fwdDiff_iter_eq_zero hd (funext h)⟩
  rintro ⟨p, hp, hf⟩ n
  rw [funext hf, fwdDiff_iter_eval_natCast_eq_zero_of_natDegree_lt (Nat.lt_succ_iff.2 hp),
    Pi.zero_apply]

/-- **Polynomial sequences**: over a `ℚ`-algebra, for a sequence `f` and `d : ℕ` the
following are equivalent: `f` is given by a polynomial of degree at most `d`; the product
`(1 - X) ^ (d + 1) * ∑ f(n) Xⁿ` is a polynomial of degree at most `d`; the forward difference of
order `d + 1` of `f` vanishes. -/
theorem exists_eq_eval_iff [Algebra ℚ R] (f : ℕ → R) (d : ℕ) :
    ((∃ p : R[X], p.natDegree ≤ d ∧ ∀ n : ℕ, f n = p.eval (n : R)) ↔
      ∃ P : R[X], P.natDegree ≤ d ∧ (1 - X : R⟦X⟧) ^ (d + 1) * mk f = P) ∧
    ((∃ p : R[X], p.natDegree ≤ d ∧ ∀ n : ℕ, f n = p.eval (n : R)) ↔
      ∀ n, Δ_[1]^[d + 1] f n = 0) :=
  exists_eq_eval_iff_of_isUnit_factorial f d (IsUnit.natCast_factorial_of_algebra ℚ d)

end Ring

end PowerSeries
