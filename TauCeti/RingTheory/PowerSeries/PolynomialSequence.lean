/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.RingTheory.PowerSeries.LinearRecurrence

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
* `TauCeti.sum_coeff_one_sub_X_pow_mul_eq_fwdDiff_iter` and
  `TauCeti.sum_coeff_one_sub_X_pow_mul_eq_fwdDiff_iter_int`: for functions on `ℕ` and on `ℤ`, the
  left side of the linear recurrence with the coefficients of `(1 - X) ^ N` is the `N`-th forward
  difference.
* `PowerSeries.exists_one_sub_X_pow_mul_mk_eq_iff`: the numerator is a polynomial of degree at most
  `d` if and only if `Δ^(d + 1) f = 0`.
* `PowerSeries.natDegree_le_iff_of_one_sub_X_pow_mul_mk_eq`: a numerator that is a polynomial has
  degree at most `d` if and only if `Δ^(d + 1) f = 0`.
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

/-- The power series of the polynomial `(1 - X) ^ N` is `(1 - X) ^ N`. -/
theorem _root_.Polynomial.coe_one_sub_X_pow (N : ℕ) :
    (((1 - Polynomial.X : R[X]) ^ N : R[X]) : R⟦X⟧) = (1 - X) ^ N := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_pow, map_sub]
  simp

/-- The left side of the recurrence with the coefficients of `(1 - X) ^ N`, for a sequence `f` on
`ℕ`, is the forward difference of order `N` of `f`. -/
theorem _root_.TauCeti.sum_coeff_one_sub_X_pow_mul_eq_fwdDiff_iter (f : ℕ → R) (N n : ℕ) :
    ∑ i ∈ range (N + 1), ((1 - Polynomial.X : R[X]) ^ N).coeff i * f (n + N - i) =
      Δ_[1]^[N] f n := by
  rw [← coeff_add_coe_mul_mk (by compute_degree), Polynomial.coe_one_sub_X_pow,
    coeff_add_one_sub_X_pow_mul_mk]

/-- The left side of the recurrence with the coefficients of `(1 - X) ^ N`, for a function `f` on
`ℤ`, is the forward difference of order `N` of `f`. -/
theorem _root_.TauCeti.sum_coeff_one_sub_X_pow_mul_eq_fwdDiff_iter_int (f : ℤ → R) (N : ℕ)
    (n : ℤ) : ∑ i ∈ range (N + 1), ((1 - Polynomial.X : R[X]) ^ N).coeff i * f (n + N - i) =
      Δ_[1]^[N] f n := by
  have h := TauCeti.fwdDiff_iter_comp_addMonoidHom (Nat.castAddMonoidHom ℤ) (fun m ↦ f (m + n))
    1 N 0
  simp only [Nat.coe_castAddMonoidHom, Nat.cast_one, fwdDiff_iter_comp_add, Nat.cast_zero,
    zero_add] at h
  rw [← h, ← TauCeti.sum_coeff_one_sub_X_pow_mul_eq_fwdDiff_iter]
  refine sum_congr rfl fun i hi ↦ ?_
  congr 2
  grind

/-- If `(1 - X) ^ (d + 1) * ∑ f(n) Xⁿ` is a polynomial `P`, then `P` has degree at most `d` if and
only if the forward difference of order `d + 1` of `f` vanishes. -/
theorem natDegree_le_iff_of_one_sub_X_pow_mul_mk_eq {f : ℕ → R} {d : ℕ} {P : R[X]}
    (h : (1 - X : R⟦X⟧) ^ (d + 1) * mk f = P) :
    P.natDegree ≤ d ↔ ∀ n, Δ_[1]^[d + 1] f n = 0 := by
  have hP : P.natDegree ≤ d ↔ P.degree < (d + 1 : ℕ) := by
    simp_rw [natDegree_le_iff_coeff_eq_zero, Polynomial.degree_lt_iff_coeff_zero, Nat.succ_le_iff]
  rw [← Polynomial.coe_one_sub_X_pow] at h
  rw [hP, degree_lt_iff_of_coe_mul_mk_eq (by compute_degree) h]
  simp_rw [TauCeti.sum_coeff_one_sub_X_pow_mul_eq_fwdDiff_iter]

/-- `(1 - X) ^ (d + 1) * ∑ f(n) Xⁿ` is a polynomial of degree at most `d` if and only if the forward
difference of order `d + 1` of `f` vanishes. -/
theorem exists_one_sub_X_pow_mul_mk_eq_iff (f : ℕ → R) (d : ℕ) :
    (∃ P : R[X], P.natDegree ≤ d ∧ (1 - X : R⟦X⟧) ^ (d + 1) * mk f = P) ↔
      ∀ n, Δ_[1]^[d + 1] f n = 0 := by
  refine ⟨fun ⟨P, hP, h⟩ ↦ (natDegree_le_iff_of_one_sub_X_pow_mul_mk_eq h).1 hP, fun h ↦ ?_⟩
  obtain ⟨P, -, hP⟩ := (exists_coe_mul_mk_eq_iff
    (Q := (1 - Polynomial.X) ^ (d + 1)) (d := d + 1) (by compute_degree) f).2 fun n ↦ by
      rw [TauCeti.sum_coeff_one_sub_X_pow_mul_eq_fwdDiff_iter, h]
  rw [Polynomial.coe_one_sub_X_pow] at hP
  exact ⟨P, (natDegree_le_iff_of_one_sub_X_pow_mul_mk_eq hP).2 h, hP⟩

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
  have hP : P.natDegree ≤ d := (natDegree_le_iff_of_one_sub_X_pow_mul_mk_eq h).2 <|
    congrFun (fwdDiff_iter_eval_natCast_eq_zero_of_natDegree_lt (Nat.lt_succ_iff.2 hp))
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
