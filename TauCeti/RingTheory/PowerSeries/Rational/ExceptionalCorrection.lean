/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.Algebra.Polynomial.FieldDivision

/-!
# The exceptional correction of a rational power series

Let `f` be a power series over a field with `f * Q = P` for polynomials `P` and `Q ≠ 0`. If
`deg P < deg Q`, the coefficients of `f` satisfy the linear recurrence read off from `Q` from the
start. In general, finitely many coefficients of `f` have to be changed first. This file shows that
there is exactly one such change: adding the polynomial `-(P / Q)`, the *exceptional correction*,
turns `f` into the fraction with numerator `P % Q` and denominator `Q`.
The correction depends on `f` alone, not on the choice of `P` and `Q`. Its support is the
*exceptional set* of `f`. It is nonempty if and only if `deg Q ≤ deg P`, and then its largest
element is `deg P - deg Q`. By `PowerSeries.isGreatest_sum_coeff_mul_ne_zero`, this is also the
largest index at which the recurrence read off from `Q` fails.

For example, `(1 + X²) / (1 - X - X²) = 1 + X + 3X² + 4X³ + 7X⁴ + ⋯` has exceptional correction `1`.
The corrected coefficients `2, 1, 3, 4, 7, …` are the Lucas numbers, and the recurrence
`f(n + 2) = f(n + 1) + f(n)` of the original coefficients fails at `n = 0` only.

## Main definitions

* `Polynomial.exceptionalCorrection`: the exceptional correction `-(P / Q)` of the fraction of `P`
  by `Q`.

## Main results

* `PowerSeries.exists_degree_lt_iff_eq_exceptionalCorrection`: for `f * Q = P` and a polynomial
  `f₁`, the series `f + f₁` is a fraction with denominator `Q` and a numerator of degree less than
  that of `Q` if and only if `f₁` is the exceptional correction.
* `PowerSeries.mk_sub_coeff_div_mul_coe`: if `(∑ f(n) Xⁿ) * Q = P`, then subtracting the
  coefficients of `P / Q` from `f` leaves the coefficients of the fraction of `P % Q` by `Q`.
  `PowerSeries.mk_sub_coeff_mul_coe` is the version over every ring, for subtracting the
  coefficients of any polynomial.
* `PowerSeries.mul_coe_eq_mod_iff`: for `f * Q = P` with `Q ≠ 0`, the sum of `f` and the exceptional
  correction is the only power series `g` with `g * Q = P % Q`.
  `PowerSeries.coeff_eq_coeff_iff_notMem_support_exceptionalCorrection`: the coefficients of `f` and
  `g` agree exactly outside the exceptional set.
* `PowerSeries.exceptionalCorrection_eq_of_mul_coe_eq`: the exceptional correction depends only on
  the power series.
* `Polynomial.support_exceptionalCorrection_nonempty_iff`,
  `Polynomial.isGreatest_support_exceptionalCorrection`: the exceptional set is nonempty if and only
  if `deg Q ≤ deg P`, and then its largest element is `deg P - deg Q`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Proposition 4.2.2, pp. 539–540 of
  the author's version.
* The definition and the statements are adapted from AxiomMath/EnumerativeCombinatorics (Colin
  Defant, Apache 2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: the definition
  `exceptionalCorrection` in `EnumerativeCombinatorics/Definitions.lean`, and
  `exists_degree_lt_mk_add_mul_iff_eq_exceptionalCorrection`, `support_exceptionalCorrection`,
  `exceptionalCorrection_support_nonempty_iff` and `max'_support_exceptionalCorrection` in
  `EnumerativeCombinatorics/RationalSeries/ExceptionalSet.lean`.
-/

public section

open scoped Polynomial

variable {K : Type*} [Field K]

namespace Polynomial

/-- The exceptional correction of the fraction of `P` by `Q`: minus the quotient of `P` by `Q` in
the division algorithm. For `Q ≠ 0` it is the only polynomial whose sum with the fraction is a
fraction with denominator `Q` and a numerator of degree less than that of `Q`. -/
noncomputable def exceptionalCorrection (P Q : K[X]) : K[X] :=
  -(P / Q)

theorem exceptionalCorrection_def (P Q : K[X]) : exceptionalCorrection P Q = -(P / Q) :=
  (rfl)

@[simp]
theorem coeff_exceptionalCorrection (P Q : K[X]) (n : ℕ) :
    (exceptionalCorrection P Q).coeff n = -(P / Q).coeff n := by
  rw [exceptionalCorrection_def, coeff_neg]

@[simp]
theorem exceptionalCorrection_zero_left (Q : K[X]) : exceptionalCorrection 0 Q = 0 := by
  rw [exceptionalCorrection_def, EuclideanDomain.zero_div, neg_zero]

@[simp]
theorem exceptionalCorrection_zero_right (P : K[X]) : exceptionalCorrection P 0 = 0 := by
  rw [exceptionalCorrection_def, EuclideanDomain.div_zero, neg_zero]

theorem exceptionalCorrection_add (P₁ P₂ Q : K[X]) :
    exceptionalCorrection (P₁ + P₂) Q =
      exceptionalCorrection P₁ Q + exceptionalCorrection P₂ Q := by
  simp only [exceptionalCorrection_def, Polynomial.add_div, neg_add]

/-- Adding the exceptional correction to the fraction of `P` by `Q` replaces the numerator `P` by
its remainder modulo `Q`. -/
theorem add_exceptionalCorrection_mul (P Q : K[X]) :
    P + exceptionalCorrection P Q * Q = P % Q := by
  rw [exceptionalCorrection_def, EuclideanDomain.mod_eq_sub_mul_div]
  ring

/-- For `Q ≠ 0`, the exceptional correction of the fraction of `P` by `Q` is the only polynomial `R`
for which `P + R * Q` has degree less than that of `Q`. -/
theorem eq_exceptionalCorrection_iff {P Q R : K[X]} (hQ : Q ≠ 0) :
    R = exceptionalCorrection P Q ↔ (P + R * Q).degree < Q.degree := by
  rw [exceptionalCorrection_def, eq_comm, neg_eq_iff_eq_neg, div_eq_iff_degree_sub_mul_lt hQ,
    neg_mul, sub_neg_eq_add]

/-- The exceptional correction vanishes exactly for the fractions whose numerator has degree less
than that of the denominator. -/
theorem exceptionalCorrection_eq_zero_iff {P Q : K[X]} (hQ : Q ≠ 0) :
    exceptionalCorrection P Q = 0 ↔ P.degree < Q.degree := by
  rw [exceptionalCorrection_def, neg_eq_zero, Polynomial.div_eq_zero_iff hQ]

/-- For `Q ≠ 0`, the exceptional correction has degree `deg P - deg Q`, with truncated
subtraction. -/
theorem natDegree_exceptionalCorrection (P : K[X]) {Q : K[X]} (hQ : Q ≠ 0) :
    (exceptionalCorrection P Q).natDegree = P.natDegree - Q.natDegree := by
  rw [exceptionalCorrection_def, natDegree_neg, natDegree_div P hQ]

/-- The exceptional set is the support of the quotient `P / Q`. -/
@[simp]
theorem support_exceptionalCorrection (P Q : K[X]) :
    (exceptionalCorrection P Q).support = (P / Q).support := by
  rw [exceptionalCorrection_def, support_neg]

/-- The exceptional set is nonempty if and only if `deg Q ≤ deg P`. As `Q ≠ 0`, this includes
`P ≠ 0`. -/
theorem support_exceptionalCorrection_nonempty_iff {P Q : K[X]} (hQ : Q ≠ 0) :
    (exceptionalCorrection P Q).support.Nonempty ↔ Q.degree ≤ P.degree := by
  rw [Polynomial.support_nonempty, Ne, exceptionalCorrection_eq_zero_iff hQ, not_lt]

/-- If `deg Q ≤ deg P`, the largest element of the exceptional set is `deg P - deg Q`. -/
theorem isGreatest_support_exceptionalCorrection {P Q : K[X]} (hQ : Q ≠ 0)
    (h : Q.degree ≤ P.degree) :
    IsGreatest ((exceptionalCorrection P Q).support : Set ℕ) (P.natDegree - Q.natDegree) := by
  rw [← natDegree_exceptionalCorrection P hQ]
  refine ⟨natDegree_mem_support_of_ne_zero ?_, fun n hn ↦ le_natDegree_of_mem_supp n hn⟩
  rwa [Ne, exceptionalCorrection_eq_zero_iff hQ, not_lt]

end Polynomial

namespace PowerSeries

open Polynomial (exceptionalCorrection)

variable {P Q : K[X]} {f g : K⟦X⟧}

/-- If `f * Q = P`, then the sum of `f` and the exceptional correction is the fraction with
denominator `Q` whose numerator is the remainder of `P` modulo `Q`. -/
theorem add_coe_exceptionalCorrection_mul_coe (hf : f * (Q : K⟦X⟧) = P) :
    (f + (exceptionalCorrection P Q : K⟦X⟧)) * (Q : K⟦X⟧) = (P % Q : K[X]) := by
  simp [← Polynomial.add_exceptionalCorrection_mul, add_mul, hf]

/-- Let `f * Q = P` with `Q ≠ 0`. A power series `g` is the fraction with denominator `Q` whose
numerator is the remainder of `P` modulo `Q` if and only if it is the sum of `f` and the exceptional
correction. -/
theorem mul_coe_eq_mod_iff (hQ : Q ≠ 0) (hf : f * (Q : K⟦X⟧) = P) :
    g * (Q : K⟦X⟧) = (P % Q : K[X]) ↔ g = f + (exceptionalCorrection P Q : K⟦X⟧) := by
  rw [← add_coe_exceptionalCorrection_mul_coe hf]
  exact mul_left_inj' (Polynomial.coe_eq_zero_iff.not.2 hQ)

/-- Let `f * Q = P` and `g * Q = P % Q` with `Q ≠ 0`. The coefficients of `X ^ n` in `f` and `g`
agree if and only if `n` is not in the exceptional set of `f`. -/
theorem coeff_eq_coeff_iff_notMem_support_exceptionalCorrection (hQ : Q ≠ 0)
    (hf : f * (Q : K⟦X⟧) = P) (hg : g * (Q : K⟦X⟧) = (P % Q : K[X])) (n : ℕ) :
    coeff n g = coeff n f ↔ n ∉ (exceptionalCorrection P Q).support := by
  rw [(mul_coe_eq_mod_iff hQ hf).1 hg, map_add, Polynomial.coeff_coe, add_eq_left,
    Polynomial.notMem_support_iff]

/-- If `(∑ f(n) Xⁿ) * Q = P`, then subtracting from `f` the coefficients of a polynomial `S`
replaces the numerator `P` by `P - S * Q`. -/
theorem mk_sub_coeff_mul_coe {R : Type*} [Ring R] {f : ℕ → R} {P Q : R[X]}
    (hf : mk f * (Q : R⟦X⟧) = P) (S : R[X]) :
    mk (fun n ↦ f n - S.coeff n) * (Q : R⟦X⟧) = (P - S * Q : R[X]) := by
  have hmk : mk (fun n ↦ f n - S.coeff n) = mk f - (S : R⟦X⟧) := by
    ext n
    simp
  rw [hmk, sub_mul, hf]
  simp only [← Polynomial.coeToPowerSeries.ringHom_apply, map_sub, map_mul]

/-- If `∑ f(n) Xⁿ` is the fraction of `P` by `Q`, then subtracting from `f` the coefficients of the
quotient `P / Q` leaves the coefficients of the fraction of the remainder `P % Q` by `Q`. -/
theorem mk_sub_coeff_div_mul_coe {f : ℕ → K} (hf : mk f * (Q : K⟦X⟧) = P) :
    mk (fun n ↦ f n - (P / Q).coeff n) * (Q : K⟦X⟧) = (P % Q : K[X]) := by
  rw [mk_sub_coeff_mul_coe hf, EuclideanDomain.mod_eq_sub_mul_div, mul_comm Q]

/-- **The finite prefix of a rational power series**: let `f * Q = P` with `Q ≠ 0`. For a polynomial
`f₁`, the series `f + f₁` is a fraction with denominator `Q` and a numerator of degree less than
that of `Q` if and only if `f₁` is the exceptional correction. -/
theorem exists_degree_lt_iff_eq_exceptionalCorrection (hQ : Q ≠ 0) (hf : f * (Q : K⟦X⟧) = P)
    (f₁ : K[X]) :
    (∃ R : K[X], R.degree < Q.degree ∧ (f + (f₁ : K⟦X⟧)) * (Q : K⟦X⟧) = R) ↔
      f₁ = exceptionalCorrection P Q := by
  have h : (f + (f₁ : K⟦X⟧)) * (Q : K⟦X⟧) = (P + f₁ * Q : K[X]) := by
    simp [add_mul, hf]
  simp_rw [Polynomial.eq_exceptionalCorrection_iff hQ, h, Polynomial.coe_inj]
  exact exists_eq_right'

/-- The exceptional correction depends only on the power series `f`, not on the polynomials `P` and
`Q ≠ 0` with `f * Q = P`. -/
theorem exceptionalCorrection_eq_of_mul_coe_eq {P' Q' : K[X]} (hQ : Q ≠ 0) (hQ' : Q' ≠ 0)
    (hf : f * (Q : K⟦X⟧) = P) (hf' : f * (Q' : K⟦X⟧) = P') :
    exceptionalCorrection P Q = exceptionalCorrection P' Q' := by
  rw [Polynomial.exceptionalCorrection_def, Polynomial.exceptionalCorrection_def,
    Polynomial.div_eq_div_of_mul_eq_mul hQ hQ']
  rw [← Polynomial.coe_inj (R := K), Polynomial.coe_mul, Polynomial.coe_mul, ← hf, ← hf',
    mul_right_comm]

end PowerSeries
