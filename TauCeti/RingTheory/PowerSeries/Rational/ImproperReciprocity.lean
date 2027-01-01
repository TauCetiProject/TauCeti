/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Rational.Reciprocity
import TauCeti.Algebra.LinearRecurrence.IntExtension
import TauCeti.RingTheory.PowerSeries.LinearRecurrence
import TauCeti.RingTheory.PowerSeries.Rational.ExceptionalCorrection

/-!
# Popoviciu's reciprocity for improper fractions

Let `K` be a field and let `F` be a power series over `K` with `F * Q = P` for polynomials `P` and
`Q ≠ 0`. If `deg P < deg Q`, the coefficients of `F` extend to a sequence `g` on `ℤ` that satisfies
the linear recurrence read off from `Q` at every integer, and Popoviciu's reciprocity
`TauCeti.ratFunc_negSeries` says that `∑_{n ≥ 1} g(-n) Xⁿ` is the rational function `-F(1 / X)`.

If `deg Q ≤ deg P`, the coefficients of `F` do not satisfy the recurrence from the start. Division
with remainder writes `F` as the sum of the polynomial `L = P / Q` and the fraction with numerator
`P % Q` and denominator `Q`. The coefficients of the second summand are those of `F` except at the
finitely many exponents of `L`, and they extend to a sequence `g` on `ℤ` as before. This file proves
that `g` exists and is unique, and that
`∑_{n ≥ 1} g(-n) Xⁿ = L(1 / X) - F(1 / X)`
as rational functions.

For example, `F = (1 + X²) / (1 - X - X²) = 1 + X + 3X² + 4X³ + 7X⁴ + ⋯` has `L = -1`, and `g` is
the sequence of Lucas numbers, with `g(0) = 2` and `g(-1) = -1`.

## Main results

* `TauCeti.existsUnique_int_recurrence_mul_coe_eq_mod`: exactly one sequence `g` on `ℤ` satisfies
  the recurrence read off from `Q` at every integer and has `(∑_{n ≥ 0} g(n) Xⁿ) * Q = P % Q`. By
  `PowerSeries.coeff_eq_coeff_iff_notMem_support_exceptionalCorrection`, for `n ≥ 0` the value
  `g(n)` is the coefficient of `X ^ n` in `F` if and only if the coefficient of `X ^ n` in `L`
  is `0`.
* `TauCeti.ratFunc_negSeries_of_mul_coe_eq_mod`: the reciprocity
  `∑_{n ≥ 1} g(-n) Xⁿ = L(1 / X) - F(1 / X)`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press,
  2012, Propositions 4.2.2 and 4.2.3.
* M. Beck and R. Sanyal, *Combinatorial Reciprocity Theorems*, American Mathematical Society, 2018,
  Corollary 4.1.8, p. 112, which treats the denominators `(1 - X) ^ (d + 1)`.
-/

public section

open Equiv Finset PowerSeries
open scoped Polynomial

namespace TauCeti

variable {K : Type*} [Field K] {P Q : K[X]} {F : K⟦X⟧}

/-- Let `F` be a power series over a field with `F * Q = P` for polynomials `P` and `Q ≠ 0`. There
is exactly one function `g` on `ℤ` with `∑_{i ≤ d} Qᵢ g(n + d - i) = 0` for every integer `n`, where
`d` is the degree of `Q`, such that `∑_{n ≥ 0} g(n) Xⁿ` is the fraction with numerator `P % Q` and
denominator `Q`. -/
theorem existsUnique_int_recurrence_mul_coe_eq_mod (hQ : Q ≠ 0) (hF : F * (Q : K⟦X⟧) = P) :
    ∃! g : ℤ → K,
      (∀ n : ℤ, ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * g (n + Q.natDegree - i) = 0) ∧
        mk (fun n : ℕ ↦ g n) * (Q : K⟦X⟧) = (P % Q : K[X]) := by
  -- The coefficients of the fraction of `P % Q` by `Q` satisfy the recurrence on `ℕ`.
  set f : ℕ → K := fun n ↦ coeff n (F + (Polynomial.exceptionalCorrection P Q : K⟦X⟧)) with hf
  have hfQ : mk f * (Q : K⟦X⟧) = (P % Q : K[X]) :=
    (mul_coe_eq_mod_iff hQ hF).2 (by ext; rw [hf, coeff_mk])
  have h := existsUnique_int_extension (p := Q.reverse) (by simpa using hQ)
    ((aeval_funLeft_succ_reverse_eq_zero_iff hQ hfQ).2 (Polynomial.degree_mod_lt P hQ))
  refine (existsUnique_congr fun g ↦ and_congr ?_ ?_).1 h
  · simp [funext_iff, Polynomial.reverse, Polynomial.aeval_funLeft_add_one_reflect_apply le_rfl]
  · simp [mul_coe_eq_mod_iff hQ hF, PowerSeries.ext_iff, hf]

/-- **Popoviciu's reciprocity for improper fractions**. Let `Q ≠ 0` be a polynomial of degree at
most `d` over a field and let `F * Q = P`. Let `g` be a function on `ℤ` with
`∑_{i ≤ d} Qᵢ g(n + d - i) = 0` for every integer `n`, such that `∑_{n ≥ 0} g(n) Xⁿ` is the fraction
with numerator `P % Q` and denominator `Q`. Then `∑_{n ≥ 1} g(-n) Xⁿ` is the rational function
`L(1 / X) - F(1 / X)`, where `L = P / Q` is the quotient in the division with remainder. The
substitution `X ↦ 1 / X` is the automorphism `TauCeti.RatFunc.branchPointAut` of `K(X)` for the
exchange of `0` and `∞`. -/
theorem ratFunc_negSeries_of_mul_coe_eq_mod {d : ℕ} {g : ℤ → K} (hQ : Q.natDegree ≤ d)
    (hQ0 : Q ≠ 0) (hF : F * (Q : K⟦X⟧) = P)
    (hg : ∀ n : ℤ, ∑ i ∈ range (d + 1), Q.coeff i * g (n + d - i) = 0)
    (hgP : mk (fun n : ℕ ↦ g n) * (Q : K⟦X⟧) = (P % Q : K[X])) :
    (isRational_negSeries hQ hQ0 hg).ratFunc =
      RatFunc.branchPointAut K (swap 0 2) (algebraMap K[X] (RatFunc K) (P / Q)) -
        RatFunc.branchPointAut K (swap 0 2)
          (isRational_iff_exists_ne_zero.2 ⟨P, Q, hQ0, hF⟩).ratFunc := by
  have hF' : IsRational F := isRational_iff_exists_ne_zero.2 ⟨P, Q, hQ0, hF⟩
  have h : (isRational_mk_natCast_of_sum_coeff_mul_eq_zero hQ hQ0 fun n ↦ hg n).ratFunc =
      hF'.ratFunc - algebraMap K[X] (RatFunc K) (P / Q) := by
    rw [IsRational.ratFunc_eq_iff, (mul_coe_eq_mod_iff hQ0 hF).1 hgP]
    simp [Polynomial.exceptionalCorrection_def, sub_eq_add_neg, RatFunc.coe_coe]
  rw [ratFunc_negSeries hQ hQ0 hg, h, map_sub, neg_sub]

end TauCeti
