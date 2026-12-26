/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Generating functions of sequences with a linear recurrence

Let `Q = ∑ Qᵢ Xⁱ` be a polynomial of degree at most `d` over a semiring `R`. A sequence `f : ℕ → R`
satisfies the recurrence `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` for all `n` if and only if
`Q * ∑ f(n) Xⁿ` is a polynomial of degree less than `d`: the left side of the recurrence at `n` is
the coefficient of `X ^ (n + d)` in this product. No condition on the coefficients of `Q` is needed.

## Main results

* `PowerSeries.coeff_add_coe_mul_mk`: the coefficient of `X ^ (n + d)` in `Q * ∑ f(n) Xⁿ` is
  `∑_{i ≤ d} Qᵢ f(n + d - i)`.
* `PowerSeries.coeff_coe_mul_mk_eq_zero_iff`: the coefficients of `Q * ∑ f(n) Xⁿ` vanish from
  `X ^ d` on if and only if `f` satisfies the recurrence.
* `PowerSeries.degree_lt_iff_of_coe_mul_mk_eq`: if `Q * ∑ f(n) Xⁿ` is a polynomial `P`, then `P` has
  degree less than `d` if and only if `f` satisfies the recurrence.
* `PowerSeries.exists_coe_mul_mk_eq_iff`: `Q * ∑ f(n) Xⁿ` is a polynomial of degree less than `d` if
  and only if `f` satisfies the recurrence.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Theorem 4.1.1, pp. 464–465.
* The statements are adapted from AxiomMath/EnumerativeCombinatorics (Colin Defant,
  Apache 2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, directory
  `EnumerativeCombinatorics/RationalSeries`: `coeff_mk_mul_coe_of_natDegree_le` and
  `exists_degree_lt_mk_mul_eq_iff_satisfiesRecurrence` in `Basic.lean`, and
  `exists_degree_lt_mk_mul_eq_iff` in `MinimalRecurrence.lean`.
-/

public section

open Finset
open scoped Polynomial

namespace PowerSeries

variable {R : Type*} [Semiring R]

/-- For a polynomial `Q` of degree at most `d`, the coefficient of `X ^ (n + d)` in
`Q * ∑ f(n) Xⁿ` is `∑_{i ≤ d} Qᵢ f(n + d - i)`. -/
theorem coeff_add_coe_mul_mk {Q : R[X]} {d : ℕ} (hQ : Q.natDegree ≤ d) (f : ℕ → R) (n : ℕ) :
    coeff (n + d) ((Q : R⟦X⟧) * mk f) = ∑ i ∈ range (d + 1), Q.coeff i * f (n + d - i) := by
  rw [coeff_coe_mul_eq_sum Q (mk f) (Nat.lt_succ_of_le hQ)]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [coeff_X_pow_mul', ite_eq_left (by grind), coeff_mk]

/-- For a polynomial `Q` of degree at most `d`, the coefficients of `Q * ∑ f(n) Xⁿ` vanish from
`X ^ d` on if and only if `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` for all `n`. -/
theorem coeff_coe_mul_mk_eq_zero_iff {Q : R[X]} {d : ℕ} (hQ : Q.natDegree ≤ d) (f : ℕ → R) :
    (∀ m, d ≤ m → coeff m ((Q : R⟦X⟧) * mk f) = 0) ↔
      ∀ n, ∑ i ∈ range (d + 1), Q.coeff i * f (n + d - i) = 0 := by
  simp_rw [← coeff_add_coe_mul_mk hQ]
  exact ⟨fun h n ↦ h _ (Nat.le_add_left d n), fun h m hm ↦ by
    simpa [Nat.sub_add_cancel hm] using h (m - d)⟩

/-- If `Q` is a polynomial of degree at most `d` and `Q * ∑ f(n) Xⁿ` is a polynomial `P`, then `P`
has degree less than `d` if and only if `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` for all `n`. -/
theorem degree_lt_iff_of_coe_mul_mk_eq {Q P : R[X]} {d : ℕ} (hQ : Q.natDegree ≤ d) {f : ℕ → R}
    (h : (Q : R⟦X⟧) * mk f = P) :
    P.degree < d ↔ ∀ n, ∑ i ∈ range (d + 1), Q.coeff i * f (n + d - i) = 0 := by
  simp_rw [← coeff_coe_mul_mk_eq_zero_iff hQ, h, Polynomial.coeff_coe,
    Polynomial.degree_lt_iff_coeff_zero]

/-- **Rational series and linear recurrences**: for a polynomial `Q` of degree at most `d`, the
product `Q * ∑ f(n) Xⁿ` is a polynomial of degree less than `d` if and only if
`∑_{i ≤ d} Qᵢ f(n + d - i) = 0` for all `n`. -/
theorem exists_coe_mul_mk_eq_iff {Q : R[X]} {d : ℕ} (hQ : Q.natDegree ≤ d) (f : ℕ → R) :
    (∃ P : R[X], P.degree < d ∧ (Q : R⟦X⟧) * mk f = P) ↔
      ∀ n, ∑ i ∈ range (d + 1), Q.coeff i * f (n + d - i) = 0 := by
  refine ⟨fun ⟨P, hP, h⟩ ↦ (degree_lt_iff_of_coe_mul_mk_eq hQ h).1 hP, fun h ↦ ?_⟩
  obtain ⟨P, hP, hPQ⟩ := exists_degree_lt_coe_eq _ ((coeff_coe_mul_mk_eq_zero_iff hQ f).2 h)
  exact ⟨P, hP, hPQ.symm⟩

end PowerSeries
