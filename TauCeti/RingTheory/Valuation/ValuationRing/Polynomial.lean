/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Algebra.Polynomial.Degree.Support

/-!
# Normalizing a polynomial over a valuation ring

Let `A` be a commutative ring in which any two elements are comparable for divisibility
(`PreValuationRing A`), for example a valuation ring. Then a nonzero polynomial over `A` is a
nonzero constant times a polynomial with a coefficient equal to `1`: divide by a coefficient that
divides all the others.

## Main statements

* `ValuationRing.exists_coeff_eq_one_and_eq_C_mul`: over such a ring, a nonzero polynomial is a
  nonzero constant times a polynomial with a coefficient equal to `1`.
-/

public section

open Polynomial

namespace ValuationRing

/-- **Normalizing a polynomial over a valuation ring.** Over a commutative ring `A` with
`PreValuationRing A`, a nonzero polynomial `p` is `C c * q` for a nonzero `c ∈ A` and a polynomial
`q` one of whose coefficients is `1`. -/
theorem exists_coeff_eq_one_and_eq_C_mul {A : Type*} [CommRing A] [PreValuationRing A]
    {p : A[X]} (hp : p ≠ 0) : ∃ c ≠ 0, ∃ q : A[X], (∃ i, q.coeff i = 1) ∧ p = C c * q := by
  classical
  have : Nontrivial A := nontrivial_iff.mp ⟨⟨p, 0, hp⟩⟩
  -- The ideals of `A` are totally ordered, so some coefficient divides all the others.
  obtain ⟨k, hk, hmax⟩ := p.support.exists_max_image (fun i ↦ Ideal.span {p.coeff i})
    (nonempty_support_iff.mpr hp)
  obtain ⟨q, hq⟩ := (C_dvd_iff_dvd_coeff _ _).mpr fun i ↦ by
    by_cases hi : i ∈ p.support
    · exact Ideal.span_singleton_le_span_singleton.mp (hmax i hi)
    · rw [notMem_support_iff.mp hi]
      exact dvd_zero _
  -- Add `monomial k (1 - q.coeff k)` to `q`; this does not change `C (p.coeff k) * q`.
  have hk' := congrArg (·.coeff k) hq
  simp only [coeff_C_mul] at hk'
  refine ⟨p.coeff k, mem_support_iff.mp hk, q + monomial k (1 - q.coeff k), ⟨k, by simp⟩, ?_⟩
  rw [mul_add, C_mul_monomial, mul_sub, mul_one, ← hk', sub_self, monomial_zero_right, add_zero]
  exact hq

end ValuationRing
