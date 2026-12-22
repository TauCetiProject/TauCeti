/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Valuation.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Inversion

/-!
# Valuations at infinity and Laurent polynomials

Let `w` be a valuation of a nontrivial ring over `R[T;T⁻¹]` for which the Laurent polynomials of
value at most `1` are those with no positive exponents, as for the valuation at infinity of `R(T)`.
Then:

* the positive powers of `T` have value greater than `1`
  (`TauCeti.one_lt_valuation_algebraMap_T`);
* the Laurent polynomials with only negative exponents have value less than `1`
  (`TauCeti.valuation_algebraMap_lt_one_of_coeff_eq_zero`);
* a Laurent polynomial of value at most `1` that is fixed by `T ↦ T⁻¹` is a constant
  (`TauCeti.eq_C_of_invert_eq_self_of_valuation_le_one`).

The last statement is the integrality step in Lusztig's characterization of the canonical basis of a
quantum group up to signs: it shows that coefficients in `ℤ[v, v⁻¹]` that are fixed by the bar
involution and have no pole at `v = ∞` are integers.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 14.
-/

public section

open LaurentPolynomial

namespace TauCeti

variable {R K Γ₀ : Type*} [CommRing R] [CommRing K] [Nontrivial K] [Algebra R[T;T⁻¹] K]
  [LinearOrderedCommMonoidWithZero Γ₀] {w : Valuation K Γ₀}
  (hw : ∀ p : R[T;T⁻¹], w (algebraMap _ K p) ≤ 1 ↔ ∀ n, 0 < n → p.coeff n = 0)

include hw

/-- If the Laurent polynomials of value at most `1` are those with no positive exponents, then the
positive powers of `T` have value greater than `1`. -/
theorem one_lt_valuation_algebraMap_T {n : ℤ} (hn : 0 < n) :
    1 < w (algebraMap R[T;T⁻¹] K (T n)) := by
  have := (algebraMap R[T;T⁻¹] K).domain_nontrivial
  have := (C : R →+* R[T;T⁻¹]).domain_nontrivial
  rw [← not_le, hw]
  intro h
  simpa [T_apply] using h n hn

/-- If the Laurent polynomials of value at most `1` are those with no positive exponents, then those
with only negative exponents have value less than `1`. -/
theorem valuation_algebraMap_lt_one_of_coeff_eq_zero {p : R[T;T⁻¹]}
    (hp : ∀ n, 0 ≤ n → p.coeff n = 0) : w (algebraMap _ K p) < 1 := by
  -- `T p` has no positive exponents, and `T` has value greater than `1`.
  have h : w (algebraMap _ K (T 1 * p)) ≤ 1 := (hw _).2 fun n hn ↦ by
    rw [T_mul, coeff_mul_T]
    exact hp _ (by omega)
  rw [map_mul, map_mul] at h
  by_contra! h1
  exact h.not_gt ((one_lt_valuation_algebraMap_T hw one_pos).trans_le (le_mul_of_one_le_right' h1))

omit [Nontrivial K] in
/-- If the Laurent polynomials of value at most `1` are those with no positive exponents, then such
a Laurent polynomial that is fixed by `T ↦ T⁻¹` is a constant. -/
theorem eq_C_of_invert_eq_self_of_valuation_le_one {p : R[T;T⁻¹]} (hp : invert p = p)
    (h : w (algebraMap _ K p) ≤ 1) : p = C (p.coeff 0) :=
  eq_C_of_invert_eq_self_of_coeff_eq_zero hp ((hw p).1 h)

end TauCeti
