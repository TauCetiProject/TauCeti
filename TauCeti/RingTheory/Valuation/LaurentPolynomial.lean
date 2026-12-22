/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Valuation.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Inversion and the valuation at infinity on fields over Laurent polynomials

Let `R` be a commutative ring. The involution `T ↦ T⁻¹` of `R[T;T⁻¹]` extends to every fraction
field `K` of `R[T;T⁻¹]` (`TauCeti.laurentFractionInvert`).

Let `w` be a valuation of a field `K` over `R[T;T⁻¹]` for which the Laurent polynomials of value at
most `1` are those with no positive exponents, as for the valuation at infinity of `R(T)`. Then the
Laurent polynomials with only negative exponents have value less than `1`
(`TauCeti.valuation_algebraMap_lt_one`), and a Laurent polynomial of value at most `1` that is fixed
by `T ↦ T⁻¹` is a constant (`TauCeti.eq_C_of_invert_eq_of_valuation_le_one`). These facts are used
with the bar involution of a quantum group: they make an integral vector that is almost orthogonal
and fixed by the involution unique up to sign.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 14.
-/

public section

open LaurentPolynomial

namespace TauCeti

section Inversion

variable {R : Type*} [CommRing R] (K : Type*) [Field K] [Algebra R[T;T⁻¹] K]
  [IsFractionRing R[T;T⁻¹] K]

/-- The automorphism `T ↦ T⁻¹` of a fraction field of `R[T;T⁻¹]`. -/
noncomputable def laurentFractionInvert : K ≃+* K :=
  IsFractionRing.ringEquivOfRingEquiv (invert : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]).toRingEquiv

@[simp]
theorem laurentFractionInvert_algebraMap (p : R[T;T⁻¹]) :
    laurentFractionInvert (R := R) K (algebraMap R[T;T⁻¹] K p) = algebraMap R[T;T⁻¹] K (invert p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ p

/-- `T ↦ T⁻¹` is an involution of a fraction field of `R[T;T⁻¹]`. -/
@[simp]
theorem laurentFractionInvert_laurentFractionInvert (x : K) :
    laurentFractionInvert (R := R) K (laurentFractionInvert (R := R) K x) = x := by
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := R[T;T⁻¹]) x
  simp [involutive_invert _]

theorem laurentFractionInvert_involutive :
    Function.Involutive (laurentFractionInvert (R := R) K) :=
  laurentFractionInvert_laurentFractionInvert K

end Inversion

/-- A Laurent polynomial that is fixed by `T ↦ T⁻¹` and has no positive exponents is a constant. -/
theorem eq_C_of_invert_eq_of_coeff_eq_zero {R : Type*} [CommSemiring R] {p : R[T;T⁻¹]}
    (hp : invert p = p) (h : ∀ n, 0 < n → p.coeff n = 0) : p = C (p.coeff 0) := by
  ext n
  rw [C_apply]
  split_ifs with hn
  · rw [hn]
  · rcases lt_or_gt_of_ne hn with hn | hn
    · rw [← hp, invert_apply, h _ (by omega)]
    · exact h _ hn

section Valuation

variable {R K Γ₀ : Type*} [CommRing R] [Field K] [Algebra R[T;T⁻¹] K]
  [LinearOrderedCommGroupWithZero Γ₀] {w : Valuation K Γ₀}
  (hw : ∀ p : R[T;T⁻¹], w (algebraMap _ K p) ≤ 1 ↔ ∀ n, 0 < n → p.coeff n = 0)

/-- A ring with a homomorphism from its Laurent polynomials to a field is nontrivial. -/
private theorem nontrivial_of_algebra_laurent (R K : Type*) [CommRing R] [Field K]
    [Algebra R[T;T⁻¹] K] : Nontrivial R :=
  have := (algebraMap R[T;T⁻¹] K).domain_nontrivial
  (C : R →+* R[T;T⁻¹]).domain_nontrivial

include hw

/-- The positive powers of `T` have value greater than `1`. -/
theorem one_lt_valuation_algebraMap_T {n : ℤ} (hn : 0 < n) :
    1 < w (algebraMap R[T;T⁻¹] K (T n)) := by
  have := nontrivial_of_algebra_laurent R K
  rw [← not_le, hw]
  intro h
  simpa [T_apply] using h n hn

/-- The Laurent polynomials with only negative exponents have value less than `1`. -/
theorem valuation_algebraMap_lt_one {p : R[T;T⁻¹]} (hp : ∀ n, 0 ≤ n → p.coeff n = 0) :
    w (algebraMap _ K p) < 1 := by
  -- `T p` has no positive exponents, and `T` has value greater than `1`.
  have h : w (algebraMap _ K (T 1 * p)) ≤ 1 := (hw _).2 fun n hn ↦ by
    rw [T_mul, coeff_mul_T]
    exact hp _ (by omega)
  rw [map_mul, map_mul] at h
  by_contra! h1
  exact h.not_gt ((one_lt_valuation_algebraMap_T hw one_pos).trans_le (le_mul_of_one_le_right' h1))

/-- A Laurent polynomial of value at most `1` that is fixed by `T ↦ T⁻¹` is a constant. -/
theorem eq_C_of_invert_eq_of_valuation_le_one {p : R[T;T⁻¹]} (hp : invert p = p)
    (h : w (algebraMap _ K p) ≤ 1) : p = C (p.coeff 0) :=
  eq_C_of_invert_eq_of_coeff_eq_zero hp ((hw p).1 h)

end Valuation

end TauCeti
