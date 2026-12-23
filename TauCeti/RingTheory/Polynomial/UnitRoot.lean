/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Inverting a root of a polynomial with unit constant term

The root in `AdjoinRoot` is a unit. When a root in another ring commutes with the
coefficients, polynomial evaluation transports that inverse, even if the target ring is
noncommutative.
-/

public section

namespace Polynomial

/-- A root of a polynomial with invertible constant coefficient is invertible in any ring in
which it commutes with the image of the coefficient ring. -/
theorem isUnit_of_eval₂_eq_zero_of_isUnit_coeff_zero {R A : Type*} [CommRing R] [Ring A]
    (f : R →+* A) (t : A) (hcomm : ∀ c, Commute (f c) t) {P : R[X]}
    (hP : P.eval₂ f t = 0) (hP₀ : IsUnit (P.coeff 0)) : IsUnit t := by
  let ev := eval₂RingHom' f t hcomm
  let φ : AdjoinRoot P →+* A := Ideal.Quotient.lift (Ideal.span {P}) ev <| by
    intro q hq
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hq
    rw [map_mul, show ev P = 0 from hP, zero_mul]
  have hφ : φ (AdjoinRoot.root P) = t := by
    change ev X = t
    exact eval₂_X f t
  rw [← hφ]
  exact (AdjoinRoot.isUnit_root_of_isUnit_coeff_zero hP₀).map φ

/-- If a root of a polynomial with unit constant coefficient commutes with the coefficients, it
has a right inverse given by evaluating a polynomial. -/
theorem exists_eval₂_right_inverse_of_eval₂_eq_zero_of_isUnit_coeff_zero
    {R A : Type*} [CommRing R] [Ring A] (f : R →+* A) (t : A) (hcomm : ∀ c, Commute (f c) t)
    {P : R[X]} (hP : P.eval₂ f t = 0) (hP₀ : IsUnit (P.coeff 0)) :
    ∃ Q : R[X], t * Q.eval₂ f t = 1 := by
  let ev := eval₂RingHom' f t hcomm
  let φ : AdjoinRoot P →+* A := Ideal.Quotient.lift (Ideal.span {P}) ev <| by
    intro q hq
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hq
    rw [map_mul, show ev P = 0 from hP, zero_mul]
  obtain ⟨u, hu⟩ := AdjoinRoot.isUnit_root_of_isUnit_coeff_zero hP₀
  obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {P}) ((u⁻¹).val)
  have hφ : φ (AdjoinRoot.root P) = t := by
    change ev X = t
    exact eval₂_X f t
  refine ⟨Q, ?_⟩
  change t * ev Q = 1
  rw [← hφ, ← show φ (Ideal.Quotient.mk (Ideal.span {P}) Q) = ev Q from rfl, hQ, ← map_mul,
    ← hu, u.mul_inv, map_one]

end Polynomial

#lint only simpNF unusedArguments
