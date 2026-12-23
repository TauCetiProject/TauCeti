/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div

/-!
# Inverting a root with a unit constant coefficient

Let a ring element commute with the image of the coefficients of a polynomial that vanishes
at it. If the polynomial has a unit constant coefficient, that element is a unit and its
two-sided inverse is the value of another polynomial. This applies to operators in an
endomorphism ring.
-/

public section

namespace Polynomial

/-- A root that commutes with the coefficients of a polynomial with unit constant coefficient
has a two-sided inverse given by evaluating a polynomial. -/
theorem exists_eval₂_inverse_of_eval₂_eq_zero_of_isUnit_coeff_zero
    {R A : Type*} [Ring R] [Ring A] (f : R →+* A) (t : A) (hcomm : ∀ c, Commute (f c) t)
    {P : R[X]} (hP : P.eval₂ f t = 0) (hP₀ : IsUnit (P.coeff 0)) :
    ∃ Q : R[X], t * Q.eval₂ f t = 1 ∧ Q.eval₂ f t * t = 1 := by
  obtain ⟨u, hu⟩ := hP₀
  let ev := eval₂RingHom' f t hcomm
  have hev (q : R[X]) : ev q = q.eval₂ f t := rfl
  have hX : ev X = t := (hev X).trans (eval₂_X _ _)
  have hC : ∀ c, ev (C c) = f c := fun c ↦ (hev (C c)).trans (eval₂_C _ _)
  have hx : t * ev P.divX = -(f (u : R)) := by
    have h := congrArg ev (X_mul_divX_add P)
    rw [map_add, map_mul, hX, hC, hev P, hP, ← hu] at h
    exact eq_neg_of_add_eq_zero_left h
  let Q := -(P.divX * C ((u⁻¹ : Rˣ) : R))
  have hQ : t * ev Q = 1 := by
    dsimp only [Q]
    rw [map_neg, map_mul, hC, mul_neg, ← mul_assoc, hx, neg_mul, neg_neg, ← map_mul,
      Units.mul_inv, map_one]
  refine ⟨Q, ?_, ?_⟩
  · simpa only [hev] using hQ
  · rw [← hev Q, ← hX, ← map_mul, ← X_mul, map_mul, hX, hQ]

/-- A polynomial root is a unit if the constant coefficient is a unit and the root commutes
with the image of the coefficient ring. -/
theorem isUnit_of_eval₂_eq_zero_of_isUnit_coeff_zero {R A : Type*} [Ring R] [Ring A]
    (f : R →+* A) (t : A) (hcomm : ∀ c, Commute (f c) t) {P : R[X]}
    (hP : P.eval₂ f t = 0) (hP₀ : IsUnit (P.coeff 0)) : IsUnit t := by
  obtain ⟨Q, h₁, h₂⟩ := exists_eval₂_inverse_of_eval₂_eq_zero_of_isUnit_coeff_zero f t hcomm hP hP₀
  exact ⟨⟨t, Q.eval₂ f t, h₁, h₂⟩, rfl⟩

end Polynomial
