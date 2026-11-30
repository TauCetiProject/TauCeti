/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Chern
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Chern coefficients and elementary symmetric polynomials

Substituting the elementary symmetric polynomials for a finite Chern coefficient family
recovers `TauCeti.esymmInt` at every integer index. This includes the negative indices in
dual Jacobi–Trudi determinants, where the value must be zero.
-/

public section

namespace TauCeti

open MvPolynomial

/-- The Chern coefficients of an alphabet are its elementary symmetric polynomials,
extended by zero at negative indices and above the alphabet size. -/
@[simp] theorem elementaryCoefficient_esymm {R : Type*} [CommSemiring R] (a : ℕ) (r : ℤ) :
    elementaryCoefficient (fun i : Fin a ↦ esymm (Fin a) R ((i : ℕ) + 1)) r =
      esymmInt (Fin a) R r := by
  by_cases hr : r < 0
  · simp [hr]
  rw [esymmInt_of_nonneg (by omega), elementaryCoefficient_of_nonneg _ (by omega)]
  rcases r.toNat with _ | k
  · simp
  · by_cases hk : k < a
    · exact chernPolynomial_coeff_succ _ ⟨k, hk⟩
    · rw [chernPolynomial_coeff_eq_zero _ (by omega), esymm_eq_zero_of_card_lt (by simpa using
        (by omega : a < k + 1))]

end TauCeti
