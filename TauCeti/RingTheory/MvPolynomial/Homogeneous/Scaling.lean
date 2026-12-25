/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Homogeneity from scaling the variables

Substituting `c X` for the variables `X` multiplies the coefficient of a monomial `m` by
`c ^ deg m` (`MvPolynomial.coeff_aeval_smul_X`). So a polynomial over a ring without zero divisors
with `P(c X) = c ^ d P(X)` for one `c` whose powers are pairwise distinct is homogeneous of degree
`d` (`MvPolynomial.isHomogeneous_of_aeval_smul_X`); in characteristic zero `c = 2` will do
(`MvPolynomial.isHomogeneous_of_aeval_two_smul_X`). These are the weight-one cases of
`MvPolynomial.coeff_aeval_C_pow_mul_X` and
`MvPolynomial.isWeightedHomogeneous_of_aeval_C_pow_mul_X_eq`, in the scalar form of Mathlib's
`MvPolynomial.IsHomogeneous.aeval_smul`, which is the converse.

## Attribution

Adapted from the homogeneity of the polynomials in
`src/New/OneLift/ComparisonOperator/FirstFactors.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- Substituting `c X` for the variables `X` multiplies the coefficient of `m` by `c ^ deg m`. -/
@[simp]
theorem coeff_aeval_smul_X (c : R) (P : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (aeval (fun z ↦ c • X z) P).coeff m = c ^ m.degree * P.coeff m := by
  simpa only [Pi.one_apply, pow_one, smul_eq_C_mul, Finsupp.degree_eq_weight_one (R := ℕ)] using
    coeff_aeval_C_pow_mul_X c (fun _ ↦ 1) P m

/-- A polynomial over a ring without zero divisors with `P(c X) = c ^ d P(X)`, for a `c` whose
powers are pairwise distinct, is homogeneous of degree `d`. -/
theorem isHomogeneous_of_aeval_smul_X [IsCancelMulZero R] {c : R}
    (hc : Function.Injective (c ^ · : ℕ → R)) {P : MvPolynomial σ R} {d : ℕ}
    (h : aeval (fun z ↦ c • X z) P = c ^ d • P) : P.IsHomogeneous d :=
  isWeightedHomogeneous_of_aeval_C_pow_mul_X_eq hc
    (by simpa only [Pi.one_apply, pow_one, smul_eq_C_mul] using h)

/-- A polynomial over a ring of characteristic zero without zero divisors with
`P(2 X) = 2 ^ d P(X)` is homogeneous of degree `d`. -/
theorem isHomogeneous_of_aeval_two_smul_X [IsCancelMulZero R] [CharZero R] {P : MvPolynomial σ R}
    {d : ℕ} (h : aeval (fun z ↦ (2 : R) • X z) P = (2 : R) ^ d • P) : P.IsHomogeneous d := by
  refine isHomogeneous_of_aeval_smul_X (fun m k hmk ↦ ?_) h
  have h' : ((2 ^ m : ℕ) : R) = ((2 ^ k : ℕ) : R) := by
    push_cast
    exact hmk
  exact Nat.pow_right_injective le_rfl (Nat.cast_injective h')

end MvPolynomial
