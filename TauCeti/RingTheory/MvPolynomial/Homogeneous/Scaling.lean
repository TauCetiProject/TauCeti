/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneity from scaling the variables

Substituting `c X` for the variables `X` multiplies the coefficient of a monomial `m` by
`c ^ deg m` (`MvPolynomial.coeff_aeval_smul_X`). So a polynomial over a domain with
`P(c X) = c ^ d P(X)` for one `c` whose powers are pairwise distinct is homogeneous of degree `d`
(`MvPolynomial.isHomogeneous_of_aeval_smul_X`); in characteristic zero `c = 2` will do
(`MvPolynomial.isHomogeneous_of_aeval_two_smul_X`). Mathlib's
`MvPolynomial.IsHomogeneous.aeval_smul` is the converse.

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
theorem coeff_aeval_smul_X (c : R) (P : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (aeval (fun z ↦ c • X z) P).coeff m = c ^ m.degree * P.coeff m := by
  have hk (k : ℕ) : aeval (fun z ↦ c • X z) (homogeneousComponent k P) =
      c ^ k • homogeneousComponent k P := by
    have h := (homogeneousComponent_isHomogeneous k P).aeval_smul c (X : σ → MvPolynomial σ R)
    rwa [aeval_X_left_apply] at h
  conv_lhs => rw [← sum_homogeneousComponent P]
  have hx (x : ℕ) : (c ^ x • homogeneousComponent x P).coeff m =
      if m.degree = x then c ^ x * P.coeff m else 0 := by
    simp [coeff_homogeneousComponent]
  simp only [map_sum, hk, MvPolynomial.coeff_sum, hx, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · have h' : P.totalDegree < m.degree := by omega
    rw [coeff_eq_zero_of_totalDegree_lt h', mul_zero]

/-- A polynomial over a domain with `P(c X) = c ^ d P(X)`, for a `c` whose powers are pairwise
distinct, is homogeneous of degree `d`. -/
theorem isHomogeneous_of_aeval_smul_X [IsDomain R] {c : R}
    (hc : Function.Injective (c ^ · : ℕ → R)) {P : MvPolynomial σ R} {d : ℕ}
    (h : aeval (fun z ↦ c • X z) P = c ^ d • P) : P.IsHomogeneous d := by
  intro m hm
  have h2 := congrArg (fun Q : MvPolynomial σ R ↦ Q.coeff m) h
  simp only [coeff_aeval_smul_X, AddMonoidAlgebra.coeff_smul] at h2
  rw [Finsupp.degree_eq_weight_one (R := ℕ)] at h2
  exact hc (mul_right_cancel₀ hm h2)

/-- A polynomial over a domain of characteristic zero with `P(2 X) = 2 ^ d P(X)` is homogeneous of
degree `d`. -/
theorem isHomogeneous_of_aeval_two_smul_X [IsDomain R] [CharZero R] {P : MvPolynomial σ R}
    {d : ℕ} (h : aeval (fun z ↦ (2 : R) • X z) P = (2 : R) ^ d • P) : P.IsHomogeneous d := by
  refine isHomogeneous_of_aeval_smul_X (fun m k hmk ↦ ?_) h
  have h' : ((2 ^ m : ℕ) : R) = ((2 ^ k : ℕ) : R) := by
    push_cast
    exact hmk
  exact Nat.pow_right_injective le_rfl (Nat.cast_injective h')

end MvPolynomial
