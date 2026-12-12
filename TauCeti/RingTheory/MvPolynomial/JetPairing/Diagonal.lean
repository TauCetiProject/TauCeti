/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import TauCeti.RingTheory.MvPolynomial.Basic

/-!
# Monomial-diagonal pairings

A choice of weight for each monomial defines a symmetric bilinear form on multivariate
polynomials. Its value is the sum of the weighted products of matching coefficients.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- The bilinear pairing in which the monomials are orthogonal with diagonal weights `w`. -/
noncomputable def monomialDiagonalPairing (w : (σ →₀ ℕ) → R) :
    LinearMap.BilinForm R (MvPolynomial σ R) :=
  (basisMonomials σ R).constr R fun d ↦ w d • lcoeff R d

/-- Evaluate the monomial-diagonal pairing by summing the weighted coefficient products. -/
theorem monomialDiagonalPairing_apply (w : (σ →₀ ℕ) → R) (P Q : MvPolynomial σ R) :
    monomialDiagonalPairing w P Q = P.coeff.sum fun d c ↦ c * (w d * Q.coeff d) := by
  have hrepr : (basisMonomials σ R).repr P = P.coeff :=
    Finsupp.ext fun d ↦ basisMonomials_repr_apply P d
  rw [monomialDiagonalPairing, Module.Basis.constr_apply, hrepr]
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, lcoeff_apply]

/-- A monomial in the first argument tests the weighted coefficient at its exponent. -/
@[simp]
theorem monomialDiagonalPairing_monomial_left (w : (σ →₀ ℕ) → R) (a : σ →₀ ℕ) (c : R)
    (P : MvPolynomial σ R) : monomialDiagonalPairing w (monomial a c) P =
      c * (w a * P.coeff a) := by
  rw [monomialDiagonalPairing_apply, sum_monomial_eq (zero_mul _)]

/-- Flipping the monomial-diagonal pairing leaves it unchanged. -/
@[simp]
theorem monomialDiagonalPairing_flip (w : (σ →₀ ℕ) → R) :
    (monomialDiagonalPairing w).flip = monomialDiagonalPairing w := by
  classical
  apply LinearMap.BilinForm.ext_basis (basisMonomials σ R)
  intro b d
  simp only [LinearMap.BilinForm.flip_apply, coe_basisMonomials,
    monomialDiagonalPairing_monomial_left, one_mul, coeff_monomial]
  by_cases h : b = d <;> simp [h, eq_comm]

/-- The monomial-diagonal pairing is a symmetric bilinear form. -/
@[simp]
theorem monomialDiagonalPairing_isSymm (w : (σ →₀ ℕ) → R) :
    (monomialDiagonalPairing w).IsSymm :=
  LinearMap.BilinForm.isSymm_iff_flip.mpr (monomialDiagonalPairing_flip w)

/-- The monomial-diagonal pairing is symmetric on arbitrary polynomials. -/
theorem monomialDiagonalPairing_comm (w : (σ →₀ ℕ) → R) (P Q : MvPolynomial σ R) :
    monomialDiagonalPairing w P Q = monomialDiagonalPairing w Q P :=
  (monomialDiagonalPairing_isSymm w).eq P Q

/-- A monomial in the second argument tests the weighted coefficient at its exponent. -/
@[simp]
theorem monomialDiagonalPairing_monomial_right (w : (σ →₀ ℕ) → R) (P : MvPolynomial σ R)
    (a : σ →₀ ℕ) (c : R) : monomialDiagonalPairing w P (monomial a c) =
      c * (w a * P.coeff a) := by
  rw [monomialDiagonalPairing_comm w P, monomialDiagonalPairing_monomial_left]

end MvPolynomial
