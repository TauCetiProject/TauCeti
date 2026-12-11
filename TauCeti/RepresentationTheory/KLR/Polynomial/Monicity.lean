/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.Factors
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Monicity of cyclotomic resolution parameter products

The scalar in the composite of the cyclotomic resolution maps is a power of the extra
variable times a product of parameter polynomials, with one factor for each strand whose
colour differs from the added colour. After arbitrary specialization of the coefficient
ring and the strand dots, its leading coefficient is a unit. Normalizing by this unit
makes the product monic, and its degree is the cyclotomic exponent plus the sum of the
corresponding negative Cartan entries. These statements also cover disconnected colours
and empty products, and require neither a domain nor homogeneous parameters.

The finite indexing type below can be the subtype of strands of different colour.
The values substituted for their dots are arbitrary elements of a commutative ring;
in particular they can be the variables in a multivariate polynomial ring.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, Theorem 4.15 and Remark 4.20(i).
-/

public section

namespace TauCeti.KLR.Parameters

open Polynomial

variable {I k S σ : Type*} [CommRing k] [CommRing S] [Fintype σ]
  {A : SymmetrizableDatum I} (P : Parameters A k)
  (c : I) (j : σ → {j : I // c ≠ j}) (f : k →+* S) (v : σ → S) (m : ℕ)

/-- Dividing the cyclotomic resolution parameter product by the product of its leading
units makes it monic, even after arbitrary specialization of the strand dots. -/
theorem monic_normalized_Q_prod :
    (C (∏ r, f ((P.t c (j r) (j r).property)⁻¹ : kˣ)) *
      (X ^ m * ∏ r, MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q c (j r)))).Monic := by
  have h := (monic_X_pow m).mul (monic_prod_of_monic Finset.univ
    (fun r => C (f ((P.t c (j r) (j r).property)⁻¹ : kˣ)) *
      MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q c (j r)))
    (fun r _ => P.monic_normalized_Q (j r).property f (v r)))
  simpa only [Finset.prod_mul_distrib, ← map_prod, mul_left_comm] using h

/-- Multiplication by the cyclotomic resolution parameter product is cancellative over
any commutative coefficient ring, including rings with zero divisors. -/
theorem isRegular_X_pow_mul_prod_eval₂_Q :
    IsRegular (X ^ m * ∏ r,
      MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q c (j r))) :=
  (P.monic_normalized_Q_prod c j f v m).isRegular.of_mul_right

/-- The leading coefficient of the resolution parameter product is the product of the
prescribed leading units. No cancellation among its highest terms is possible. -/
@[simp]
theorem leadingCoeff_X_pow_mul_prod_eval₂_Q :
    (X ^ m * ∏ r, MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q c (j r))).leadingCoeff =
      ∏ r, f (P.t c (j r) (j r).property) := by
  nontriviality S
  rw [leadingCoeff_monic_mul (monic_X_pow m)]
  rw [leadingCoeff_prod']
  · simp only [P.leadingCoeff_eval₂_Q (j _).property]
  · simp only [P.leadingCoeff_eval₂_Q (j _).property]
    exact (IsUnit.prod_univ_iff.mpr fun r =>
      (P.t c (j r) (j r).property).isUnit.map f).ne_zero

/-- The degree of the resolution parameter product is the cyclotomic exponent plus the
sum of the first-variable degrees of the factors. -/
@[simp]
theorem natDegree_X_pow_mul_prod_eval₂_Q [Nontrivial S] :
    (X ^ m * ∏ r, MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q c (j r))).natDegree =
      m + ∑ r, edgeDegree A c (j r) := by
  rw [(monic_X_pow m).natDegree_mul']
  · rw [natDegree_X_pow, natDegree_prod']
    · simp only [P.natDegree_eval₂_Q (j _).property]
    · simp only [P.leadingCoeff_eval₂_Q (j _).property]
      exact (IsUnit.prod_univ_iff.mpr fun r =>
        (P.t c (j r) (j r).property).isUnit.map f).ne_zero
  · have h := (P.monic_normalized_Q_prod c j f v 0).ne_zero
    simpa only [pow_zero, one_mul] using right_ne_zero_of_mul h

end TauCeti.KLR.Parameters
