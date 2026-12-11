/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.Factors

/-!
# Monicity of cyclotomic resolution parameter products

The scalar in the composite of the cyclotomic resolution maps is a power of the extra
variable times a product of parameter polynomials, with one factor for each strand whose
colour differs from the added colour. After arbitrary specialization of the coefficient
ring and the strand dots, its leading coefficient is a unit. Normalizing by this unit
makes the product monic. Over a nontrivial target ring, its natural degree is the cyclotomic
exponent plus the sum of the corresponding negative Cartan entries. These statements also
cover disconnected colours
and empty products, and require neither a domain nor homogeneous parameters.

The finite subset below can index strands of different colour. The monic prefix can be
the cyclotomic power, or any monic polynomial needed in an integrality argument.
The values substituted for their dots are arbitrary elements of a commutative ring;
in particular they can be the variables in a multivariate polynomial ring.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, Theorem 4.15 and Remark 4.20(i).
-/

public section

namespace TauCeti.KLR.Parameters

open Polynomial

variable {I k S σ : Type*} [CommRing k] [CommRing S]
  {A : SymmetrizableDatum I} (P : Parameters A k)
  (s : Finset σ) (a b : σ → I) (hne : ∀ r ∈ s, a r ≠ b r)
  (f : k →+* S) (v : σ → S)

include hne

/-- Dividing a finite parameter product with a monic prefix by its leading units makes
it monic, even after arbitrary specialization of the strand dots. -/
theorem monic_normalized_mul_prod_eval₂_Q {p : S[X]} (hp : p.Monic) :
    (C (∏ r ∈ s.attach, f ((P.t (a r) (b r) (hne r r.property))⁻¹ : kˣ)) *
      (p * ∏ r ∈ s, MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q (a r) (b r)))).Monic := by
  classical
  have h := hp.mul (monic_prod_of_monic s.attach
    (fun r => C (f ((P.t (a r) (b r) (hne r r.property))⁻¹ : kˣ)) *
      MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q (a r) (b r)))
    (fun r _ => P.monic_normalized_Q (hne r r.property) f (v r)))
  simp only [Finset.prod_mul_distrib, ← map_prod] at h
  rw [Finset.prod_attach s (fun r =>
    MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q (a r) (b r)))] at h
  simpa only [← map_prod, mul_left_comm] using h

/-- Multiplication by a finite parameter product with a monic prefix is cancellative,
including over coefficient rings with zero divisors. -/
theorem isRegular_mul_prod_eval₂_Q {p : S[X]} (hp : p.Monic) :
    IsRegular (p * ∏ r ∈ s,
      MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q (a r) (b r))) :=
  (P.monic_normalized_mul_prod_eval₂_Q s a b hne f v hp).isRegular.of_mul_right

private theorem prod_leadingCoeff_eval₂_Q_ne_zero [Nontrivial S] :
    (∏ r ∈ s, (MvPolynomial.eval₂ (C.comp f) ![X, C (v r)]
      (P.Q (a r) (b r))).leadingCoeff) ≠ 0 := by
  classical
  apply IsUnit.ne_zero
  exact IsUnit.prod_iff.mpr fun r hr => by
    rw [P.leadingCoeff_eval₂_Q (hne r hr)]
    exact (P.t (a r) (b r) (hne r hr)).isUnit.map f

/-- A finite parameter product has leading coefficient equal to the product of the
prescribed leading units. -/
@[simp]
theorem leadingCoeff_prod_eval₂_Q :
    (∏ r ∈ s, MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q (a r) (b r))).leadingCoeff =
      ∏ r ∈ s.attach, f (P.t (a r) (b r) (hne r r.property)) := by
  classical
  nontriviality S
  rw [leadingCoeff_prod' _ _ (P.prod_leadingCoeff_eval₂_Q_ne_zero s a b hne f v)]
  rw [← Finset.prod_attach s (fun r =>
    (MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q (a r) (b r))).leadingCoeff)]
  exact Finset.prod_congr rfl fun r _ => P.leadingCoeff_eval₂_Q (hne r r.property) f (v r)

/-- A monic prefix does not change the leading coefficient of a finite parameter product. -/
theorem leadingCoeff_mul_prod_eval₂_Q {p : S[X]} (hp : p.Monic) :
    (p * ∏ r ∈ s, MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q (a r) (b r))).leadingCoeff =
      ∏ r ∈ s.attach, f (P.t (a r) (b r) (hne r r.property)) := by
  rw [leadingCoeff_monic_mul hp, P.leadingCoeff_prod_eval₂_Q s a b hne f v]

/-- Over a nontrivial target ring, the natural degree of a finite parameter product is
the sum of the first-variable degrees of its factors. -/
@[simp]
theorem natDegree_prod_eval₂_Q [Nontrivial S] :
    (∏ r ∈ s, MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q (a r) (b r))).natDegree =
      ∑ r ∈ s, edgeDegree A (a r) (b r) := by
  rw [natDegree_prod' _ _ (P.prod_leadingCoeff_eval₂_Q_ne_zero s a b hne f v)]
  simp only [P.natDegree_eval₂_Q]

/-- Over a nontrivial target ring, a monic prefix adds its natural degree to the sum of
the first-variable degrees of the parameter factors. -/
theorem natDegree_mul_prod_eval₂_Q [Nontrivial S] {p : S[X]} (hp : p.Monic) :
    (p * ∏ r ∈ s, MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q (a r) (b r))).natDegree =
      p.natDegree + ∑ r ∈ s, edgeDegree A (a r) (b r) := by
  have hprod := P.prod_leadingCoeff_eval₂_Q_ne_zero s a b hne f v
  have hneprod := leadingCoeff_ne_zero.mp ((leadingCoeff_prod' _ _ hprod).trans_ne hprod)
  rw [hp.natDegree_mul' hneprod, P.natDegree_prod_eval₂_Q s a b hne f v]

/-- The leading coefficient of the cyclotomic resolution parameter product is the product
of the prescribed leading units. -/
@[simp↓]
theorem leadingCoeff_X_pow_mul_prod_eval₂_Q (m : ℕ) :
    (X ^ m * ∏ r ∈ s, MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q (a r) (b r))).leadingCoeff =
      ∏ r ∈ s.attach, f (P.t (a r) (b r) (hne r r.property)) :=
  P.leadingCoeff_mul_prod_eval₂_Q s a b hne f v (monic_X_pow m)

/-- Over a nontrivial target ring, the natural degree of the resolution parameter product
is the cyclotomic exponent plus the sum of the first-variable degrees of the factors. -/
@[simp↓]
theorem natDegree_X_pow_mul_prod_eval₂_Q [Nontrivial S] (m : ℕ) :
    (X ^ m * ∏ r ∈ s, MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q (a r) (b r))).natDegree =
      m + ∑ r ∈ s, edgeDegree A (a r) (b r) := by
  rw [P.natDegree_mul_prod_eval₂_Q s a b hne f v (monic_X_pow m), natDegree_X_pow]

end TauCeti.KLR.Parameters
