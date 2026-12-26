/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Algebra.Polynomial.BigOperators

/-!
# Top coefficients along polynomial curves

Substituting polynomials of degree at most `d` into a polynomial of total degree at most
`k` gives a polynomial of degree at most `k * d`. For positive `d` the coefficient at this
bound depends only on the degree-`k` homogeneous component and the degree-`d` coefficients
of the coordinates. In particular it is constant in a family with fixed leading vector.

This generalizes the affine-line argument of
`MvPolynomial.coeff_eval₂_C_add_C_mul_X_of_totalDegree_le`.
-/

public section

namespace MvPolynomial

variable {σ R S : Type*} [CommSemiring R] [CommSemiring S] {k d : ℕ}

/-- Degree bound for substitution of univariate polynomials after a coefficient map. -/
theorem natDegree_eval₂Hom_C_comp_le (p : MvPolynomial σ R) (φ : R →+* S)
    (g : σ → Polynomial S) (hg : ∀ i, (g i).natDegree ≤ d) :
    (eval₂Hom (Polynomial.C.comp φ) g p).natDegree ≤ p.totalDegree * d := by
  simpa only [aeval_def, Polynomial.algebraMap_eq, eval₂_map, coe_eval₂Hom] using
    aeval_natDegree_le (map φ p)
      (by classical exact Finset.sup_mono (support_map_subset φ p)) g hg

/-- The coefficient at the product of the degree bounds is the top homogeneous component
evaluated at the prescribed coefficients, even if some coordinates have smaller degree. -/
theorem coeff_eval₂Hom_C_comp_of_totalDegree_le (p : MvPolynomial σ R) (φ : R →+* S)
    (g : σ → Polynomial S) (hg : ∀ i, (g i).natDegree ≤ d) (hd : 0 < d)
    (hp : p.totalDegree ≤ k) :
    (eval₂Hom (Polynomial.C.comp φ) g p).coeff (k * d) =
      eval₂ φ (fun i ↦ (g i).coeff d) (homogeneousComponent k p) := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, Polynomial.finsetSum_coeff]
  rw [homogeneousComponent_apply, eval₂_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  split
  next he =>
    rw [eval₂Hom_monomial, RingHom.comp_apply, Polynomial.coeff_C_mul, eval₂_monomial, ← he]
    congr 1
    rw [Finsupp.degree_apply, Finset.sum_mul, Finsupp.prod,
      Polynomial.coeff_prod_sum_eq_of_natDegree_le]
    · exact Finset.prod_congr rfl fun i _ ↦ Polynomial.coeff_pow_of_natDegree_le (hg i)
    · exact fun i _ ↦ Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hg i))
  next he =>
    have hlt := lt_of_le_of_ne ((le_totalDegree hm).trans hp) he
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (((monomial m (p.coeff m)).natDegree_eval₂Hom_C_comp_le φ g hg).trans_lt
        (Nat.mul_lt_mul_of_pos_right ((totalDegree_monomial_le _ _).trans_lt hlt) hd))

end MvPolynomial
