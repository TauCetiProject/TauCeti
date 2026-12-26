/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
public import TauCeti.RingTheory.Trace.MultiplicationTable

/-!
# Multiplication tables from standard monomials

Given an enumeration of the standard monomials, the normal forms of the unit and of
pairwise products determine the multiplication table of the quotient. By
`MonomialOrder.IsGroebnerBasis.basisQuotient_repr_mk`, the same normal form operation
supplies coordinates for arbitrary polynomial tests.

See S. Basu, R. Pollack, M.-F. Roy,
[*Algorithms in Real Algebraic Geometry*](https://doi.org/10.1007/3-540-33099-2),
2nd ed., Algorithms 12.4–12.5.
-/

public section

open MvPolynomial TauCeti

namespace MonomialOrder.IsGroebnerBasis

variable {ι K : Type*} [CommRing K] {m : MonomialOrder ι}
  {I : Ideal (MvPolynomial ι K)} {G : Set (MvPolynomial ι K)} {n : ℕ}
  (h : m.IsGroebnerBasis G I) (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
  (d : Fin n ≃ m.standardMonomials I)

/-- The table obtained by reducing the unit and the products of the enumerated monomials. -/
noncomputable def multiplicationTable : MultiplicationTable K n where
  unit k := (h.normalForm hG 1).coeff (d k)
  product i j k := (h.normalForm hG (monomial ((d i).val + (d j).val) 1)).coeff (d k)

@[simp]
theorem multiplicationTable_unit (k : Fin n) :
    (h.multiplicationTable hG d).unit k = (h.normalForm hG 1).coeff (d k) := (rfl)

@[simp]
theorem multiplicationTable_product (i j k : Fin n) :
    (h.multiplicationTable hG d).product i j k =
      (h.normalForm hG (monomial ((d i).val + (d j).val) 1)).coeff (d k) := (rfl)

/-- The normal form table represents the standard monomial basis in the chosen order. -/
theorem multiplicationTable_represents :
    (h.multiplicationTable hG d).Represents ((h.basisQuotient hG).reindex d.symm) := by
  rw [MultiplicationTable.represents_iff]
  constructor
  · intro k
    simpa only [multiplicationTable_unit, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
      map_one] using (h.basisQuotient_repr_mk hG 1 (d k)).symm
  · intro i j k
    simp only [multiplicationTable_product, Module.Basis.repr_reindex_apply,
      Module.Basis.reindex_apply, Equiv.symm_symm, basisQuotient_apply, ← map_mul,
      monomial_mul_monomial, one_mul, basisQuotient_repr_mk]

end MonomialOrder.IsGroebnerBasis
