/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Finite-dimensional polynomial quotients

Using the standard monomial basis from `MonomialOrder.IsGroebnerBasis.basisQuotient`,
`MonomialOrder.finite_quotient_iff_finite_standardMonomials` characterizes finite-dimensional
quotients over a field by finiteness of the set of standard monomials.
-/

public section

namespace MonomialOrder

/-- Over a field, the quotient by an ideal `I` is finite-dimensional if and only if `I` has
finitely many standard monomials for the monomial order `m`. -/
theorem finite_quotient_iff_finite_standardMonomials {σ k : Type*} [Field k]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) :
    Module.Finite k (MvPolynomial σ k ⧸ I) ↔ (m.standardMonomials I).Finite := by
  have basis : Module.Basis (m.standardMonomials I) k (MvPolynomial σ k ⧸ I) :=
    (m.isGroebnerBasis_self I).basisQuotient fun g _ hg ↦
      (m.leadingCoeff_ne_zero_iff.mpr hg).isUnit
  constructor
  · intro h
    exact Set.finite_coe_iff.mp (Module.Finite.finite_basis basis)
  · intro h
    have : Finite (m.standardMonomials I) := Set.finite_coe_iff.mpr h
    exact Module.Finite.of_basis basis

end MonomialOrder
