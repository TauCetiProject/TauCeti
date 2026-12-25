/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Initial.Ideal
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.RingTheory.MvPolynomial.Initial.Degeneration

/-!
# The quotient by the weight-initial ideal

For weights `w : σ → ℕ`, an ideal `I` of `MvPolynomial σ R` and its weight-initial ideal
`I.weightInitialIdeal w` have the same standard monomials for every monomial order that compares
weights first (`MonomialOrder.standardMonomials_weightInitialIdeal`). Over a field the standard
monomials of an ideal are a basis of its quotient, so passing to the weight-initial ideal does not
change the dimension of the quotient (`Ideal.finrank_quotient_weightInitialIdeal`), nor whether it
is finite (`Ideal.finite_quotient_weightInitialIdeal_iff`).

This is the numerical side of the flat degeneration `Ideal.weightReesIdeal` of `I` to its
weight-initial ideal: the two quotients are the fibres of a flat family over the affine line. The
quotients need not be finite-dimensional, the number of variables is arbitrary, and the weights may
vanish.

## Main results

* `MonomialOrder.standardMonomials_weightInitialIdeal`: `I` and its weight-initial ideal have the
  same standard monomials for the weight-refined order.
* `Ideal.nonempty_quotient_weightInitialIdeal_linearEquiv`: over a field, the two quotients are
  isomorphic vector spaces.
* `Ideal.finite_quotient_weightInitialIdeal_iff`, `Ideal.finrank_quotient_weightInitialIdeal`: they
  are finite-dimensional together, and have the same dimension.

## References

* B. Sturmfels, *Gröbner Bases and Convex Polytopes*, University Lecture Series 8, AMS, 1996,
  Chapter 1.
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, GTM 150, §15.8.
-/

public section

open MvPolynomial

namespace MonomialOrder

/-- An ideal and its weight-initial ideal have the same standard monomials for a monomial order
that compares weights first. -/
@[simp]
theorem standardMonomials_weightInitialIdeal {σ R : Type*} [CommSemiring R] (m : MonomialOrder σ)
    (w : σ → ℕ) (I : Ideal (MvPolynomial σ R)) :
    (m.weightRefinement w).standardMonomials (I.weightInitialIdeal w) =
      (m.weightRefinement w).standardMonomials I := by
  -- A polynomial and its initial form have the same leading monomial in the refined order.
  have hdeg (p : MvPolynomial σ R) :
      (m.weightRefinement w).degree (weightInitialForm w p) = (m.weightRefinement w).degree p := by
    rw [weightInitialForm_def, ← m.weight_degree_weightRefinement w p,
      degree_weightedHomogeneousComponent_weight_degree]
  ext c
  simp only [mem_standardMonomials_iff]
  refine ⟨fun hc p hp hp0 hpc ↦ ?_, fun hc q hq hq0 hqc ↦ ?_⟩
  · exact hc _ (Ideal.weightInitialForm_mem_weightInitialIdeal w hp)
      ((weightInitialForm_eq_zero_iff w p).not.mpr hp0) (hdeg p ▸ hpc)
  · -- The initial form of `q` is the initial form of a member `p` of `I`.
    have hq' : weightInitialForm w q ∈ I.weightInitialIdeal w := by
      rw [← Ideal.weightInitialIdeal_weightInitialIdeal I w]
      exact Ideal.weightInitialForm_mem_weightInitialIdeal w hq
    have hq0' : weightInitialForm w q ≠ 0 := (weightInitialForm_eq_zero_iff w q).not.mpr hq0
    obtain ⟨p, hpI, hp, hpq⟩ := (Ideal.mem_weightInitialIdeal_iff_of_isWeightedHomogeneous
      (isWeightedHomogeneous_weightInitialForm w q)).mp hq'
    have hpw : p.weightedTotalDegree w = q.weightedTotalDegree w := by
      refine (TauCeti.MvPolynomial.mem_weightFiltration_iff_weightedTotalDegree_le.mp hp).antisymm
        (not_lt.mp fun hlt ↦ hq0' ?_)
      rw [← hpq, weightedHomogeneousComponent_eq_zero _ _ hlt]
    rw [← hpw, ← weightInitialForm_def] at hpq
    refine hc p hpI (fun h ↦ hq0' (by rw [← hpq, h, weightInitialForm_zero])) ?_
    rwa [← hdeg p, hpq, hdeg q]

end MonomialOrder

namespace Ideal

variable {σ k : Type*} [Field k]

/-- Over a field, the quotient by an ideal and the quotient by its weight-initial ideal are
isomorphic vector spaces: both have the common standard monomials as a basis. The isomorphism is
not canonical, and it need not be multiplicative. -/
theorem nonempty_quotient_weightInitialIdeal_linearEquiv (I : Ideal (MvPolynomial σ k))
    (w : σ → ℕ) :
    Nonempty ((MvPolynomial σ k ⧸ I.weightInitialIdeal w) ≃ₗ[k] (MvPolynomial σ k ⧸ I)) := by
  obtain ⟨_, _⟩ := exists_wellFoundedGT σ
  let m : MonomialOrder σ := MonomialOrder.lex.weightRefinement w
  let b (J : Ideal (MvPolynomial σ k)) :
      Module.Basis (m.standardMonomials J) k (MvPolynomial σ k ⧸ J) :=
    (m.isGroebnerBasis_self J).basisQuotient fun _ _ ↦ m.isUnit_leadingCoeff.mpr
  exact ⟨(b _).equiv (b I) (Equiv.subtypeEquivProp
    (congrArg (fun S c ↦ c ∈ S) (MonomialOrder.lex.standardMonomials_weightInitialIdeal w I)))⟩

/-- Over a field, the quotient by the weight-initial ideal of `I` is finite-dimensional exactly
when the quotient by `I` is. -/
@[simp]
theorem finite_quotient_weightInitialIdeal_iff {I : Ideal (MvPolynomial σ k)} {w : σ → ℕ} :
    Module.Finite k (MvPolynomial σ k ⧸ I.weightInitialIdeal w) ↔
      Module.Finite k (MvPolynomial σ k ⧸ I) :=
  Module.Finite.equiv_iff (I.nonempty_quotient_weightInitialIdeal_linearEquiv w).some

/-- Over a field, passing from an ideal to its weight-initial ideal does not change the dimension
of the quotient. -/
@[simp]
theorem finrank_quotient_weightInitialIdeal (I : Ideal (MvPolynomial σ k)) (w : σ → ℕ) :
    Module.finrank k (MvPolynomial σ k ⧸ I.weightInitialIdeal w) =
      Module.finrank k (MvPolynomial σ k ⧸ I) :=
  (I.nonempty_quotient_weightInitialIdeal_linearEquiv w).some.finrank_eq

end Ideal
