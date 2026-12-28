/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import Mathlib.RingTheory.Finiteness.Cardinality
import TauCeti.Data.Finsupp.Interval

/-!
# Finite-dimensional polynomial quotients

Over a commutative semiring, finitely many standard monomials force a pure power of each
variable to occur as a leading monomial. For finitely many variables the converse holds too.
These are `MonomialOrder.exists_degree_eq_single_of_finite_standardMonomials` and
`MonomialOrder.finite_standardMonomials_of_forall_exists_degree_eq_single`, combined in
`MonomialOrder.finite_standardMonomials_iff_forall_exists_degree_eq_single`. The exponent
may be zero, as for the unit ideal over a nontrivial semiring. Finiteness of the variables is
needed only for the converse: for `σ = ℕ` over a nontrivial semiring, the ideal of the squares of
the variables has every `X i ^ 2` as a leading monomial and infinitely many standard monomials.

Using `MonomialOrder.IsGroebnerBasis.basisQuotient`,
`MonomialOrder.IsGroebnerBasis.finite_quotient_iff` characterizes module-finite quotients for ideals
with a Gröbner basis whose nonzero members have unit leading coefficients.
`MonomialOrder.finite_quotient_iff_finite_standardMonomials` specializes this to all ideals over a
field.

## References

* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, Chapter 5, §3, Theorem 6
  (the finiteness theorem over a field).
-/

public section

namespace MonomialOrder

section CommSemiring

variable {σ R : Type*} [CommSemiring R] (m : MonomialOrder σ)

variable {I : Ideal (MvPolynomial σ R)}

/-- If there are only finitely many standard monomials, some power of each variable is the
leading monomial of a nonzero member of the ideal, even for infinitely many variables. -/
theorem exists_degree_eq_single_of_finite_standardMonomials
    (h : (m.standardMonomials I).Finite) (i : σ) :
    ∃ n : ℕ, ∃ p ∈ I, p ≠ 0 ∧ m.degree p = Finsupp.single i n := by
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
    (Set.infinite_range_of_injective (Finsupp.single_injective i)).exists_notMem_finite h
  rw [mem_standardMonomials_iff] at hn
  push Not at hn
  obtain ⟨p, hp, hp₀, hle⟩ := hn
  exact ⟨m.degree p i, p, hp, hp₀, Finsupp.support_subset_singleton.mp
    ((Finsupp.support_mono hle).trans Finsupp.support_single_subset)⟩

/-- In finitely many variables, the standard monomials form a finite set if some power of
each variable is the leading monomial of a nonzero member of the ideal. -/
theorem finite_standardMonomials_of_forall_exists_degree_eq_single [Finite σ]
    (h : ∀ i : σ, ∃ n : ℕ, ∃ p ∈ I, p ≠ 0 ∧ m.degree p = Finsupp.single i n) :
    (m.standardMonomials I).Finite := by
  choose n p hp hp₀ hd using h
  refine Set.Finite.subset (s := {c : σ →₀ ℕ | ∀ i, c i < n i}) ?_ fun c hc i ↦ ?_
  · exact Set.finite_coe_iff.mp (Finite.of_equiv _ (Finsupp.boundedEquivPiFin n).symm)
  have hi := mem_standardMonomials_iff.mp hc _ (hp i) (hp₀ i)
  rwa [hd, Finsupp.single_le_iff, not_le] at hi

/-- **Pure powers as leading monomials.** For finitely many variables, an ideal has finitely many
standard monomials if and only if, for every variable `i`, some pure power `X i ^ n` is the
leading monomial of a nonzero member of the ideal. -/
theorem finite_standardMonomials_iff_forall_exists_degree_eq_single [Finite σ] :
    (m.standardMonomials I).Finite ↔
      ∀ i, ∃ n, ∃ p ∈ I, p ≠ 0 ∧ m.degree p = Finsupp.single i n :=
  ⟨m.exists_degree_eq_single_of_finite_standardMonomials,
    m.finite_standardMonomials_of_forall_exists_degree_eq_single⟩

end CommSemiring

/-- If `G` is a Gröbner basis of `I` and every nonzero member of `G` has unit leading
coefficient, the quotient by `I` is module-finite if and only if `I` has finitely many
standard monomials for `m`. -/
theorem IsGroebnerBasis.finite_quotient_iff {σ R : Type*} [CommRing R] [Nontrivial R]
    {m : MonomialOrder σ} {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}
    (h : m.IsGroebnerBasis G I) (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) :
    Module.Finite R (MvPolynomial σ R ⧸ I) ↔ (m.standardMonomials I).Finite := by
  have basis : Module.Basis (m.standardMonomials I) R (MvPolynomial σ R ⧸ I) :=
    h.basisQuotient hG
  constructor
  · intro hfin
    exact Set.finite_coe_iff.mp (Module.Finite.finite_basis basis)
  · intro hfin
    have : Finite (m.standardMonomials I) := Set.finite_coe_iff.mpr hfin
    exact Module.Finite.of_basis basis

/-- Over a field, the quotient by an ideal `I` is finite-dimensional if and only if `I` has
finitely many standard monomials for the monomial order `m`. -/
theorem finite_quotient_iff_finite_standardMonomials {σ k : Type*} [Field k]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) :
    Module.Finite k (MvPolynomial σ k ⧸ I) ↔ (m.standardMonomials I).Finite :=
  (m.isGroebnerBasis_self I).finite_quotient_iff fun _ _ ↦ m.isUnit_leadingCoeff.2

end MonomialOrder
