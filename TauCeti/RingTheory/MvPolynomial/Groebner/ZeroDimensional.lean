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

Using `MonomialOrder.IsGroebnerBasis.basisQuotient`,
`MonomialOrder.IsGroebnerBasis.finite_quotient_iff` characterizes module-finite quotients for ideals
with a Gröbner basis whose nonzero members have unit leading coefficients.
`MonomialOrder.finite_quotient_iff_finite_standardMonomials` specializes this to all ideals over a
field.

For finitely many variables, an ideal has finitely many standard monomials exactly when, for every
variable `i`, some pure power `X i ^ n` is the leading monomial of a nonzero member
(`MonomialOrder.finite_standardMonomials_iff_forall_exists_degree_eq_single`). The pure powers of a
variable are infinitely many, so they cannot all be standard; conversely, the standard monomials
then lie in the finite box of exponents `c` with `c i < n i` for every `i`. Finiteness of the
variables is needed only for the converse: for `σ = ℕ`, the ideal of the squares of the variables
has every `X i ^ 2` as a leading monomial and infinitely many standard monomials.

## References

* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, Chapter 5, §3, Theorem 6
  (the finiteness theorem).
-/

public section

namespace MonomialOrder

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

section PurePower

variable {σ R : Type*} [CommSemiring R] {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ R)}

/-- If an ideal has finitely many standard monomials, then for every variable `i` some pure power
`X i ^ n` is the leading monomial of a nonzero member of the ideal. -/
theorem exists_degree_eq_single_of_finite_standardMonomials
    (h : (m.standardMonomials I).Finite) (i : σ) :
    ∃ n, ∃ p ∈ I, p ≠ 0 ∧ m.degree p = Finsupp.single i n := by
  -- Some pure power `X i ^ n` is not standard, so the leading monomial of a nonzero member of `I`
  -- divides it, and is itself a pure power of `X i`.
  obtain ⟨n, hn⟩ := (h.preimage (Finsupp.single_injective i).injOn).exists_notMem
  simp only [Set.mem_preimage, mem_standardMonomials_iff, not_forall, not_not] at hn
  obtain ⟨p, hp, hp0, hle⟩ := hn
  exact ⟨_, p, hp, hp0, Finsupp.support_subset_singleton.mp
    ((Finsupp.support_mono hle).trans Finsupp.support_single_subset)⟩

/-- **Pure powers as leading monomials.** For finitely many variables, an ideal has finitely many
standard monomials if and only if, for every variable `i`, some pure power `X i ^ n` is the
leading monomial of a nonzero member of the ideal. -/
theorem finite_standardMonomials_iff_forall_exists_degree_eq_single [Finite σ] :
    (m.standardMonomials I).Finite ↔
      ∀ i, ∃ n, ∃ p ∈ I, p ≠ 0 ∧ m.degree p = Finsupp.single i n := by
  refine ⟨exists_degree_eq_single_of_finite_standardMonomials, fun h ↦ ?_⟩
  choose n p hp hp0 hpn using h
  -- A standard exponent `c` has `c i < n i` for every `i`, since otherwise the leading monomial
  -- `X i ^ n i` of `p i` divides it.
  have hbox : {c : σ →₀ ℕ | ∀ i, c i < n i}.Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ (Finsupp.boundedEquivPiFin n).symm)
  refine hbox.subset fun c hc i ↦ ?_
  by_contra! hi
  exact mem_standardMonomials_iff.mp hc (p i) (hp i) (hp0 i)
    ((hpn i).trans_le (Finsupp.single_le_iff.mpr hi))

end PurePower

end MonomialOrder
