/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import TauCeti.Data.Finsupp.Order
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Finite-dimensional polynomial quotients

Using `MonomialOrder.IsGroebnerBasis.basisQuotient`,
`MonomialOrder.IsGroebnerBasis.finite_quotient_iff` characterizes module-finite quotients for ideals
with a Gröbner basis whose nonzero members have unit leading coefficients.
`MonomialOrder.finite_quotient_iff_finite_standardMonomials` specializes this to all ideals over a
field, and `MonomialOrder.finrank_quotient_eq_nat_card_standardMonomials` gives the dimension of
the quotient as the number of standard monomials.

For finitely many variables, an ideal has finitely many standard monomials exactly when, for every
variable, some pure power of it is the leading monomial of a nonzero member of the ideal
(`MonomialOrder.finite_standardMonomials_iff_forall_exists_degree_eq_single`).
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

/-- Over a field, the standard monomials of an ideal form a basis of the quotient, for any
monomial order: the dimension of the quotient is the number of standard monomials. -/
theorem finrank_quotient_eq_nat_card_standardMonomials {σ k : Type*} [Field k]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) :
    Module.finrank k (MvPolynomial σ k ⧸ I) = Nat.card (m.standardMonomials I) :=
  Module.finrank_eq_nat_card_basis
    ((m.isGroebnerBasis_self I).basisQuotient fun _ _ hg => (m.isUnit_leadingCoeff).2 hg)

/-- For finitely many variables, an ideal has finitely many standard monomials exactly when for
every variable some pure power of it is the leading monomial of a nonzero member of the ideal. -/
theorem finite_standardMonomials_iff_forall_exists_degree_eq_single {σ R : Type*} [CommSemiring R]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ R)) [Finite σ] :
    (m.standardMonomials I).Finite ↔
      ∀ i, ∃ n : ℕ, ∃ p ∈ I, p ≠ 0 ∧ m.degree p = Finsupp.single i n := by
  constructor
  · intro h i
    -- Some pure power of `X i` is not standard: the pure powers are pairwise distinct.
    obtain ⟨n, hn⟩ : ∃ n : ℕ, Finsupp.single i n ∉ m.standardMonomials I := by
      by_contra hcon
      push Not at hcon
      exact (Set.infinite_range_of_injective fun a b hab => by
        have := congrArg (fun f : σ →₀ ℕ => f i) hab
        simpa using this) (h.subset (Set.range_subset_iff.2 hcon))
    -- It is divisible by the leading monomial of a nonzero member of the ideal, which is a
    -- smaller pure power.
    rw [MonomialOrder.mem_standardMonomials_iff] at hn
    push Not at hn
    obtain ⟨p, hp, hp0, hle⟩ := hn
    obtain ⟨k, -, hk⟩ := Finsupp.le_single_iff.1 hle
    exact ⟨k, p, hp, hp0, hk⟩
  · -- A standard monomial is below every one of these pure powers, so it lies in a finite box.
    intro h
    classical
    have : Fintype σ := Fintype.ofFinite σ
    choose n p hp hp0 hd using h
    refine Finsupp.finite_of_degree_le (∑ i, n i) |>.subset ?_
    intro c hc
    have hci : ∀ i, c i < n i := fun i => Nat.lt_of_not_ge fun hle =>
      MonomialOrder.mem_standardMonomials_iff.1 hc (p i) (hp i) (hp0 i)
        (by rw [hd i]; exact (Finsupp.single_mono hle).trans (Finsupp.single_le_iff.2 le_rfl))
    rw [Set.mem_ofPred_eq]
    calc c.degree = ∑ i, c i := Finsupp.degree_eq_sum c
      _ ≤ ∑ i, n i := Finset.sum_le_sum fun i _ => (hci i).le

end MonomialOrder
