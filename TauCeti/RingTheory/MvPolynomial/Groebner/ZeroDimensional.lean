/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Finiteness.Cardinality
import TauCeti.Data.Finsupp.Interval
import TauCeti.Data.Finsupp.Order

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

For a Gröbner basis `G` of `I` the pure powers can be read off from the leading monomials of `G`
(`MonomialOrder.IsGroebnerBasis.finite_standardMonomials_iff`). A leading monomial `1` leaves no
standard monomials (`MonomialOrder.standardMonomials_eq_empty_of_degree_eq_zero`); otherwise the
exponents are positive
(`MonomialOrder.IsGroebnerBasis.finite_standardMonomials_iff_of_degree_ne_zero`). When `X i ^ d i`
is a leading monomial of `G` for every `i`, the standard monomials are the exponents in the box
`c i < d i` divisible by no leading monomial of `G`
(`MonomialOrder.IsGroebnerBasis.standardMonomials_eq_setOf_lt`). A variable no pure power of which
is a leading monomial of `G` has all its pure powers standard
(`MonomialOrder.IsGroebnerBasis.forall_single_mem_standardMonomials_iff`).

Using `MonomialOrder.IsGroebnerBasis.basisQuotient`,
`MonomialOrder.IsGroebnerBasis.finite_quotient_iff` characterizes module-finite quotients for ideals
with a Gröbner basis whose nonzero members have unit leading coefficients, and
`MonomialOrder.IsGroebnerBasis.finrank_quotient` computes their rank as the number of standard
monomials.
`MonomialOrder.finite_quotient_iff_finite_standardMonomials` specializes this to all ideals over a
field.

## References

* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, Chapter 5, §3, Theorem 6
  (the finiteness theorem over a field).
* S. Basu, R. Pollack, M.-F. Roy,
  [*Algorithms in Real Algebraic Geometry*](https://doi.org/10.1007/3-540-33099-2),
  2nd ed., Springer, 2006. Propositions 12.5 and 12.7, pp. 450–451, for the finiteness
  criterion in terms of the leading monomials of a Gröbner basis.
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
  exact ⟨m.degree p i, p, hp, hp₀, Finsupp.eq_single_of_le_single hle⟩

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

variable {m} {G : Set (MvPolynomial σ R)}

/-- **Pure powers among the leading monomials of a Gröbner basis.** For a Gröbner basis `G` of `I`
in finitely many variables, `I` has finitely many standard monomials if and only if, for every
variable `i`, some pure power `X i ^ n` is the leading monomial of a nonzero member of `G`. -/
theorem IsGroebnerBasis.finite_standardMonomials_iff [Finite σ] (h : m.IsGroebnerBasis G I) :
    (m.standardMonomials I).Finite ↔
      ∀ i, ∃ n, ∃ g ∈ G, g ≠ 0 ∧ m.degree g = Finsupp.single i n := by
  rw [m.finite_standardMonomials_iff_forall_exists_degree_eq_single]
  refine forall_congr' fun i ↦ ⟨fun ⟨n, p, hp, hp₀, hpn⟩ ↦ ?_,
    fun ⟨n, g, hg, hg₀, hgn⟩ ↦ ⟨n, g, h.subset hg, hg₀, hgn⟩⟩
  obtain ⟨g, hg, hg₀, hgp⟩ := h.exists_degree_le_degree hp hp₀
  rw [hpn] at hgp
  exact ⟨m.degree g i, g, hg, hg₀, Finsupp.eq_single_of_le_single hgp⟩

/-- If no nonzero member of a Gröbner basis `G` of `I` has leading monomial `1`, then in finitely
many variables `I` has finitely many standard monomials if and only if, for every variable `i`,
some pure power `X i ^ n` with `0 < n` is the leading monomial of a nonzero member of `G`. -/
theorem IsGroebnerBasis.finite_standardMonomials_iff_of_degree_ne_zero [Finite σ]
    (h : m.IsGroebnerBasis G I) (hG : ∀ g ∈ G, g ≠ 0 → m.degree g ≠ 0) :
    (m.standardMonomials I).Finite ↔
      ∀ i, ∃ n, 0 < n ∧ ∃ g ∈ G, g ≠ 0 ∧ m.degree g = Finsupp.single i n := by
  rw [h.finite_standardMonomials_iff]
  refine forall_congr' fun i ↦ ⟨fun ⟨n, g, hg, hg₀, hgn⟩ ↦ ⟨n, Nat.pos_of_ne_zero ?_, g, hg, hg₀,
    hgn⟩, fun ⟨n, _, hgn⟩ ↦ ⟨n, hgn⟩⟩
  rintro rfl
  exact hG g hg hg₀ (by rw [hgn, Finsupp.single_zero])

/-- **The exponent box.** If for every variable `i` the pure power `X i ^ d i` is the leading
monomial of a nonzero member of a Gröbner basis `G` of `I`, the standard monomials of `I` are the
exponents `c` in the box `c i < d i` that are divisible by no leading monomial of `G`. -/
theorem IsGroebnerBasis.standardMonomials_eq_setOf_lt (h : m.IsGroebnerBasis G I) {d : σ → ℕ}
    (hd : ∀ i, ∃ g ∈ G, g ≠ 0 ∧ m.degree g = Finsupp.single i (d i)) :
    m.standardMonomials I = {c | (∀ i, c i < d i) ∧ ∀ g ∈ G, g ≠ 0 → ¬ m.degree g ≤ c} := by
  ext c
  rw [h.mem_standardMonomials_iff, Set.mem_ofPred_eq]
  refine ⟨fun hc ↦ ⟨fun i ↦ ?_, hc⟩, And.right⟩
  obtain ⟨g, hg, hg₀, hgd⟩ := hd i
  have hgc := hc g hg hg₀
  rwa [hgd, Finsupp.single_le_iff, not_le] at hgc

/-- All pure powers of the variable `i` are standard monomials of `I` if and only if no pure power
of `X i` is the leading monomial of a nonzero member of a Gröbner basis `G` of `I`. -/
theorem IsGroebnerBasis.forall_single_mem_standardMonomials_iff (h : m.IsGroebnerBasis G I)
    (i : σ) :
    (∀ n, Finsupp.single i n ∈ m.standardMonomials I) ↔
      ∀ n, ∀ g ∈ G, g ≠ 0 → m.degree g ≠ Finsupp.single i n := by
  simp only [h.mem_standardMonomials_iff]
  refine ⟨fun hc n g hg hg₀ hgn ↦ hc n g hg hg₀ hgn.le, fun hG n g hg hg₀ hgn ↦ ?_⟩
  exact hG (m.degree g i) g hg hg₀ (Finsupp.eq_single_of_le_single hgn)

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

/-- **Pure-power criterion for module-finite quotients.** In finitely many variables over a
nontrivial commutative ring, suppose every nonzero element of the Gröbner basis has unit
leading coefficient and leading monomial different from `1`. The quotient is module-finite
if and only if a positive pure power of each variable occurs as a leading monomial of the basis. -/
theorem IsGroebnerBasis.finite_quotient_iff_forall_exists_degree_eq_single
    {σ R : Type*} [Finite σ] [CommRing R] [Nontrivial R] {m : MonomialOrder σ}
    {I : Ideal (MvPolynomial σ R)} {G : Set (MvPolynomial σ R)} (h : m.IsGroebnerBasis G I)
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (h₀ : ∀ g ∈ G, g ≠ 0 → m.degree g ≠ 0) :
    Module.Finite R (MvPolynomial σ R ⧸ I) ↔
      ∀ i, ∃ n > 0, ∃ g ∈ G, g ≠ 0 ∧ m.degree g = Finsupp.single i n :=
  (h.finite_quotient_iff hG).trans (h.finite_standardMonomials_iff_of_degree_ne_zero h₀)

/-- If `G` is a Gröbner basis of `I` and every nonzero member of `G` has unit leading
coefficient, then the rank of `MvPolynomial σ R ⧸ I` over a nontrivial `R` is the number of
standard monomials of `I` (both are `0` when there are infinitely many). -/
theorem IsGroebnerBasis.finrank_quotient {σ R : Type*} [CommRing R] [Nontrivial R]
    {m : MonomialOrder σ} {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}
    (h : m.IsGroebnerBasis G I) (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) :
    Module.finrank R (MvPolynomial σ R ⧸ I) = (m.standardMonomials I).ncard := by
  rw [Module.finrank_eq_nat_card_basis (h.basisQuotient hG), Nat.card_coe_set_eq]

/-- Over a field, the quotient by an ideal `I` is finite-dimensional if and only if `I` has
finitely many standard monomials for the monomial order `m`. -/
theorem finite_quotient_iff_finite_standardMonomials {σ k : Type*} [Field k]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) :
    Module.Finite k (MvPolynomial σ k ⧸ I) ↔ (m.standardMonomials I).Finite :=
  (m.isGroebnerBasis_self I).finite_quotient_iff fun _ _ ↦ m.isUnit_leadingCoeff.2

end MonomialOrder
