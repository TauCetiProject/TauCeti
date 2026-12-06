/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
public import TauCeti.RingTheory.MvPolynomial.ZeroDimensional
import Mathlib.Data.Finsupp.Interval
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Finite-dimensional polynomial quotients

Using `MonomialOrder.IsGroebnerBasis.basisQuotient`,
`MonomialOrder.IsGroebnerBasis.finite_quotient_iff` characterizes module-finite quotients for ideals
with a Gröbner basis whose nonzero members have unit leading coefficients.
`MonomialOrder.finite_quotient_iff_finite_standardMonomials` specializes this to all ideals over a
field.

For finitely many variables, an ideal has finitely many standard monomials exactly when every
variable has a pure power among the leading monomials of its nonzero members
(`MonomialOrder.finite_standardMonomials_iff_forall_exists_degree_eq_single`): the standard
monomials then lie in a box. Together with the characterizations of
`TauCeti.RingTheory.MvPolynomial.ZeroDimensional` by univariate polynomials in the variables and
by points, this gives the finiteness theorem for zero-dimensional ideals,
`MonomialOrder.finite_quotient_tfae` (Cox–Little–O'Shea, *Ideals, Varieties, and Algorithms*,
Chapter 5, §3, Theorem 6; Sturmfels, *Solving Systems of Polynomial Equations*, Proposition 2.1).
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

/-- If `I` has finitely many standard monomials, every variable `X i` has a pure power that is
the leading monomial of a nonzero member of `I`. -/
theorem exists_degree_eq_single_of_finite_standardMonomials {σ R : Type*} [CommSemiring R]
    {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ R)} (h : (m.standardMonomials I).Finite)
    (i : σ) : ∃ n : ℕ, ∃ p ∈ I, p ≠ 0 ∧ m.degree p = Finsupp.single i n := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Finsupp.single i n ∉ m.standardMonomials I := by
    by_contra! hall
    exact Set.infinite_range_of_injective (Finsupp.single_injective i)
      (h.subset (Set.range_subset_iff.mpr hall))
  simp only [mem_standardMonomials_iff, not_forall, not_not] at hn
  obtain ⟨p, hp, hp0, hle⟩ := hn
  refine ⟨m.degree p i, p, hp, hp0, Finsupp.support_subset_singleton.mp ?_⟩
  exact (Finsupp.support_mono hle).trans Finsupp.support_single_subset

/-- For finitely many variables, `I` has finitely many standard monomials exactly when every
variable `X i` has a pure power that is the leading monomial of a nonzero member of `I`. -/
theorem finite_standardMonomials_iff_forall_exists_degree_eq_single {σ R : Type*} [Finite σ]
    [CommSemiring R] {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ R)} :
    (m.standardMonomials I).Finite ↔
      ∀ i, ∃ n : ℕ, ∃ p ∈ I, p ≠ 0 ∧ m.degree p = Finsupp.single i n := by
  classical
  refine ⟨exists_degree_eq_single_of_finite_standardMonomials, fun h ↦ ?_⟩
  choose n p hp hp0 hdeg using h
  -- A standard monomial `c` has `c i < n i` for every `i`, so it lies below the exponent `n`.
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm n)).subset fun c hc i ↦ ?_
  have := mem_standardMonomials_iff.mp hc (p i) (hp i) (hp0 i)
  rw [hdeg, Finsupp.single_le_iff, not_le] at this
  exact this.le

/-- **The finiteness theorem for zero-dimensional ideals.** For an ideal `I` of a polynomial ring
in finitely many variables over a field `k`, a monomial order `m` and an algebraically closed field
`K` with `[Algebra k K]`, the following are equivalent:
1. the quotient by `I` is finite-dimensional over `k`;
2. `I` has finitely many standard monomials for `m`;
3. for every variable `X i`, some pure power of `X i` is the leading monomial of a nonzero member
   of `I`;
4. for every variable `X i`, some nonzero univariate polynomial `p` has `p(X i) ∈ I`;
5. `I` has finitely many points over `K`. -/
theorem finite_quotient_tfae {σ k : Type*} [Finite σ] [Field k] (m : MonomialOrder σ)
    (K : Type*) [Field K] [IsAlgClosed K] [Algebra k K] (I : Ideal (MvPolynomial σ k)) :
    List.TFAE
      [Module.Finite k (MvPolynomial σ k ⧸ I),
        (m.standardMonomials I).Finite,
        ∀ i, ∃ n : ℕ, ∃ p ∈ I, p ≠ 0 ∧ m.degree p = Finsupp.single i n,
        ∀ i, ∃ p : Polynomial k, p ≠ 0 ∧
          Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ k) p ∈ I,
        (MvPolynomial.zeroLocus K I).Finite] := by
  tfae_have 1 ↔ 2 := finite_quotient_iff_finite_standardMonomials m I
  tfae_have 2 ↔ 3 := finite_standardMonomials_iff_forall_exists_degree_eq_single
  tfae_have 1 ↔ 4 := MvPolynomial.finite_quotient_iff_forall_exists_aeval_X_mem I
  tfae_have 1 ↔ 5 := MvPolynomial.finite_quotient_iff_finite_zeroLocus I
  tfae_finish

end MonomialOrder
