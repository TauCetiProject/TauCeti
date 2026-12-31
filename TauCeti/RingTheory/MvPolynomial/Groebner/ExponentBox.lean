/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.ZeroDimensional
import Mathlib.Data.Finset.Finsupp

/-!
# Standard monomials in a finite exponent box

For each variable, find a pure power among the leading monomials of a Gröbner basis
and use its exponent as a strict upper bound. Filter the resulting box by divisibility
by *all* the leading monomials. A leading monomial of `1` makes the result empty,
even in zero variables.

* `MonomialOrder.IsGroebnerBasis.finite_quotient_iff_forall_exists_degree_eq_single`
  tests module-finiteness of the quotient in finitely many variables over a nontrivial
  commutative ring. Each nonzero basis element must have unit leading coefficient and
  leading monomial different from `1`.
* `MonomialOrder.IsGroebnerBasis.coe_standardMonomialsInBox_eq_iff` characterizes the
  bounds for which this search is exhaustive. The bounds may exceed the least powers.
* `MonomialOrder.IsGroebnerBasis.finite_standardMonomials_iff_exists_box` shows that
  finiteness is equivalent to the existence of an exhaustive box. The resulting finiteness
  proof can be used with `MonomialOrder.IsGroebnerBasis.basisQuotientLex` in
  `Groebner.MultiplicationTable` to order the quotient basis lexicographically.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed.,
  Propositions 12.5 and 12.7, pp. 450–451.
-/

public section

open MvPolynomial

namespace MonomialOrder

variable {σ R : Type*} {m : MonomialOrder σ}

variable [Fintype σ] [CommSemiring R] {I : Ideal (MvPolynomial σ R)}
  {G : Finset (MvPolynomial σ R)} {d : σ → ℕ}

/-- Exponents in the box `c i < d i` divisible by none of the leading monomials
of the nonzero elements of `G`. The search only uses the supplied polynomials. -/
noncomputable def standardMonomialsInBox (m : MonomialOrder σ)
    (G : Finset (MvPolynomial σ R)) (d : σ → ℕ) : Finset (σ →₀ ℕ) := by
  classical
  exact (Finset.univ.finsupp fun i ↦ Finset.range (d i)).filter fun c ↦
    ∀ g ∈ G, g ≠ 0 → ¬ m.degree g ≤ c

@[simp]
theorem mem_standardMonomialsInBox {c : σ →₀ ℕ} :
    c ∈ m.standardMonomialsInBox G d ↔
      (∀ i, c i < d i) ∧ ∀ g ∈ G, g ≠ 0 → ¬ m.degree g ≤ c := by
  simp [standardMonomialsInBox, Finset.mem_finsupp_iff]

/-- With no variables and no divisors the unique empty exponent tuple survives. -/
@[simp]
theorem standardMonomialsInBox_empty_of_isEmpty [IsEmpty σ] (m : MonomialOrder σ)
    (d : σ → ℕ) :
    m.standardMonomialsInBox (∅ : Finset (MvPolynomial σ R)) d = {0} := by
  ext c
  simp [Subsingleton.elim c 0]

/-- A box captures the whole standard set iff each excluded axis point `X i ^ d i`
is divisible by a pure leading power from the basis. -/
theorem IsGroebnerBasis.coe_standardMonomialsInBox_eq_iff (h : m.IsGroebnerBasis ↑G I) :
    ↑(m.standardMonomialsInBox G d) = m.standardMonomials I ↔
      ∀ i, ∃ k ≤ d i, ∃ g ∈ G, g ≠ 0 ∧ m.degree g = Finsupp.single i k := by
  constructor
  · intro he i
    apply h.single_notMem_standardMonomials_iff.mp
    rw [← he, Finset.mem_coe, mem_standardMonomialsInBox]
    intro hm
    simpa using hm.1 i
  · intro hd
    ext c
    rw [Finset.mem_coe, mem_standardMonomialsInBox]
    refine ⟨fun hc ↦ h.mem_standardMonomials_iff.mpr hc.2, fun hc ↦
      ⟨fun i ↦ ?_, h.mem_standardMonomials_iff.mp hc⟩⟩
    exact lt_of_not_ge fun hle ↦ h.single_notMem_standardMonomials_iff.mpr (hd i)
      (m.isLowerSet_standardMonomials I (Finsupp.single_le_iff.mpr hle) hc)

/-- Standard monomials are finite iff filtering some exponent box recovers them all. -/
theorem IsGroebnerBasis.finite_standardMonomials_iff_exists_box (h : m.IsGroebnerBasis ↑G I) :
    (m.standardMonomials I).Finite ↔
      ∃ d, ↑(m.standardMonomialsInBox G d) = m.standardMonomials I := by
  constructor
  · intro hf
    choose d hd using h.finite_standardMonomials_iff.mp hf
    exact ⟨d, h.coe_standardMonomialsInBox_eq_iff.mpr fun i ↦ ⟨d i, le_rfl, hd i⟩⟩
  · rintro ⟨d, hd⟩
    rw [← hd]
    exact Finset.finite_toSet _

end MonomialOrder
