/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced.Basic
public import TauCeti.RingTheory.MvPolynomial.ToricIdeal.IntegerProgramming

/-!
# Reduced Gröbner bases of toric ideals

Over every commutative ring, a toric ideal has a reduced Gröbner basis for every monomial order
(`MonomialOrder.exists_isReducedGroebnerBasis_toricIdeal`), and the elements of a reduced Gröbner
basis are binomials `X^u - X^w` with leading exponent `u` and `w` standard in the fibre of `u`
(`MonomialOrder.IsReducedGroebnerBasis.exists_eq_monomial_sub_monomial_toricIdeal`). Over a
cancellative monoid, `u` and `w` have disjoint supports
(`MonomialOrder.IsReducedGroebnerBasis.degree_inf_eq_zero_toricIdeal`).

## References

* B. Sturmfels, *Gröbner Bases and Convex Polytopes*, University Lecture Series **8**, American
  Mathematical Society, 1996, Chapter 4: the binomial form and the disjoint supports.
-/

public section

open MvPolynomial TauCeti
open scoped MonomialOrder

namespace MonomialOrder

/-- Over every commutative ring, the toric ideal of a family `a` in an additive commutative monoid
has a reduced monic Gröbner basis for every monomial order. -/
theorem exists_isReducedGroebnerBasis_toricIdeal {ι : Type*} (R : Type*) [CommRing R] {M : Type*}
    [AddCommMonoid M] (m : MonomialOrder ι) (a : ι → M) :
    ∃ G, m.IsReducedGroebnerBasis G (toricIdeal R a) := by
  have hu (g) (hg : g ∈ {p ∈ toricIdeal R a | m.Monic p}) (_ : g ≠ 0) := hg.2.isUnit_leadingCoeff
  refine IsGroebnerBasis.exists_isReducedGroebnerBasis
    ((isGroebnerBasis_iff_forall_exists_degree_le_degree hu).2
      ⟨fun _ hg ↦ SetLike.mem_coe.2 hg.1, fun p hp hp0 ↦ ?_⟩) hu
  have : Nontrivial R := nontrivial_of_ne _ _ (m.leadingCoeff_ne_zero_iff.2 hp0)
  -- The leading exponent `u` of `p` is not standard, so it is above the standard monomial `w` of
  -- its fibre, and `X^u - X^w` is a monic element of the ideal with leading exponent `u`.
  obtain ⟨w, hw, hwu⟩ := m.exists_mem_standardMonomials_toricIdeal R a (m.degree p)
  have hlt : w ≺[m] m.degree p := (m.mem_standardMonomials_toricIdeal_iff.1 hw _ hwu.symm).lt_of_ne
    (m.toSyn.injective.ne (ne_degree_of_mem_standardMonomials hw hp hp0))
  have hmonic : m.Monic _ := m.leadingCoeff_monomial_sub_monomial_of_lt (one_ne_zero' R) 1 hlt
  exact ⟨_, ⟨monomial_sub_monomial_mem_toricIdeal hwu.symm, hmonic⟩, hmonic.ne_zero,
    (m.degree_monomial_sub_monomial_of_lt one_ne_zero 1 hlt).le⟩

variable {ι R M : Type*} [CommRing R] {m : MonomialOrder ι} {G : Set (MvPolynomial ι R)}
  {g : MvPolynomial ι R}

/-- **Reduced Gröbner bases of toric ideals consist of binomials.** Over a commutative ring, an
element `g` of a reduced monic Gröbner basis of the toric ideal of `a` is `X^u - X^w`,
where `u` is the leading exponent of `g` and `w ≠ u` is a standard monomial of the toric ideal with
`A w = A u`, for `A v = ∑ i, v i • a i`. -/
theorem IsReducedGroebnerBasis.exists_eq_monomial_sub_monomial_toricIdeal [AddCommMonoid M]
    {a : ι → M} (hG : m.IsReducedGroebnerBasis G (toricIdeal R a)) (hg : g ∈ G) :
    ∃ w ∈ m.standardMonomials (toricIdeal R a), w ≠ m.degree g ∧
      Finsupp.linearCombination ℕ a w = Finsupp.linearCombination ℕ a (m.degree g) ∧
      g = monomial (m.degree g) 1 - monomial w 1 := by
  classical
  have hgI := hG.isGroebnerBasis.subset hg
  obtain ⟨w, hw, hwu⟩ := m.exists_mem_standardMonomials_toricIdeal R a (m.degree g)
  have hne := ne_degree_of_mem_standardMonomials hw hgI (hG.ne_zero g hg)
  -- `g - (X^u - X^w)` lies in the toric ideal and is supported on standard monomials, so it is `0`.
  refine ⟨w, hw, hne, hwu, sub_eq_zero.1 <| Submodule.disjoint_def.1
    (disjoint_restrictSupport_standardMonomials m (toricIdeal R a)) _ ?_
    ((Submodule.restrictScalars_mem _ _ _).2
      (sub_mem hgI (monomial_sub_monomial_mem_toricIdeal hwu.symm)))⟩
  refine (mem_restrictSupport_iff R).2 fun c hc ↦ ?_
  rcases Finset.mem_union.1 (support_sub_monomial_sub_monomial_subset g _ w 1 hne.symm
    (hG.monic g hg).coeff_degree hc) with hc | hc
  · exact hG.mem_standardMonomials_of_mem_support hg (Finset.mem_erase.1 hc).2
      (Finset.mem_erase.1 hc).1
  · exact Finset.mem_singleton.1 hc ▸ hw

/-- Let `g` be an element of a reduced monic Gröbner basis of the toric ideal of a family `a` in a
cancellative commutative monoid, over a commutative ring. Its leading exponent `u` and a standard
monomial `w` with `A w = A u`, for `A v = ∑ i, v i • a i`, have disjoint supports: `u ⊓ w = 0`. -/
theorem IsReducedGroebnerBasis.degree_inf_eq_zero_toricIdeal [AddCancelCommMonoid M]
    {a : ι → M} (hG : m.IsReducedGroebnerBasis G (toricIdeal R a)) (hg : g ∈ G) {w : ι →₀ ℕ}
    (hw : w ∈ m.standardMonomials (toricIdeal R a))
    (hfib : Finsupp.linearCombination ℕ a w = Finsupp.linearCombination ℕ a (m.degree g)) :
    m.degree g ⊓ w = 0 := by
  have := hG.nontrivial hg
  have hwu := ne_degree_of_mem_standardMonomials hw (hG.isGroebnerBasis.subset hg) (hG.ne_zero g hg)
  -- A common divisor `d ≠ 0` would make `u - d` and `w - d` distinct standard monomials of a fibre.
  set u := m.degree g
  set d := u ⊓ w
  by_contra hd
  have ⟨hdu, hdw⟩ : d ≤ u ∧ d ≤ w := ⟨inf_le_left, inf_le_right⟩
  have hlt : u - d < u := by
    simpa only [tsub_zero] using tsub_lt_tsub_left_of_le hdu (pos_of_ne_zero hd)
  have hfib' : Finsupp.linearCombination ℕ a (w - d) =
      Finsupp.linearCombination ℕ a (u - d) := by
    refine add_right_cancel (b := Finsupp.linearCombination ℕ a d) ?_
    rw [← map_add, ← map_add, tsub_add_cancel_of_le hdu, tsub_add_cancel_of_le hdw, hfib]
  have heq := m.eq_of_mem_standardMonomials_toricIdeal
    (isLowerSet_standardMonomials m _ tsub_le_self hw)
    (hG.mem_standardMonomials_of_lt_degree hg hlt) hfib'
  exact hwu ((tsub_left_inj hdw hdu).1 heq)

end MonomialOrder
