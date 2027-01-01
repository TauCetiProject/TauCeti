/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced.Basic
import TauCeti.Data.Finsupp.MonomialOrder.Weight
import TauCeti.RingTheory.MvPolynomial.Groebner.ChangeOrder

/-!
# The degree of a reduced Gröbner basis

Let `H` be a Gröbner basis, for a monomial order `m`, of an ideal `I` of polynomials in `n`
variables over a commutative ring. If the members of `H` have total degree at most `B`, then the
members of a reduced monic Gröbner basis of `I` have total degree at most `n! · Bⁿ`
(`MonomialOrder.IsReducedGroebnerBasis.totalDegree_le`). For orders that do not refine
the total degree, such as the lexicographic order, the reduced basis can have larger degree than
`H`.

The reason is that a weight which is maximal at the leading exponent of every member of `H` is
maximal at the leading exponent of every member of the reduced basis. By
`MonomialOrder.exists_pos_weight_le_lt_iff_lt` there is such a weight with positive entries at most
`n! · max(B, 1)ⁿ⁻¹`, and it bounds the degree.

## Main results

* `MonomialOrder.IsReducedGroebnerBasis.weight_le_weight_degree`: comparison of weights with the
  leading exponent passes from any Gröbner basis to the reduced one.
* `MonomialOrder.IsReducedGroebnerBasis.totalDegree_le`: the degree bound.

## References

* B. Sturmfels, *Gröbner Bases and Convex Polytopes*, University Lecture Series 8, AMS, 1996,
  Chapter 1.
* B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>),
  `POLY/Groebner/ReducedDegree.lean`: the use of a small weight to bound the degree is adapted from
  there; the argument here replaces the reduction process by a change of the monomial order.
-/

public section

open scoped Nat

namespace MonomialOrder

open MvPolynomial

variable {σ R : Type*} [CommRing R] {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ R)}
  {G H : Set (MvPolynomial σ R)}

/-- Let `H` be a Gröbner basis of `I`, and `w` a weight that is maximal, among the monomials of
every member of `H`, at the leading one. Then `w` has the same property for the members of the
reduced Gröbner basis of `I`. -/
theorem IsReducedGroebnerBasis.weight_le_weight_degree (hG : m.IsReducedGroebnerBasis G I)
    (hH : m.IsGroebnerBasis H I) {w : σ → ℕ}
    (hw : ∀ h ∈ H, ∀ c ∈ h.support, Finsupp.weight w c ≤ Finsupp.weight w (m.degree h))
    {g : MvPolynomial σ R} (hg : g ∈ G) {c : σ →₀ ℕ} (hc : c ∈ g.support) :
    Finsupp.weight w c ≤ Finsupp.weight w (m.degree g) := by
  -- Refining `m` by the weight `w` changes no leading exponent in `H`, hence none in `G`.
  have hdeg (h) (hh : h ∈ H) : (m.weightRefinement w).degree h = m.degree h :=
    m.degree_eq_of_forall_lt _ h fun a ha hne ↦ (m.weightRefinement_lt_iff w).2 <|
      (hw h hh a ha).lt_or_eq.imp_right fun heq ↦
        ⟨heq, lt_of_le_of_ne (m.le_degree ha) (m.toSyn.injective.ne hne)⟩
  rw [← hG.degree_eq_of_standardMonomials_subset
    (hH.standardMonomials_eq_of_forall_degree_eq hdeg).ge hg]
  exact m.weight_le_of_weightRefinement_le w ((m.weightRefinement w).le_degree hc)

/-- **Degree of the reduced Gröbner basis.** If an ideal of polynomials in `n` variables has a
Gröbner basis of total degree at most `B`, then the members of its reduced Gröbner basis for the
same order have total degree at most `n! · Bⁿ`. -/
theorem IsReducedGroebnerBasis.totalDegree_le [Fintype σ] (hG : m.IsReducedGroebnerBasis G I)
    (hH : m.IsGroebnerBasis H I) {B : ℕ}
    (hB : ∀ h ∈ H, h.totalDegree ≤ B) {g : MvPolynomial σ R} (hg : g ∈ G) :
    g.totalDegree ≤ (Fintype.card σ)! * B ^ Fintype.card σ := by
  obtain ⟨w, hw0, hwB, hw⟩ := m.exists_pos_weight_le_lt_iff_lt B
  have hbox {h} (hh : h ∈ H) {c : σ →₀ ℕ} (hc : c ∈ h.support) (i : σ) : c i ≤ B :=
    (Finsupp.le_degree i c).trans ((le_totalDegree hc).trans (hB h hh))
  -- The leading exponent of every member of `H`, hence of `g`, has maximal weight.
  have hwH (h) (hh : h ∈ H) (c) (hc : c ∈ h.support) :
      Finsupp.weight w c ≤ Finsupp.weight w (m.degree h) := by
    rcases eq_or_ne c (m.degree h) with rfl | hne
    · exact le_rfl
    · have h0 : h ≠ 0 := fun h0 ↦ by simp [h0] at hc
      exact ((hw _ _ (hbox hh hc) (hbox hh (m.degree_mem_support h0))).1
        (lt_of_le_of_ne (m.le_degree hc) (m.toSyn.injective.ne hne))).le
  obtain ⟨h, hh, hh0, hdeg⟩ := hG.exists_degree_eq hH hg
  have hdegB : (m.degree g).degree ≤ B :=
    hdeg ▸ (le_totalDegree (m.degree_mem_support hh0)).trans (hB h hh)
  refine Finset.sup_le fun c hc ↦ ?_
  have hcw : c.degree ≤ Finsupp.weight w c := by
    rw [Finsupp.weight_apply, Finsupp.degree_apply]
    exact Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_right _ (hw0 i)
  have hc' : c.degree ≤ B * ((Fintype.card σ)! * max B 1 ^ (Fintype.card σ - 1)) :=
    calc c.degree ≤ Finsupp.weight w c := hcw
      _ ≤ Finsupp.weight w (m.degree g) :=
        hG.weight_le_weight_degree hH hwH hg hc
      _ ≤ (m.degree g).degree • _ := Finsupp.weight_le_degree_nsmul _ hwB
      _ ≤ _ := Nat.mul_le_mul_right _ hdegB
  rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | h0
  · have := Fintype.card_eq_zero_iff.1 h0
    simp [Subsingleton.elim c 0]
  rcases Nat.eq_zero_or_pos B with rfl | hB0
  · exact hc'.trans (by simp)
  · rwa [max_eq_left hB0, mul_left_comm, ← pow_succ', Nat.sub_add_cancel h0] at hc'

end MonomialOrder
