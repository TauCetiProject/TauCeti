/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Combinatorics.Enumerative.Macaulay.Expansion
public import TauCeti.RingTheory.MvPolynomial.Ideal.Lex
import TauCeti.Combinatorics.Enumerative.Macaulay.ClementsLindstrom
import TauCeti.Combinatorics.Enumerative.Macaulay.LexSegment
import TauCeti.Combinatorics.Enumerative.Macaulay.Operators
import TauCeti.Data.Finsupp.Weight

/-!
# Macaulay's theorem for homogeneous ideals

In a polynomial ring over a field in finitely many ordered variables, every homogeneous ideal
has the Hilbert function of a unique lex ideal. Its Hilbert function in degree `d + 1` is at
most the `d`-th Macaulay upper operation on its value in degree `d`, for `0 < d`.

The ideal of leading terms has the same Hilbert function as the original ideal. In each degree
we replace the exponents in this monomial ideal by a lex segment of the same cardinality.
The Clements–Lindström theorem without exponent bounds (Macaulay's shadow theorem) shows that
the upper shadow of the new segment is no larger than the original shadow. Nesting of lex
segments then makes the new segments the slices of an ideal.
Counting outside the upper shadow of a lex slice gives the numerical growth bound.

## Main results

* `Ideal.IsHomogeneous.existsUnique_isLex_hilbertFunction_eq`: existence and uniqueness of the
  lex ideal with the Hilbert function of a homogeneous ideal.
* `Ideal.IsHomogeneous.hilbertFunction_succ_le_macaulayUpper`: Macaulay's growth bound.
* `Ideal.existsUnique_isLex_hilbertFunction_eq_of_macaulayUpper`: realization of a sequence
  starting at one, bounded by the number of variables in degree one and satisfying the growth bound.

## References

* J. Mermin and I. Peeva, *Hilbert functions and lex ideals*, J. Algebra 313 (2007), §2.
-/

public section

open Finset Finsupp MvPolynomial TauCeti

namespace Ideal

attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ k : Type*}

variable [LinearOrder σ] [Field k] {I : Ideal (MvPolynomial σ k)}

private theorem IsMonomial.exists_isLex_hilbertFunction_eq [Finite σ] (hI : I.IsMonomial) :
    ∃ J : Ideal (MvPolynomial σ k), J.IsLex ∧ ∀ d, J.hilbertFunction d = I.hilbertFunction d := by
  let := Fintype.ofFinite σ
  have hdeg (d : ℕ) : ∀ u ∈ I.monomialsOfDegree d, u.degree = d :=
    fun u hu ↦ (mem_monomialsOfDegree.mp hu).1
  have hL (d : ℕ) : ∃ L : Finset (σ →₀ ℕ), IsLexSegment ⊤ d L ∧
      L.card = (I.monomialsOfDegree d).card := by
    apply exists_isLexSegment_card ⊤ d
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun u hu ↦ by simpa using hdeg d u hu) (finite_boxMonomials ⊤ d)
  choose L hl hcard using hL
  obtain ⟨J, hJ, hJd⟩ := exists_isLex_monomialsOfDegree_eq (R := k) hl (fun d ↦ by
    apply (hl d).monomialUpShadow.subset_of_card_le (hl (d + 1))
    rw [hcard]
    exact ((hl d).card_monomialUpShadow_le (hdeg d) (hcard d).le).trans
      (card_le_card (I.monomialUpShadow_monomialsOfDegree_subset d)))
  exact ⟨J, hJ, fun d ↦ by rw [hJ.isMonomial.hilbertFunction_eq, hI.hilbertFunction_eq, hJd, hcard]⟩

/-- **Macaulay's lex ideal theorem.** The Hilbert function of a homogeneous ideal in a polynomial
ring over a field in finitely many variables is the Hilbert function of a unique lex ideal. -/
theorem IsHomogeneous.existsUnique_isLex_hilbertFunction_eq [Finite σ]
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) :
    ∃! J : Ideal (MvPolynomial σ k), J.IsLex ∧ ∀ d, J.hilbertFunction d = I.hilbertFunction d := by
  have := (exists_wellFoundedGT σ).choose_spec
  let m : MonomialOrder σ := MonomialOrder.lex
  have hmon := m.isMonomial_span_leadingTerm (I : Set (MvPolynomial σ k))
  obtain ⟨J, hJ, hJI⟩ := hmon.exists_isLex_hilbertFunction_eq
  have hJF (d : ℕ) := (hJI d).trans (m.hilbertFunction_span_leadingTerm hI d)
  exact ⟨J, ⟨hJ, hJF⟩, fun K hK ↦ hK.1.eq_of_hilbertFunction_eq hJ
    fun d ↦ (hK.2 d).trans (hJF d).symm⟩

private theorem IsLex.hilbertFunction_succ_le_macaulayUpper [Finite σ] (hI : I.IsLex)
    {d : ℕ} (hd : 0 < d) :
    I.hilbertFunction (d + 1) ≤ Nat.macaulayUpper d (I.hilbertFunction d) := by
  let := Fintype.ofFinite σ
  have hdeg (e : ℕ) : ∀ u ∈ I.monomialsOfDegree e, u.degree = e :=
    fun u hu ↦ (mem_monomialsOfDegree.mp hu).1
  have hg := (hI.isLexSegment d).ncard_diff_monomialUpShadow hd
  rw [ncard_setOf_degree_eq_sdiff (fun _ ↦ degree_eq_of_mem_monomialUpShadow (hdeg d)),
    ncard_setOf_degree_eq_sdiff (hdeg d), ← hI.isMonomial.hilbertFunction_eq] at hg
  rw [← hg, hI.isMonomial.hilbertFunction_eq]
  exact Nat.sub_le_sub_left (card_le_card (I.monomialUpShadow_monomialsOfDegree_subset d)) _

omit [LinearOrder σ] in
/-- **Macaulay's growth bound.** For positive `d`, the Hilbert function of a homogeneous ideal in
degree `d + 1` is at most the `d`-th Macaulay upper operation on its value in degree `d`. -/
theorem IsHomogeneous.hilbertFunction_succ_le_macaulayUpper [Finite σ]
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) {d : ℕ} (hd : 0 < d) :
    I.hilbertFunction (d + 1) ≤ Nat.macaulayUpper d (I.hilbertFunction d) := by
  let := (exists_wellFoundedGT σ).choose
  obtain ⟨J, ⟨hJ, hJI⟩, _⟩ := hI.existsUnique_isLex_hilbertFunction_eq
  rw [← hJI (d + 1), ← hJI d]
  exact hJ.hilbertFunction_succ_le_macaulayUpper hd

/-- A sequence starting at `1`, bounded by the number of variables in degree one and satisfying
Macaulay's growth inequality in positive degrees, is the Hilbert function of a unique lex ideal. -/
theorem existsUnique_isLex_hilbertFunction_eq_of_macaulayUpper [Fintype σ] {h : ℕ → ℕ}
    (hzero : h 0 = 1) (hone : h 1 ≤ Fintype.card σ)
    (hgrowth : ∀ d, 0 < d → h (d + 1) ≤ Nat.macaulayUpper d (h d)) :
    ∃! I : Ideal (MvPolynomial σ k), I.IsLex ∧ ∀ d, I.hilbertFunction d = h d := by
  have hbound := Nat.le_multichoose_of_succ_le_macaulayUpper hzero.le hone hgrowth
  have hex (d : ℕ) : ∃ L : Finset (σ →₀ ℕ), IsLexSegment ⊤ d L ∧
      L.card = (Fintype.card σ).multichoose d - h d := by
    apply exists_isLexSegment_card ⊤ d
    rw [boxMonomials_top, Finsupp.ncard_setOf_degree_eq]
    exact Nat.sub_le _ _
  choose L hL hcard using hex
  have hsdiff (d : ℕ) : ({u : σ →₀ ℕ | u.degree = d} \ (L d : Set (σ →₀ ℕ))).ncard = h d := by
    rw [ncard_setOf_degree_eq_sdiff
      (fun _ hu ↦ boxMonomials_subset _ _ ((hL d).subset_boxMonomials hu)), hcard]
    exact Nat.sub_sub_self (hbound d)
  have hshadow (d : ℕ) : (L d).monomialUpShadow ⊆ L (d + 1) := by
    by_cases hd : d = 0
    · subst d
      have hn : (L 0).card = 0 := by simp [hcard, hzero]
      rw [card_eq_zero.1 hn, monomialUpShadow_empty]
      exact empty_subset _
    have hx := (hL d).monomialUpShadow
    apply hx.subset_of_card_le (hL (d + 1))
    have hc : (L d).monomialUpShadow.card ≤ (Fintype.card σ).multichoose (d + 1) := by
      rw [← Set.ncard_coe_finset, ← Finsupp.ncard_setOf_degree_eq]
      exact Set.ncard_le_ncard (fun u hu ↦ boxMonomials_subset _ _ (hx.subset_boxMonomials hu))
        (Finsupp.finite_of_degree_eq _)
    have hg := (hL d).ncard_diff_monomialUpShadow (Nat.pos_of_ne_zero hd)
    rw [ncard_setOf_degree_eq_sdiff
      (fun _ hu ↦ boxMonomials_subset _ _ (hx.subset_boxMonomials hu)), hsdiff] at hg
    have := hgrowth d (Nat.pos_of_ne_zero hd)
    rw [hcard]
    omega
  obtain ⟨J, hJ, hJd⟩ := exists_isLex_monomialsOfDegree_eq (R := k) hL hshadow
  have hJF (d : ℕ) : J.hilbertFunction d = h d := by
    rw [hJ.isMonomial.hilbertFunction_eq, hJd, hcard]
    exact Nat.sub_sub_self (hbound d)
  exact ⟨J, ⟨hJ, hJF⟩, fun K hK ↦ hK.1.eq_of_hilbertFunction_eq hJ
    fun d ↦ (hK.2 d).trans (hJF d).symm⟩

end Ideal
