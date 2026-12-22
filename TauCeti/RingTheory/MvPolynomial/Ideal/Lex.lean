/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Ideal.Monomial

/-!
# Lex ideals

Let the variables `σ` be linearly ordered, and order the monomials of `R[X_i : i ∈ σ]`
lexicographically through `Lex (σ →₀ ℕ)`, so that the smallest variable is the largest one in the
monomial order. A *lex ideal* (`Ideal.IsLex`) is a monomial ideal that contains, with each monomial,
every lexicographically larger monomial of the same degree. In finitely many variables its
exponents of each degree `d` form a lex segment of the monomials of degree `d`
(`Ideal.IsLex.isLexSegment`).

Lex ideals are the extremal ideals of Macaulay's theorem on Hilbert functions: every homogeneous
ideal over a field has the Hilbert function of exactly one lex ideal. This file proves the
uniqueness half, which is elementary. Since a lex segment is determined by its size, and the
Hilbert function of a monomial ideal counts the monomials outside it, a lex ideal is determined by
its Hilbert function; more precisely, lex ideals are ordered inversely to their Hilbert functions
(`Ideal.IsLex.le_of_hilbertFunction_le`, `Ideal.IsLex.eq_of_hilbertFunction_eq`).

For existence, the lex ideals are built from their lex segments: a sequence of lex segments of the
monomials of each degree, each containing the upper shadow of the previous one, is the sequence of
exponents of a lex ideal (`Ideal.exists_isLex_monomialsOfDegree_eq`). Macaulay's theorem then
reduces to showing that the lex segments of the sizes prescribed by a Hilbert function satisfy this
shadow condition, which is where the Clements–Lindström theorem enters.

## Main definitions

* `Ideal.IsLex I`: `I` is a lex ideal.

## Main results

* `Ideal.IsLex.isLexSegment`: the exponents of degree `d` of a lex ideal form a lex segment.
* `Ideal.IsLex.le_of_hilbertFunction_le`, `Ideal.IsLex.eq_of_hilbertFunction_eq`: a lex ideal is
  determined by its Hilbert function, and lex ideals are ordered inversely to it.
* `Ideal.exists_isLex_monomialsOfDegree_eq`: a sequence of lex segments closed under upper
  shadows is the sequence of exponents of a lex ideal.

## References

* J. Mermin and I. Peeva, *Hilbert functions and lex ideals*, J. Algebra 313 (2007), §2,
  Theorem 2.18 and its proof.
* S. B. Hoefel and J. Mermin, *Gotzmann squarefree ideals*, Illinois J. Math. 56 (2012),
  Corollary 2.5 (uniqueness of the lex ideal with a given Hilbert function).
-/

public section

open MvPolynomial Finset TauCeti

namespace Ideal

variable {σ R : Type*} [LinearOrder σ] [CommSemiring R]

/-- A *lex ideal* of `R[X_i : i ∈ σ]`: a monomial ideal that contains, with each monomial `X ^ t`,
every monomial `X ^ s` of the same degree that is lexicographically at least as large. -/
structure IsLex (I : Ideal (MvPolynomial σ R)) : Prop where
  /-- A lex ideal is a monomial ideal. -/
  isMonomial : I.IsMonomial
  /-- A lex ideal contains every lexicographically larger monomial of the same degree as one of
  its monomials. -/
  monomial_mem_of_toLex_le ⦃t s : σ →₀ ℕ⦄ :
    monomial t (1 : R) ∈ I → s.degree = t.degree → toLex t ≤ toLex s → monomial s 1 ∈ I

@[simp]
theorem isLex_bot : (⊥ : Ideal (MvPolynomial σ R)).IsLex where
  isMonomial := isMonomial_bot
  monomial_mem_of_toLex_le t s ht _ _ := by
    rw [mem_bot, monomial_eq_zero] at ht ⊢
    exact ht

@[simp]
theorem isLex_top : (⊤ : Ideal (MvPolynomial σ R)).IsLex :=
  ⟨isMonomial_top, fun _ _ _ _ _ ↦ Submodule.mem_top⟩

/-- The exponents of degree `d` of the monomials of a lex ideal form a lex segment of the
monomials of degree `d`. -/
theorem IsLex.isLexSegment [Fintype σ] {I : Ideal (MvPolynomial σ R)} (hI : I.IsLex) (d : ℕ) :
    IsLexSegment ⊤ d (I.monomialsOfDegree d) where
  subset_boxMonomials u hu := by
    simpa using (mem_monomialsOfDegree.1 hu).1
  mem_of_toLex_le u v hu hv huv := by
    rw [mem_monomialsOfDegree] at hu
    rw [boxMonomials_top, Set.mem_ofPred_eq] at hv
    exact mem_monomialsOfDegree.2
      ⟨hv, hI.monomial_mem_of_toLex_le hu.2 (hv.trans hu.1.symm) huv⟩

section Field

variable [Finite σ] {k : Type*} [Field k] {I J : Ideal (MvPolynomial σ k)}

/-- Lex ideals are ordered inversely to their Hilbert functions: if the Hilbert function of the lex
ideal `J` is at most that of the lex ideal `I` in every degree, then `I ≤ J`. -/
theorem IsLex.le_of_hilbertFunction_le (hI : I.IsLex) (hJ : J.IsLex)
    (h : ∀ d, J.hilbertFunction d ≤ I.hilbertFunction d) : I ≤ J := by
  have := Fintype.ofFinite σ
  refine hI.isMonomial.le_iff.2 fun s hs ↦ ?_
  have hcard : #(I.monomialsOfDegree s.degree) ≤ #(J.monomialsOfDegree s.degree) := by
    have hI' := hI.isMonomial.hilbertFunction_add_card_monomialsOfDegree s.degree
    have hJ' := hJ.isMonomial.hilbertFunction_add_card_monomialsOfDegree s.degree
    have := h s.degree
    omega
  exact (mem_monomialsOfDegree.1 <| (hI.isLexSegment s.degree).subset_of_card_le
    (hJ.isLexSegment s.degree) hcard (mem_monomialsOfDegree.2 ⟨rfl, hs⟩)).2

/-- **Uniqueness in Macaulay's theorem**: a lex ideal is determined by its Hilbert function. -/
theorem IsLex.eq_of_hilbertFunction_eq (hI : I.IsLex) (hJ : J.IsLex)
    (h : ∀ d, I.hilbertFunction d = J.hilbertFunction d) : I = J :=
  le_antisymm (hI.le_of_hilbertFunction_le hJ fun d ↦ (h d).ge)
    (hJ.le_of_hilbertFunction_le hI fun d ↦ (h d).le)

end Field

section Construction

variable [Fintype σ] [Nontrivial R] {L : ℕ → Finset (σ →₀ ℕ)}

/-- In a sequence of lex segments each containing the upper shadow of the previous one, a
monomial divisible by a member of one of the segments belongs to the segment of its degree. -/
private theorem mem_of_le_of_monomialUpShadow_subset (hL : ∀ d, IsLexSegment ⊤ d (L d))
    (hsh : ∀ d, (L d).monomialUpShadow ⊆ L (d + 1)) {d : ℕ} {s c : σ →₀ ℕ} (hs : s ∈ L d)
    (hsc : s ≤ c) : c ∈ L c.degree := by
  classical
  have hsd : s.degree = d := by simpa using (hL d).subset_boxMonomials hs
  -- Induct on the degree of the quotient `c - s`, multiplying by one variable at a time.
  suffices ∀ n (t : σ →₀ ℕ), t.degree = n → s + t ∈ L (d + n) by
    have := this _ (c - s) rfl
    rwa [add_tsub_cancel_of_le hsc, ← hsd, ← map_add, add_tsub_cancel_of_le hsc] at this
  intro n
  induction n with
  | zero =>
    intro t ht
    rw [(Finsupp.degree_eq_zero_iff t).1 ht, add_zero, add_zero]
    exact hs
  | succ n ih =>
    intro t ht
    obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
      by_contra! h
      have : t = 0 := Finsupp.ext h
      simp [this] at ht
    have ht' : (t - Finsupp.single i 1).degree = n := by
      have := congr_arg Finsupp.degree (Finsupp.sub_add_single_one_cancel hi)
      rw [map_add, Finsupp.degree_single] at this
      omega
    rw [← Finsupp.sub_add_single_one_cancel hi, ← add_assoc, ← add_assoc]
    exact hsh _ (add_single_mem_monomialUpShadow (ih _ ht') i)

/-- A sequence of lex segments of the monomials of each degree, each containing the upper shadow of
the previous one, is the sequence of exponents of a lex ideal: the ideal spanned by all their
monomials. -/
theorem exists_isLex_monomialsOfDegree_eq (hL : ∀ d, IsLexSegment ⊤ d (L d))
    (hsh : ∀ d, (L d).monomialUpShadow ⊆ L (d + 1)) :
    ∃ I : Ideal (MvPolynomial σ R), I.IsLex ∧ ∀ d, I.monomialsOfDegree d = L d := by
  set M : Set (σ →₀ ℕ) := ⋃ d, (L d : Set (σ →₀ ℕ))
  have hdeg {d : ℕ} {u : σ →₀ ℕ} (hu : u ∈ L d) : u.degree = d := by
    simpa using (hL d).subset_boxMonomials hu
  -- The monomials of the span are exactly the members of the segments.
  have hmem (c : σ →₀ ℕ) :
      monomial c (1 : R) ∈ span ((fun s ↦ monomial s (1 : R)) '' M) ↔ c ∈ L c.degree := by
    refine ⟨fun hc ↦ ?_, fun hc ↦ subset_span ⟨c, Set.mem_iUnion.2 ⟨_, hc⟩, rfl⟩⟩
    obtain ⟨s, hs, hsc⟩ := mem_ideal_span_monomial_image.1 hc c (by simp)
    obtain ⟨d, hs⟩ := Set.mem_iUnion.1 hs
    exact mem_of_le_of_monomialUpShadow_subset hL hsh hs hsc
  refine ⟨_, ⟨isMonomial_span_monomial M, fun t s ht hst hts ↦ ?_⟩, fun d ↦ ?_⟩
  · rw [hmem] at ht ⊢
    rw [hst]
    exact (hL _).mem_of_toLex_le ht (by simpa using hst) hts
  · ext u
    rw [mem_monomialsOfDegree, hmem]
    exact ⟨fun ⟨hu, h⟩ ↦ hu ▸ h, fun h ↦ ⟨hdeg h, (hdeg h).symm ▸ h⟩⟩

end Construction

end Ideal
