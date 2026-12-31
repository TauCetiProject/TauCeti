/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finite.CardTwo
public import TauCeti.Combinatorics.Enumerative.PerfectMatching
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Paths
import TauCeti.Data.Finite.Matching

/-!
# Vertex occurrences in the maximal paths of a gentle algebra

We follow Schroll, *Brauer graph algebras*, §3 (arXiv:1612.00061), in the construction
of the graph of a gentle algebra. A position is either immediately before an arrow
or at the end of a positive-length maximal path. This counts both ends of a maximal
loop separately. Over a nontrivial ring the former positions correspond to outgoing
arrows and the latter to incoming arrows without a permitted successor. Unique
predecessors suffice for the latter correspondence. Under the same ring hypothesis,
detecting isolated vertices needs only the existence of maximal extensions.

The completed positions over each vertex are the two half-edges of one graph edge.
-/

public section

namespace TauCeti.PathAlgebra.Gentle

universe u v w

open List CardTwo

variable {Q : Type u} [Quiver.{v} Q] [Finite Q] {k : Type w}

section
variable [Semiring k] {I : Ideal (pathAlgebra k Q)}

variable (I) (i : Q)

/-- A non-final cut of a maximal path at vertex `i`, indexed by the next arrow. -/
abbrev Before :=
  Σ b : Σ j : Q, i ⟶ j, {p : List (Σ x y : Q, x ⟶ y) × List (Σ x y : Q, x ⟶ y) //
    IsMaximalPath I (p.1 ++ ⟨i, b.1, b.2⟩ :: p.2)}

/-- A final cut at `i`, indexed by the last arrow. -/
abbrev Ending :=
  Σ a : Σ j : Q, j ⟶ i, {l : List (Σ x y : Q, x ⟶ y) // IsMaximalPath I (l ++ [⟨a.1, i, a.2⟩])}

/-- All visits to `i` on maximal paths of positive length, including both endpoints. -/
abbrev Occurrence := Before I i ⊕ Ending I i

variable {I i}

/-- Occurrences at each vertex, padded with formal positions up to two.
For a gentle presentation each fibre has exactly two elements by
`card_occurrence_le_two` and `card_padded`. -/
abbrev HalfEdge (I : Ideal (pathAlgebra k Q)) := Σ i : Q, Padded (Occurrence I i)

end

section
variable [Ring k] [Nontrivial k] {I : Ideal (pathAlgebra k Q)} {i : Q}
variable (h : IsQuadraticMonomial I)
    (hb : ∃ n, ∀ p : Quiver.TotalPath Q, n ≤ p.2.2.length → (ofPath p : pathAlgebra k Q) ∈ I)

include h hb

section
variable (hc : HasUniqueContinuation I)
include hc

/-- Forgetting the rest of the path identifies the non-final cuts with outgoing arrows. -/
noncomputable def beforeEquiv (i : Q) :
    Before I i ≃ (Σ j : Q, i ⟶ j) := by
  apply Equiv.ofBijective Sigma.fst
  constructor
  · rintro ⟨b, p⟩ ⟨c, q⟩ (he : b = c)
    subst c
    exact congrArg (Sigma.mk b) (Subtype.ext
      ((existsUnique_isMaximalPath_append_cons h hb hc ⟨i, b.1, b.2⟩).unique p.property q.property))
  · intro b
    obtain ⟨p, hp, _⟩ := existsUnique_isMaximalPath_append_cons h hb hc ⟨i, b.1, b.2⟩
    exact ⟨⟨b, p, hp⟩, rfl⟩

@[simp]
theorem beforeEquiv_apply (x : Before I i) :
    beforeEquiv h hb hc i x = x.1 := (rfl)

@[simp]
theorem beforeEquiv_symm_apply_fst (b : Σ j : Q, i ⟶ j) :
    ((beforeEquiv h hb hc i).symm b).1 = b := by
  rw [← beforeEquiv_apply h hb hc, Equiv.apply_symm_apply]

end

section
variable (hp : HasUniquePredecessor I)
include hp

/-- With unique predecessors, final cuts identify with incoming arrows without a successor. -/
noncomputable def endingEquiv (i : Q) :
    Ending I i ≃ {a : Σ j : Q, j ⟶ i //
      ∀ b : Σ j : Q, i ⟶ j, ¬ Permitted I ⟨a.1, i, a.2⟩ ⟨i, b.1, b.2⟩} := by
  refine Equiv.ofBijective (fun p => ⟨p.1, forall_not_permitted_iff.mpr
    ((isMaximalPath_iff_isMaximalChain h).mp p.2.property).not_rel_of_append_singleton⟩) ?_
  constructor
  · rintro ⟨a, p⟩ ⟨c, q⟩ he
    obtain rfl : a = c := congrArg Subtype.val he
    have ha := forall_not_permitted_iff.mpr
      ((isMaximalPath_iff_isMaximalChain h).mp p.property).not_rel_of_append_singleton
    exact congrArg (Sigma.mk a) (Subtype.ext
      ((existsUnique_isMaximalPath_append_singleton h hb hp ha).unique p.property q.property))
  · rintro ⟨a, ha⟩
    obtain ⟨l, hl, _⟩ := existsUnique_isMaximalPath_append_singleton h hb hp ha
    exact ⟨⟨a, l, hl⟩, rfl⟩

@[simp]
theorem endingEquiv_apply_val (x : Ending I i) :
    (endingEquiv h hb hp i x).val = x.1 := (rfl)

@[simp]
theorem endingEquiv_symm_apply_fst (a : {a : Σ j : Q, j ⟶ i //
    ∀ b : Σ j : Q, i ⟶ j, ¬ Permitted I ⟨a.1, i, a.2⟩ ⟨i, b.1, b.2⟩}) :
    ((endingEquiv h hb hp i).symm a).1 = a.val := by
  rw [← endingEquiv_apply_val h hb hp, Equiv.apply_symm_apply]

end

/-- A vertex lies on no maximal path precisely when it is isolated. -/
theorem isEmpty_occurrence_iff (i : Q) :
    IsEmpty (Occurrence I i) ↔ IsEmpty (Σ j : Q, j ⟶ i) ∧ IsEmpty (Σ j : Q, i ⟶ j) := by
  constructor
  · intro hn
    have bound := exists_length_le_of_isChain_permitted h hb
    refine (Relation.isEmpty_sum_unrelated_iff (fun (a : Σ j : Q, j ⟶ i) (b : Σ j : Q, i ⟶ j) =>
      Permitted I ⟨a.1, i, a.2⟩ ⟨i, b.1, b.2⟩)).mp ⟨?_⟩
    rintro (b | ⟨a, ha⟩)
    · obtain ⟨p, hp⟩ := exists_isMaximalChain_append_cons bound ⟨i, b.1, b.2⟩
      exact hn.false (.inl ⟨b, p, (isMaximalPath_iff_isMaximalChain h).mpr hp⟩)
    · obtain ⟨l, hl⟩ := exists_isMaximalChain_append_singleton bound
        (forall_not_permitted_iff.mp ha)
      exact hn.false (.inr ⟨a, l, (isMaximalPath_iff_isMaximalChain h).mpr hl⟩)
  · rintro ⟨hi, ho⟩
    constructor
    rintro (⟨b, _⟩ | ⟨a, _⟩)
    · exact ho.false b
    · exact hi.false a

end

variable [CommRing k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- Each vertex is visited at most twice, counting all positions with multiplicity. -/
theorem card_occurrence_le_two (h : IsGentlePresentation I) (i : Q) :
    ENat.card (Occurrence I i) ≤ 2 := by
  rcases subsingleton_or_nontrivial k with hs | hs
  · have hn (l) (hl : IsMaximalPath I l) : False := by
      obtain ⟨⟨p, hp⟩, _⟩ := survives_iff.mp hl.survives
      apply hp
      rw [ofPath_eq_single, hs.elim (1 : k) 0, single_zero]
      exact I.zero_mem
    have he : IsEmpty (Occurrence I i) := by
      constructor
      rintro (⟨_, p⟩ | ⟨_, p⟩) <;> exact hn _ p.property
    exact le_of_eq_of_le ((ENat.card_eq_zero_iff_empty _).mpr he) (by simp)
  have hb := h.isSpecialBiserialPresentation.hasTwoBranches
  have hq := h.isQuadraticMonomial
  have hn := h.isSpecialBiserialPresentation.isAdmissibleIdeal.exists_ofPath_mem
  have hc := h.isSpecialBiserialPresentation.hasUniqueContinuation
  rw [ENat.card_congr (Equiv.sumCongr (beforeEquiv hq hn hc i)
    (endingEquiv hq hn hc.predecessor i))]
  apply Relation.card_sum_unrelated_le_two (fun (a : Σ j : Q, j ⟶ i) (b : Σ j : Q, i ⟶ j) =>
    Permitted I ⟨a.1, i, a.2⟩ ⟨i, b.1, b.2⟩) (hb.incoming i) (hb.outgoing i)
  · intro a
    exact (Equiv.subtypeEquivRight fun b : Σ j : Q, i ⟶ j =>
      not_permitted_iff I I.zero_mem (a := ⟨a.1, i, a.2⟩)
        (b := ⟨i, b.1, b.2⟩)).subsingleton_congr.mpr
        (h.forbiddenSuccessor a.2)
  · intro b
    exact (Equiv.subtypeEquivRight fun a : Σ j : Q, j ⟶ i =>
      not_permitted_iff I I.zero_mem (a := ⟨a.1, i, a.2⟩)
        (b := ⟨i, b.1, b.2⟩)).subsingleton_congr.mpr
        (h.forbiddenPredecessor b.2)

/-- The perfect matching that pairs the two half-edges over each vertex of the quiver. -/
noncomputable def HalfEdge.rev (h : IsGentlePresentation I) : PerfectMatching (HalfEdge I) := by
  refine PerfectMatching.ofInvolutive
    (f := fun x => ⟨x.1, partner (card_padded (card_occurrence_le_two h x.1)) x.2⟩) ?_ ?_
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) (partner_partner (card_padded (card_occurrence_le_two h i)) x)
  · intro x he
    exact partner_ne (card_padded (card_occurrence_le_two h x.1)) x.2
      (eq_of_heq (Sigma.mk.inj he).2)

/-- The partner over a vertex is the other element of its padded fibre. -/
@[simp]
theorem HalfEdge.rev_apply (h : IsGentlePresentation I) (x : HalfEdge I) :
    (HalfEdge.rev h).val x =
      ⟨x.1, partner (card_padded (card_occurrence_le_two h x.1)) x.2⟩ := by
  unfold HalfEdge.rev
  exact PerfectMatching.ofInvolutive_apply _ _ x

theorem HalfEdge.rev_fst (h : IsGentlePresentation I) (x : HalfEdge I) :
    ((HalfEdge.rev h).val x).1 = x.1 := by simp

end TauCeti.PathAlgebra.Gentle
