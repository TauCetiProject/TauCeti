/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finite.Incidence
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Paths

/-!
# Vertex occurrences in the maximal paths of a gentle algebra

We follow Schroll, *Brauer graph algebras*, §3 (arXiv:1612.00061), in the construction
of the graph of a gentle algebra. A position is either immediately before an arrow
or at the end of a positive-length maximal path. The former positions correspond
to outgoing arrows and the latter to incoming arrows without a permitted successor.
This counts the two ends of a maximal loop separately.

The completed positions over each vertex are the two half-edges of one graph edge.
-/

public section

namespace TauCeti.PathAlgebra.Gentle

universe u v w

open List Incidence

variable {Q : Type u} [Quiver.{v} Q] [Finite Q] {k : Type w}

section
variable [Semiring k] {I : Ideal (pathAlgebra k Q)}

variable (I) (i : Q)

/-- A non-final cut of a maximal path at vertex `i`, indexed by the next arrow. -/
abbrev Before :=
  Σ b : Σ j : Q, i ⟶ j, {p : List (Quiver.Total Q) × List (Quiver.Total Q) //
    IsMaximalPath I (p.1 ++ ⟨i, b.1, b.2⟩ :: p.2)}

/-- A final cut at `i`, indexed by the last arrow. -/
abbrev Ending :=
  Σ a : Σ j : Q, j ⟶ i, {l : List (Quiver.Total Q) // IsMaximalPath I (l ++ [⟨a.1, i, a.2⟩])}

/-- All visits to `i` on maximal paths of positive length, including both endpoints. -/
abbrev Occurrence := Before I i ⊕ Ending I i

/-- The local continuation test at `i`. -/
def Continues (a : Σ j : Q, j ⟶ i) (b : Σ j : Q, i ⟶ j) : Prop :=
  ofArrow b.2 * ofArrow a.2 ∉ I

variable {I i}

/-- The two half-edges of each quiver vertex, with formal trivial paths filling the gaps. -/
abbrev HalfEdge (I : Ideal (pathAlgebra k Q)) := Σ i : Q, Padded (Occurrence I i)

theorem continues_iff {a : Σ j : Q, j ⟶ i} {b : Σ j : Q, i ⟶ j} :
    Continues I i a b ↔ ofArrow b.2 * ofArrow a.2 ∉ I := Iff.rfl

theorem Continues.of_notMem {a : Σ j : Q, j ⟶ i} {b : Σ j : Q, i ⟶ j}
    (h : ofArrow b.2 * ofArrow a.2 ∉ I) : Continues I i a b := h

theorem Continues.notMem {a : Σ j : Q, j ⟶ i} {b : Σ j : Q, i ⟶ j}
    (h : Continues I i a b) : ofArrow b.2 * ofArrow a.2 ∉ I := h

/-- An incoming arrow is terminal exactly when no total arrow can follow it. -/
theorem terminal_iff {a : Σ j : Q, j ⟶ i} :
    (∀ b, ¬ Continues I i a b) ↔ ∀ b, ¬ Permitted I ⟨a.1, i, a.2⟩ b := by
  constructor
  · rintro h ⟨j, t, b⟩ hab
    obtain ⟨he, hb⟩ := (permitted_iff I).mp hab
    obtain rfl : i = j := he
    exact h ⟨t, b⟩ hb
  · exact fun h b hb => h ⟨i, b.1, b.2⟩ (Permitted.mk I rfl hb)

end

section
variable [Ring k] [Nontrivial k] {I : Ideal (pathAlgebra k Q)} {i : Q}
variable (h : IsQuadraticMonomial I)
    (hb : ∃ n, ∀ p : Quiver.TotalPath Q, n ≤ p.2.2.length → (ofPath p : pathAlgebra k Q) ∈ I)
    (hc : HasUniqueContinuation I)

include h hb hc

/-- An incoming arrow ends a unique maximal path if it has no permitted successor. -/
theorem existsUnique_ending
    {a : Σ j : Q, j ⟶ i} (ha : ∀ b, ¬ Continues I i a b) :
    ∃! l, IsMaximalPath I (l ++ [⟨a.1, i, a.2⟩]) := by
  obtain ⟨⟨l, r⟩, hp, hu⟩ := existsUnique_maximalPath h hb hc ⟨a.1, i, a.2⟩
  cases r with
  | nil => exact ⟨l, hp, fun m hm => congrArg Prod.fst (hu (m, []) hm)⟩
  | cons b r =>
    have hc := ((isMaximalPath_iff h).mp hp).isChain
    exact (terminal_iff.mp ha b (List.isChain_split.mp hc).2.rel).elim

/-- Forgetting the rest of the path identifies the non-final cuts with outgoing arrows. -/
noncomputable def beforeEquiv (i : Q) :
    Before I i ≃ (Σ j : Q, i ⟶ j) := by
  apply Equiv.ofBijective Sigma.fst
  constructor
  · rintro ⟨b, p⟩ ⟨c, q⟩ (he : b = c)
    subst c
    exact congrArg (Sigma.mk b) (Subtype.ext
      ((existsUnique_maximalPath h hb hc ⟨i, b.1, b.2⟩).unique p.property q.property))
  · intro b
    obtain ⟨p, hp, _⟩ := existsUnique_maximalPath h hb hc ⟨i, b.1, b.2⟩
    exact ⟨⟨b, p, hp⟩, rfl⟩

@[simp]
theorem beforeEquiv_apply (x : Before I i) :
    beforeEquiv h hb hc i x = x.1 := (rfl)

/-- Final cuts identify with the incoming arrows that have no successor. -/
noncomputable def endingEquiv (i : Q) :
    Ending I i ≃ {a // ∀ b, ¬ Continues I i a b} := by
  refine Equiv.ofBijective (fun p => ⟨p.1, terminal_iff.mpr (maximal_end
    ((isMaximalPath_iff h).mp p.2.property))⟩) ?_
  constructor
  · rintro ⟨a, p⟩ ⟨c, q⟩ he
    obtain rfl : a = c := congrArg Subtype.val he
    have ha := terminal_iff.mpr (maximal_end
      ((isMaximalPath_iff h).mp p.property))
    exact congrArg (Sigma.mk a) (Subtype.ext ((existsUnique_ending h hb hc ha).unique
      p.property q.property))
  · rintro ⟨a, ha⟩
    obtain ⟨l, hl, _⟩ := existsUnique_ending h hb hc ha
    exact ⟨⟨a, l, hl⟩, rfl⟩

@[simp]
theorem endingEquiv_apply_val (x : Ending I i) :
    (endingEquiv h hb hc i x).val = x.1 := (rfl)

/-- A vertex lies on no maximal path precisely when it is isolated. -/
theorem isEmpty_occurrence_iff (i : Q) :
    IsEmpty (Occurrence I i) ↔ IsEmpty (Σ j : Q, j ⟶ i) ∧ IsEmpty (Σ j : Q, i ⟶ j) := by
  rw [← isEmpty_incidence_iff (Continues I i)]
  exact (Equiv.sumCongr (beforeEquiv h hb hc i) (endingEquiv h hb hc i)).isEmpty_congr

end

variable [CommRing k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- Each vertex is visited at most twice, counting all positions with multiplicity. -/
theorem card_occurrence_le_two (h : IsGentlePresentation I) (i : Q) :
    ENat.card (Occurrence I i) ≤ 2 := by
  rcases subsingleton_or_nontrivial k with hs | hs
  · have hn (l) (hl : IsMaximalPath I l) : False := by
      obtain ⟨s, t, p, _, hp⟩ := survives_iff_exists_path.mp hl.survives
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
  rw [ENat.card_congr (Equiv.sumCongr (beforeEquiv hq hn hc i) (endingEquiv hq hn hc i))]
  apply card_incidence_le_two (Continues I i) (hb.incoming i) (hb.outgoing i)
  · intro a
    simp only [Continues, not_not]
    exact h.forbiddenSuccessor a.2
  · intro b
    simp only [Continues, not_not]
    exact h.forbiddenPredecessor b.2

/-- Pair the two half-edges over each vertex of the quiver. -/
noncomputable def flip (h : IsGentlePresentation I) (x : HalfEdge I) : HalfEdge I :=
  ⟨x.1, partner (card_occurrence_le_two h x.1) x.2⟩

@[simp]
theorem flip_fst (h : IsGentlePresentation I) (x : HalfEdge I) : (flip h x).1 = x.1 := (rfl)

/-- Swapping the two half-edges twice recovers the original position. -/
@[simp]
theorem flip_involutive (h : IsGentlePresentation I) : Function.Involutive (flip h) := by
  rintro ⟨i, x⟩
  exact congrArg (Sigma.mk i) (partner_involutive (card_occurrence_le_two h i) x)

/-- Even the two ends of a loop give distinct half-edges. -/
@[simp]
theorem flip_ne (h : IsGentlePresentation I) (x : HalfEdge I) : flip h x ≠ x := by
  rintro he
  exact partner_ne (card_occurrence_le_two h x.1) x.2 (eq_of_heq (Sigma.mk.inj he).2)

@[simp]
theorem flip_flip (h : IsGentlePresentation I) (x : HalfEdge I) : flip h (flip h x) = x :=
  flip_involutive h x

end TauCeti.PathAlgebra.Gentle
