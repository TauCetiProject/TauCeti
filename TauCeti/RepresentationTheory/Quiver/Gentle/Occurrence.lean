/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finite.Incidence
public import TauCeti.Data.List.Maximal.Chain
public import TauCeti.RepresentationTheory.Quiver.Gentle.Paths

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

open _root_.Quiver.Path List Incidence

variable {Q : Type u} [Quiver.{v} Q] [Finite Q] {k : Type w}

section
variable [Semiring k] {I : Ideal (pathAlgebra k Q)}

/-- Unique continuation determines the next letter, including its endpoint. -/
theorem permitted_right_unique (h : HasUniqueSuccessor I) :
    ∀ a b c, Permitted I a b → Permitted I a c → b = c := by
  rintro ⟨i, j, a⟩ ⟨m, n, b⟩ ⟨s, t, c⟩ ⟨he, hb⟩ ⟨hf, hc⟩
  obtain rfl : j = m := he
  obtain rfl : j = s := hf
  exact congrArg (fun x => (⟨j, x⟩ : Letter Q))
    (congrArg Subtype.val ((h a).elim ⟨⟨n, b⟩, hb⟩ ⟨⟨t, c⟩, hc⟩))

/-- Unique continuation backwards determines the preceding letter. -/
theorem permitted_left_unique (h : HasUniquePredecessor I) :
    ∀ a b c, Permitted I b a → Permitted I c a → b = c := by
  rintro ⟨i, j, a⟩ ⟨m, n, b⟩ ⟨s, t, c⟩ ⟨he, hb⟩ ⟨hf, hc⟩
  obtain rfl : n = i := he
  obtain rfl : t = n := hf
  exact congrArg (fun x : Σ u : Q, u ⟶ t => (⟨x.1, t, x.2⟩ : Letter Q))
    (congrArg Subtype.val ((h a).elim ⟨⟨m, b⟩, hb⟩ ⟨⟨s, c⟩, hc⟩))

variable (I)

/-- A word realised by a path with nonzero image in the quotient. -/
@[expose] def Survives (l : List (Letter Q)) : Prop :=
  ∃ (i j : Q) (p : _root_.Quiver.Path i j), word p = l ∧
    (ofPath ⟨i, j, p⟩ : pathAlgebra k Q) ∉ I

/-- A positive-length surviving path maximal at both ends, written in traversal order. -/
@[expose] def IsMaximalPath (l : List (Letter Q)) : Prop :=
  l ≠ [] ∧ Survives I l ∧ (∀ a, ¬ Survives I (a :: l)) ∧ (∀ a, ¬ Survives I (l ++ [a]))

end

section
variable [Ring k] {I : Ideal (pathAlgebra k Q)}

theorem survives_iff [Nontrivial k] (h : IsQuadraticMonomial I) {l : List (Letter Q)}
    (hl : l ≠ []) : Survives I l ↔ l.IsChain (Permitted I) := by
  constructor
  · have : I.IsTwoSided := by rw [h.eq_span]; infer_instance
    rintro ⟨i, j, p, rfl, hp⟩
    exact isChain_of_notMem hp
  · intro hc
    obtain _ | ⟨a, l⟩ := l
    · contradiction
    obtain ⟨j, p, he⟩ := exists_path_of_isChain I hc
    exact ⟨_, j, p, he, notMem_of_isChain h (he.symm ▸ hc)⟩

/-- Test maximality using only adjacent arrows. -/
theorem isMaximalPath_iff [Nontrivial k] (h : IsQuadraticMonomial I) {l : List (Letter Q)} :
    IsMaximalPath I l ↔ IsMaximalChain (Permitted I) l := by
  unfold IsMaximalPath IsMaximalChain
  refine and_congr_right fun hl => ?_
  have hr (a : Letter Q) := survives_iff h (show l ++ [a] ≠ [] by simp)
  simp only [survives_iff h hl, survives_iff h (List.cons_ne_nil _ _), hr]

/-- Every arrow occurs exactly once among maximal surviving paths. The two parts of
the split specify the position, so even repetition on a single path is excluded. -/
theorem existsUnique_maximalPath [Nontrivial k] (h : IsQuadraticMonomial I)
    (hb : ∃ n, ∀ p : Quiver.TotalPath Q, n ≤ p.2.2.length → (ofPath p : pathAlgebra k Q) ∈ I)
    (hc : HasUniqueContinuation I) (a : Letter Q) :
    ∃! p : List (Letter Q) × List (Letter Q), IsMaximalPath I (p.1 ++ a :: p.2) := by
  simp only [isMaximalPath_iff h]
  exact existsUnique_split (chain_bounded h hb) (permitted_right_unique hc.successor)
    (permitted_left_unique hc.predecessor) a

end

variable [CommRing k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

private theorem unique_split [Nontrivial k] (h : IsGentlePresentation I) (a : Letter Q) :
    ∃! p : List (Letter Q) × List (Letter Q), IsMaximalPath I (p.1 ++ a :: p.2) :=
  existsUnique_maximalPath h.isQuadraticMonomial
    h.isSpecialBiserialPresentation.isAdmissibleIdeal.exists_ofPath_mem
    h.isSpecialBiserialPresentation.hasUniqueContinuation a

variable (I) (i : Q)

/-- A non-final cut of a maximal path at vertex `i`, indexed by the next arrow. -/
abbrev Before :=
  Σ b : Σ j : Q, i ⟶ j, {p : List (Letter Q) × List (Letter Q) //
    IsMaximalPath I (p.1 ++ ⟨i, b⟩ :: p.2)}

/-- A final cut at `i`, indexed by the last arrow. -/
abbrev Ending :=
  Σ a : Σ j : Q, j ⟶ i, {l : List (Letter Q) // IsMaximalPath I (l ++ [⟨a.1, i, a.2⟩])}

/-- All visits to `i` on maximal paths of positive length, including both endpoints. -/
abbrev Occurrence := Before I i ⊕ Ending I i

/-- The local continuation test at `i`. -/
@[expose] def Continues (a : Σ j : Q, j ⟶ i) (b : Σ j : Q, i ⟶ j) : Prop :=
  ofArrow b.2 * ofArrow a.2 ∉ I

variable {I i}

omit [I.IsTwoSided] in
private theorem terminal_iff {a : Σ j : Q, j ⟶ i} :
    (∀ b, ¬ Continues I i a b) ↔ ∀ b, ¬ Permitted I ⟨a.1, i, a.2⟩ b := by
  constructor
  · rintro h ⟨j, b⟩ ⟨he, hb⟩
    obtain rfl : i = j := he
    exact h b hb
  · exact fun h b hb => h ⟨i, b⟩ ⟨rfl, hb⟩

/-- An incoming arrow ends a unique maximal path if it has no permitted successor. -/
theorem existsUnique_ending [Nontrivial k] (h : IsGentlePresentation I)
    {a : Σ j : Q, j ⟶ i} (ha : ∀ b, ¬ Continues I i a b) :
    ∃! l, IsMaximalPath I (l ++ [⟨a.1, i, a.2⟩]) := by
  obtain ⟨⟨l, r⟩, hp, hu⟩ := unique_split h ⟨a.1, i, a.2⟩
  cases r with
  | nil => exact ⟨l, hp, fun m hm => congrArg Prod.fst (hu (m, []) hm)⟩
  | cons b r =>
    have hc := ((isMaximalPath_iff h.isQuadraticMonomial).mp hp).2.1
    exact (terminal_iff.mp ha b (List.isChain_split.mp hc).2.rel).elim

/-- Forgetting the rest of the path identifies the non-final cuts with outgoing arrows. -/
noncomputable def beforeEquiv [Nontrivial k] (h : IsGentlePresentation I) (i : Q) :
    Before I i ≃ (Σ j : Q, i ⟶ j) := by
  apply Equiv.ofBijective Sigma.fst
  constructor
  · rintro ⟨b, p⟩ ⟨c, q⟩ (he : b = c)
    subst c
    exact congrArg (Sigma.mk b) (Subtype.ext
      ((unique_split h ⟨i, b⟩).unique p.property q.property))
  · intro b
    obtain ⟨p, hp, _⟩ := unique_split h ⟨i, b⟩
    exact ⟨⟨b, p, hp⟩, rfl⟩

@[simp]
theorem beforeEquiv_apply [Nontrivial k] (h : IsGentlePresentation I) (x : Before I i) :
    beforeEquiv h i x = x.1 := (rfl)

/-- Final cuts identify with the incoming arrows that have no successor. -/
noncomputable def endingEquiv [Nontrivial k] (h : IsGentlePresentation I) (i : Q) :
    Ending I i ≃ {a // ∀ b, ¬ Continues I i a b} := by
  refine Equiv.ofBijective (fun p => ⟨p.1, terminal_iff.mpr (maximal_end
    ((isMaximalPath_iff h.isQuadraticMonomial).mp p.2.property))⟩) ?_
  constructor
  · rintro ⟨a, p⟩ ⟨c, q⟩ he
    obtain rfl : a = c := congrArg Subtype.val he
    have ha := terminal_iff.mpr (maximal_end
      ((isMaximalPath_iff h.isQuadraticMonomial).mp p.property))
    exact congrArg (Sigma.mk a) (Subtype.ext ((existsUnique_ending h ha).unique
      p.property q.property))
  · rintro ⟨a, ha⟩
    obtain ⟨l, hl, _⟩ := existsUnique_ending h ha
    exact ⟨⟨a, l, hl⟩, rfl⟩

@[simp]
theorem endingEquiv_apply_val [Nontrivial k] (h : IsGentlePresentation I) (x : Ending I i) :
    (endingEquiv h i x).val = x.1 := (rfl)

/-- A vertex lies on no maximal path precisely when it is isolated. -/
theorem isEmpty_occurrence_iff [Nontrivial k] (h : IsGentlePresentation I) (i : Q) :
    IsEmpty (Occurrence I i) ↔ IsEmpty (Σ j : Q, j ⟶ i) ∧ IsEmpty (Σ j : Q, i ⟶ j) := by
  rw [← isEmpty_incidence_iff (Continues I i)]
  exact (Equiv.sumCongr (beforeEquiv h i) (endingEquiv h i)).isEmpty_congr

/-- Each vertex is visited at most twice, counting all positions with multiplicity. -/
theorem card_occurrence_le_two (h : IsGentlePresentation I) (i : Q) :
    ENat.card (Occurrence I i) ≤ 2 := by
  rcases subsingleton_or_nontrivial k with hs | hs
  · have hn (l) (hl : IsMaximalPath I l) : False := by
      obtain ⟨s, t, p, _, hp⟩ := hl.2.1
      apply hp
      rw [ofPath_eq_single, hs.elim (1 : k) 0, single_zero]
      exact I.zero_mem
    have he : IsEmpty (Occurrence I i) := by
      constructor
      rintro (⟨_, p⟩ | ⟨_, p⟩) <;> exact hn _ p.property
    exact le_of_eq_of_le ((ENat.card_eq_zero_iff_empty _).mpr he) (by simp)
  have hb := h.isSpecialBiserialPresentation.hasTwoBranches
  rw [ENat.card_congr (Equiv.sumCongr (beforeEquiv h i) (endingEquiv h i))]
  apply card_incidence_le_two (Continues I i) (hb.incoming i) (hb.outgoing i)
  · intro a
    simp only [Continues, not_not]
    exact h.forbiddenSuccessor a.2
  · intro b
    simp only [Continues, not_not]
    exact h.forbiddenPredecessor b.2

/-- The two half-edges of each quiver vertex, with formal trivial paths filling the gaps. -/
abbrev HalfEdge (I : Ideal (pathAlgebra k Q)) := Σ i : Q, Padded (Occurrence I i)

/-- Pair the two half-edges over each vertex of the quiver. -/
noncomputable def flip (h : IsGentlePresentation I) (x : HalfEdge I) : HalfEdge I :=
  ⟨x.1, partner (card_occurrence_le_two h x.1) x.2⟩

@[simp]
theorem flip_fst (h : IsGentlePresentation I) (x : HalfEdge I) : (flip h x).1 = x.1 := (rfl)

/-- Swapping the two half-edges twice recovers the original position. -/
theorem flip_involutive (h : IsGentlePresentation I) : Function.Involutive (flip h) := by
  rintro ⟨i, x⟩
  exact congrArg (Sigma.mk i) (partner_involutive (card_occurrence_le_two h i) x)

/-- Even the two ends of a loop give distinct half-edges. -/
theorem flip_ne (h : IsGentlePresentation I) (x : HalfEdge I) : flip h x ≠ x := by
  rintro he
  exact partner_ne (card_occurrence_le_two h x.1) x.2 (eq_of_heq (Sigma.mk.inj he).2)

end TauCeti.PathAlgebra.Gentle
