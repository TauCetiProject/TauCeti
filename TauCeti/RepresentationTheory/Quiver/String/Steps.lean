/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Quiver.Path.Position
public import TauCeti.RepresentationTheory.Quiver.String.Basic

/-!
# Arrow steps between positions of a string

Each letter gives a directed edge between the two adjacent cuts, pointing to the
right for a positive letter and to the left for an inverse letter. Reduction ensures
that an arrow has at most one destination from a given position. A directed walk
cannot change direction, so the path it spells occurs directly or inversely.
-/

public section

namespace TauCeti.PathAlgebra.Position

open _root_.Quiver
open _root_.Quiver.Path (Position)
open _root_.Quiver.Path
open _root_.Quiver.Path.Position

universe u v t

variable {Q : Type u} [Quiver.{v} Q] {a b : Symmetrify Q}
variable {w : Path a b} {x y z : Position w} {i j m : Q} {e : i ⟶ j}

/-- An arrow goes forward across its positive letter or backward across its inverse. -/
def Step (e : i ⟶ j) (x y : Position w) : Prop :=
  Segment e.toPos.toPath x y ∨ Segment e.toNeg.toPath y x

theorem step_iff : Step e x y ↔ Segment e.toPos.toPath x y ∨ Segment e.toNeg.toPath y x :=
  Iff.rfl

/-- A directed walk spelling a path of the original quiver. -/
inductive Walk : ∀ {i j : Q}, Path i j → Position w → Position w → Prop
  | nil {i : Q} {x : Position w} (h : x.vertex = i) : Walk (Path.nil : Path i i) x x
  | cons {i j m : Q} {p : Path i j} {e : j ⟶ m} {x y z : Position w}
      (hp : Walk p x y) (he : Step e y z) : Walk (p.cons e) x z

/-- At a positive occurrence the step goes from the cut before the letter to the next cut. -/
theorem Step.positive (l : Path a (Symmetrify.of.obj i)) (r : Path (Symmetrify.of.obj j) b)
    (h : (l.cons e.toPos).comp r = w) :
    Step (w := w) e
      ⟨i, l, e.toPos.toPath.comp r, (Path.comp_assoc l e.toPos.toPath r).symm.trans h⟩
      ⟨j, l.cons e.toPos, r, h⟩ :=
  -- Composing `l` with `e.toPos.toPath` reduces to `l.cons e.toPos` in both the word and cut.
  Or.inl (segment_iff.mpr ⟨l, r, h, rfl, rfl⟩)

/-- At an inverse occurrence the step goes from the cut after the letter to the previous cut. -/
theorem Step.negative (l : Path a (Symmetrify.of.obj j)) (r : Path (Symmetrify.of.obj i) b)
    (h : (l.cons e.toNeg).comp r = w) :
    Step (w := w) e
      ⟨i, l.cons e.toNeg, r, h⟩
      ⟨j, l, e.toNeg.toPath.comp r, (Path.comp_assoc l e.toNeg.toPath r).symm.trans h⟩ :=
  -- Likewise `l.comp e.toNeg.toPath` reduces to `l.cons e.toNeg` in the word and source cut.
  Or.inr (segment_iff.mpr ⟨l, r, h, rfl, rfl⟩)

/-- Trivial words admit no arrow steps. -/
theorem Step.length_pos (h : Step e x y) : 0 < w.length := by
  rcases h with h | h
  · exact (Path.length_toPath e.toPos).symm.le.trans h.isInfix.length_le
  · exact (Path.length_toPath e.toNeg).symm.le.trans h.isInfix.length_le

theorem Step.source (h : Step e x y) : x.vertex = i :=
  h.elim Segment.source Segment.target

theorem Step.target (h : Step e x y) : y.vertex = j :=
  h.elim Segment.target Segment.source

private theorem reverse_toPos (e : i ⟶ j) : e.toPos.toPath.reverse = e.toNeg.toPath :=
  (Path.reverse_toPath e.toPos).trans
    (congrArg (fun f ↦ f.toPath) (symmetrify_reverse e.toPos))

private theorem reverse_toNeg (e : i ⟶ j) : e.toNeg.toPath.reverse = e.toPos.toPath :=
  (Path.reverse_toPath e.toNeg).trans
    (congrArg (fun f ↦ f.toPath) (symmetrify_reverse e.toNeg))

theorem Step.reverse (h : Step e x y) : Step e x.reverse y.reverse := by
  rcases h with h | h
  · right
    rw [← reverse_toPos]
    exact h.reverse
  · left
    rw [← reverse_toNeg]
    exact h.reverse

@[simp]
theorem step_reverse_iff : Step e x.reverse y.reverse ↔ Step e x y := by
  refine ⟨fun h ↦ ?_, Step.reverse⟩
  rcases h with h | h
  · rw [← reverse_toNeg] at h
    exact Or.inr (Segment.of_reverse h)
  · rw [← reverse_toPos] at h
    exact Or.inl (Segment.of_reverse h)

/-- At each position an arrow has at most one destination. This condition
does not involve a choice of coefficients or relations. -/
def _root_.Quiver.Path.HasUniqueSteps (w : Path a b) : Prop :=
  ∀ ⦃i j : Q⦄ ⦃e : i ⟶ j⦄ ⦃x y z : Position w⦄, Step e x y → Step e x z → y = z

/-- Unfold uniqueness of destinations for steps with a common source and label. -/
theorem _root_.Quiver.Path.hasUniqueSteps_iff : HasUniqueSteps w ↔
    ∀ ⦃i j : Q⦄ ⦃e : i ⟶ j⦄ ⦃x y z : Position w⦄, Step e x y → Step e x z → y = z :=
  Iff.rfl

theorem _root_.Quiver.Path.HasUniqueSteps.eq (hw : HasUniqueSteps w)
    (h : Step e x y) (g : Step e x z) :
    y = z := hw h g

/-- Reversal preserves uniqueness of destinations. -/
theorem _root_.Quiver.Path.HasUniqueSteps.reverse (hw : HasUniqueSteps w) :
    HasUniqueSteps w.reverse := by
  intro i j e x y z
  obtain ⟨x, rfl⟩ := (reverseEquiv w).surjective x
  obtain ⟨y, rfl⟩ := (reverseEquiv w).surjective y
  obtain ⟨z, rfl⟩ := (reverseEquiv w).surjective z
  simp only [reverseEquiv_apply, step_reverse_iff]
  exact fun h g => congrArg Quiver.Path.Position.reverse (hw h g)

variable {k : Type t} [Semiring k] [Finite Q] {I : Ideal (pathAlgebra k Q)}

private theorem no_cancellation (hw : IsString I w)
    (h : Segment e.toPos.toPath x y) (g : Segment e.toNeg.toPath z x) : False :=
  -- Reversal in the doubled quiver is Sum.swap, so the reverse of e.toNeg is e.toPos.
  hw.reduced e.toNeg (g.comp h).isInfix

/-- On a string, each arrow has at most one destination from each position. -/
theorem _root_.TauCeti.PathAlgebra.IsString.hasUniqueSteps (hw : IsString I w) :
    HasUniqueSteps w := by
  intro i j e x y z h g
  apply ext_length
  rcases h with h | h <;> rcases g with g | g
  · exact h.left_length_eq.trans g.left_length_eq.symm
  · exact (no_cancellation hw h g).elim
  · exact (no_cancellation hw g h).elim
  · exact Nat.add_right_cancel (h.left_length_eq.symm.trans g.left_length_eq)

section

omit [Finite Q]

private theorem cannot_turn {p : Path i j} {e : j ⟶ m}
    (h : Segment (Symmetrify.of.mapPath p) x y) (g : Segment e.toNeg.toPath z y)
    (hn : p.length ≠ 0) : False := by
  cases p with
  | nil => exact hn rfl
  | @cons v _ p f =>
    obtain ⟨l, r, h₁, -, rfl⟩ := segment_iff.mp h
    obtain ⟨l', r', h₂, -, he⟩ := segment_iff.mp g
    -- Inject the position equality before rewriting, since the proof field depends on the paths.
    -- On the left, mapPath on cons maps f to f.toPos by Symmetrify.of.map, and comp
    -- pushes through cons. On the right, comp with toPath reduces to appending e.toNeg.
    have h' : (l.comp (Symmetrify.of.mapPath p)).cons f.toPos = l'.cons e.toNeg := by
      injection he
    have hv := Path.obj_eq_of_cons_eq_cons h'
    -- Identify the vertices of the doubled quiver with those of the original quiver.
    change v = m at hv
    subst m
    have bad : f.toPos = e.toNeg := eq_of_heq (Path.hom_heq_of_cons_eq_cons h')
    cases bad

private theorem extend {p : Path i j} {e : j ⟶ m}
    (h : Segment (Symmetrify.of.mapPath p) x y) (g : Step e y z) (hn : p.length ≠ 0) :
    Segment (Symmetrify.of.mapPath (p.cons e)) x z := by
  rcases g with g | g
  -- Mapping a cons appends the image arrow, and `of.map e` reduces to `e.toPos`.
  · exact h.comp g
  · exact (cannot_turn h g hn).elim

/-- A walk traverses the interval either directly or in the reversed word. -/
theorem Walk.segment_or_segment_reverse {p : Path i j} (h : Walk p x y) :
    Segment (Symmetrify.of.mapPath p) x y ∨
      Segment (Symmetrify.of.mapPath p) x.reverse y.reverse := by
  induction h with
  | @nil x hx =>
    subst i
    exact Or.inl (segment_iff.mpr ⟨x.left, x.right, x.eq_comp, ext_length rfl, ext_length rfl⟩)
  | @cons j m p e x y z hp he ih =>
    by_cases h : p.length = 0
    · cases hp with
      | nil =>
        rcases he with he | he
        -- The mapped singleton reduces to `e.toPos.toPath`. Reversing the negative singleton
        -- gives the same path because reversal in the doubled quiver swaps the two summands.
        · exact Or.inl he
        · exact Or.inr he.reverse
      | cons => simp at h
    · exact ih.imp (fun g => extend g he h) (fun g => extend g he.reverse h)

end

/-- The path spelled by a nonempty walk on a string survives its relations. -/
theorem Walk.notMem {p : Path i j} (h : Walk p x y) (hw : IsString I w) (hn : p.length ≠ 0) :
    (ofPath ⟨i, j, p⟩ : pathAlgebra k Q) ∉ I := by
  rcases h.segment_or_segment_reverse with g | g
  · exact hw.direct p hn g.isInfix
  · exact hw.reverse.direct p hn g.isInfix

end TauCeti.PathAlgebra.Position
