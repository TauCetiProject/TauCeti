/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.Position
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

universe u v t

variable {Q : Type u} [Quiver.{v} Q] {a b c d f : Symmetrify Q}
variable {w : Path a b} {x y z : Position w} {i j m : Q} {e : i ⟶ j}

/-- A directed interval of the doubled word in traversal order. -/
def Segment (p : Path c d) (x y : Position w) : Prop :=
  ∃ (l : Path a c) (r : Path d b) (h : (l.comp p).comp r = w),
    x = ⟨c, l, p.comp r, by rw [← Path.comp_assoc, h]⟩ ∧ y = ⟨d, l.comp p, r, h⟩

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

variable {p : Path c d} {q : Path d f}

theorem segment_iff : Segment p x y ↔
    ∃ (l : Path a c) (r : Path d b) (h : (l.comp p).comp r = w),
      x = ⟨c, l, p.comp r, by rw [← Path.comp_assoc, h]⟩ ∧ y = ⟨d, l.comp p, r, h⟩ :=
  Iff.rfl

namespace Segment

theorem source (h : Segment p x y) : x.vertex = c := by
  obtain ⟨_, _, _, rfl, _⟩ := h
  rfl

theorem target (h : Segment p x y) : y.vertex = d := by
  obtain ⟨_, _, _, _, rfl⟩ := h
  rfl

theorem length (h : Segment p x y) : y.left.length = x.left.length + p.length := by
  obtain ⟨l, _, _, rfl, rfl⟩ := h
  exact Path.length_comp l p

theorem isInfix (h : Segment p x y) : p.IsInfix w := by
  obtain ⟨l, r, e, -, -⟩ := h
  rw [Path.isInfix_def]
  exact ⟨l, r, e.symm⟩

theorem comp (h : Segment p x y) (g : Segment q y z) : Segment (p.comp q) x z := by
  obtain ⟨l, r, h₁, rfl, rfl⟩ := h
  obtain ⟨l', r', h₂, he, rfl⟩ := g
  obtain ⟨rfl, rfl⟩ : l.comp p = l' ∧ r = q.comp r' := by simpa using he
  refine ⟨l, r', by rw [← Path.comp_assoc, h₂], ?_, ?_⟩
  · apply ext_length
    rfl
  · apply ext_length
    simp only [Path.comp_assoc]

theorem rev (h : Segment p x y) : Segment p.reverse y.rev x.rev := by
  obtain ⟨l, r, he, rfl, rfl⟩ := h
  refine ⟨r.reverse, l.reverse, ?_, ?_, ?_⟩
  · rw [Path.comp_assoc, ← Path.reverse_comp, ← Path.reverse_comp, he]
  · apply ext_length
    rfl
  · apply ext_length
    simp only [rev_left, Path.reverse_comp]
    rfl

theorem of_rev (h : Segment p.reverse y.rev x.rev) : Segment p x y := by
  obtain ⟨l, r, he, hy, hx⟩ := h
  refine ⟨r.reverse, l.reverse, ?_, ?_, ?_⟩
  · have h' := congrArg Path.reverse he
    rw [Path.reverse_comp, Path.reverse_comp, Path.reverse_reverse, Path.reverse_reverse] at h'
    rw [Path.comp_assoc, h']
  · apply ext_length
    have := congrArg (fun t => t.right.reverse.length) hx
    -- Project the equality of cuts to compare the original prefixes.
    change x.left.reverse.reverse.length = r.reverse.length at this
    rw [Path.reverse_reverse] at this
    exact this
  · apply ext_length
    have := congrArg (fun t => t.right.reverse.length) hy
    -- The second cut has the reversed segment as part of its suffix.
    change y.left.reverse.reverse.length = (p.reverse.comp r).reverse.length at this
    rw [Path.reverse_comp, Path.reverse_reverse p] at this
    rw [Path.reverse_reverse] at this
    exact this

end Segment

/-- At a positive occurrence the step goes from the cut before the letter to the next cut. -/
theorem Step.positive (l : Path a (Symmetrify.of.obj i)) (r : Path (Symmetrify.of.obj j) b)
    (h : (l.cons e.toPos).comp r = w) :
    Step (w := w) e
      ⟨i, l, e.toPos.toPath.comp r, (Path.comp_assoc l e.toPos.toPath r).symm.trans h⟩
      ⟨j, l.cons e.toPos, r, h⟩ :=
  Or.inl ⟨l, r, h, rfl, rfl⟩

/-- At an inverse occurrence the step goes from the cut after the letter to the previous cut. -/
theorem Step.negative (l : Path a (Symmetrify.of.obj j)) (r : Path (Symmetrify.of.obj i) b)
    (h : (l.cons e.toNeg).comp r = w) :
    Step (w := w) e
      ⟨i, l.cons e.toNeg, r, h⟩
      ⟨j, l, e.toNeg.toPath.comp r, (Path.comp_assoc l e.toNeg.toPath r).symm.trans h⟩ :=
  Or.inr ⟨l, r, h, rfl, rfl⟩

/-- Trivial words admit no arrow steps. -/
theorem Step.length_pos (h : Step e x y) : 0 < w.length := by
  rcases h with h | h <;> exact h.isInfix.length_le

theorem Step.source (h : Step e x y) : x.vertex = i :=
  h.elim Segment.source Segment.target

theorem Step.target (h : Step e x y) : y.vertex = j :=
  h.elim Segment.target Segment.source

theorem Step.rev (h : Step e x y) : Step e x.rev y.rev :=
  h.elim (fun h => Or.inr h.rev) (fun h => Or.inl h.rev)

@[simp]
theorem step_rev_iff : Step e x.rev y.rev ↔ Step e x y :=
  ⟨fun h => h.elim (fun h => Or.inr (Segment.of_rev h)) (fun h => Or.inl (Segment.of_rev h)),
    Step.rev⟩

/-- At each position an arrow has at most one destination. This condition
does not involve a choice of coefficients or relations. -/
def HasUniqueSteps (w : Path a b) : Prop :=
  ∀ ⦃i j : Q⦄ ⦃e : i ⟶ j⦄ ⦃x y z : Position w⦄, Step e x y → Step e x z → y = z

/-- To check uniqueness it suffices to compare steps with the same source and label. -/
theorem hasUniqueSteps_iff : HasUniqueSteps w ↔
    ∀ ⦃i j : Q⦄ ⦃e : i ⟶ j⦄ ⦃x y z : Position w⦄, Step e x y → Step e x z → y = z :=
  Iff.rfl

theorem HasUniqueSteps.eq (hw : HasUniqueSteps w) (h : Step e x y) (g : Step e x z) :
    y = z := hw h g

/-- Reversal preserves uniqueness of destinations. -/
theorem HasUniqueSteps.reverse (hw : HasUniqueSteps w) : HasUniqueSteps w.reverse := by
  intro i j e x y z
  obtain ⟨x, rfl⟩ := (revEquiv w).surjective x
  obtain ⟨y, rfl⟩ := (revEquiv w).surjective y
  obtain ⟨z, rfl⟩ := (revEquiv w).surjective z
  simp only [revEquiv_apply, step_rev_iff]
  exact fun h g => congrArg rev (hw h g)

variable {k : Type t} [Semiring k] [Finite Q] {I : Ideal (pathAlgebra k Q)}

private theorem no_cancellation (hw : IsString I w)
    (h : Segment e.toPos.toPath x y) (g : Segment e.toNeg.toPath z x) : False :=
  hw.reduced e.toNeg (g.comp h).isInfix

/-- Two possible destinations on opposite sides would exhibit a cancellation. -/
theorem _root_.TauCeti.PathAlgebra.IsString.hasUniqueSteps (hw : IsString I w) :
    HasUniqueSteps w := by
  intro i j e x y z h g
  apply ext_length
  rcases h with h | h <;> rcases g with g | g
  · exact h.length.trans g.length.symm
  · exact (no_cancellation hw h g).elim
  · exact (no_cancellation hw g h).elim
  · exact Nat.add_right_cancel (h.length.symm.trans g.length)

section

omit [Finite Q]

private theorem cannot_turn {p : Path i j} {e : j ⟶ m}
    (h : Segment (Symmetrify.of.mapPath p) x y) (g : Segment e.toNeg.toPath z y)
    (hn : p.length ≠ 0) : False := by
  cases p with
  | nil => exact hn rfl
  | @cons v _ p f =>
    obtain ⟨l, r, h₁, -, rfl⟩ := h
    obtain ⟨l', r', h₂, -, he⟩ := g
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
  · exact h.comp g
  · exact (cannot_turn h g hn).elim

/-- A walk traverses the interval either directly or in the reversed word. -/
theorem Walk.segment {p : Path i j} (h : Walk p x y) :
    Segment (Symmetrify.of.mapPath p) x y ∨
      Segment (Symmetrify.of.mapPath p) x.rev y.rev := by
  induction h with
  | @nil x hx =>
    subst i
    exact Or.inl ⟨x.left, x.right, x.eq_comp, ext_length rfl, ext_length rfl⟩
  | @cons j m p e x y z hp he ih =>
    by_cases h : p.length = 0
    · cases hp with
      | nil =>
        rcases he with he | he
        · exact Or.inl he
        · exact Or.inr he.rev
      | cons => simp at h
    · exact ih.imp (fun g => extend g he h) (fun g => extend g he.rev h)

end

/-- The path spelled by a nonempty walk on a string survives its relations. -/
theorem Walk.notMem {p : Path i j} (h : Walk p x y) (hw : IsString I w) (hn : p.length ≠ 0) :
    (ofPath ⟨i, j, p⟩ : pathAlgebra k Q) ∉ I := by
  rcases h.segment with g | g
  · exact hw.direct p hn g.isInfix
  · exact hw.reverse.direct p hn g.isInfix

end TauCeti.PathAlgebra.Position
