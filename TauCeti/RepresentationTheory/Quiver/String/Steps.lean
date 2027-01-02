/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Quiver.Path.Position
public import TauCeti.RepresentationTheory.Quiver.String.Basic
public import TauCeti.RepresentationTheory.Quiver.Symmetrify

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

/-- A single arrow step changes the prefix length by at most one in either direction. -/
theorem Step.left_length_bounds (h : Step e x y) :
    x.left.length ≤ y.left.length + 1 ∧ y.left.length ≤ x.left.length + 1 := by
  rcases h with h | h
  · have hl := h.left_length_eq.trans (congrArg (x.left.length + ·) (Path.length_toPath e.toPos))
    omega
  · have hl := h.left_length_eq.trans (congrArg (y.left.length + ·) (Path.length_toPath e.toNeg))
    omega

theorem Step.source (h : Step e x y) : x.vertex = i :=
  h.elim Segment.source Segment.target

theorem Step.target (h : Step e x y) : y.vertex = j :=
  h.elim Segment.target Segment.source

theorem Step.reverse (h : Step e x y) : Step e x.reverse y.reverse := by
  rcases h with h | h
  · right
    rw [← Hom.reverse_toPos_toPath]
    exact h.reverse
  · left
    rw [← Hom.reverse_toNeg_toPath]
    exact h.reverse

@[simp]
theorem step_reverse_iff : Step e x.reverse y.reverse ↔ Step e x y := by
  refine ⟨fun h ↦ ?_, Step.reverse⟩
  rcases h with h | h
  · rw [← Hom.reverse_toNeg_toPath] at h
    exact Or.inr (Segment.of_reverse h)
  · rw [← Hom.reverse_toPos_toPath] at h
    exact Or.inl (Segment.of_reverse h)

/-- At each position an arrow has at most one destination. This condition
does not involve a choice of coefficients or relations. -/
def HasUniqueSteps (w : Path a b) : Prop :=
  ∀ ⦃i j : Q⦄ ⦃e : i ⟶ j⦄ ⦃x y z : Position w⦄, Step e x y → Step e x z → y = z

/-- Unfold uniqueness of destinations for steps with a common source and label. -/
theorem hasUniqueSteps_iff : HasUniqueSteps w ↔
    ∀ ⦃i j : Q⦄ ⦃e : i ⟶ j⦄ ⦃x y z : Position w⦄, Step e x y → Step e x z → y = z :=
  Iff.rfl

theorem HasUniqueSteps.eq (hw : HasUniqueSteps w)
    (h : Step e x y) (g : Step e x z) :
    y = z := hw h g

/-- Reversal preserves uniqueness of destinations. -/
theorem HasUniqueSteps.reverse (hw : HasUniqueSteps w) :
    HasUniqueSteps w.reverse := by
  intro i j e x y z
  obtain ⟨x, rfl⟩ := (reverseEquiv w).surjective x
  obtain ⟨y, rfl⟩ := (reverseEquiv w).surjective y
  obtain ⟨z, rfl⟩ := (reverseEquiv w).surjective z
  simp only [reverseEquiv_apply, step_reverse_iff]
  exact fun h g => congrArg Quiver.Path.Position.reverse (hw h g)

variable {p : Path i j}

theorem Walk.source (h : Walk p x y) : x.vertex = i := by
  induction h with
  | nil hx => exact hx
  | cons _ _ ih => exact ih

theorem Walk.target (h : Walk p x y) : y.vertex = j := by
  cases h with
  | nil hx => exact hx
  | cons _ he => exact he.target

@[simp]
theorem walk_nil_iff : Walk (Path.nil : Path i i) x y ↔ x = y ∧ x.vertex = i := by
  constructor
  · intro h
    cases h with
    | nil hx => exact ⟨rfl, hx⟩
  · rintro ⟨rfl, hx⟩
    exact .nil hx

/-- A walk along a nonempty path splits at its final arrow. -/
@[simp]
theorem walk_cons_iff {e : j ⟶ m} :
    Walk (p.cons e) x z ↔ ∃ y, Walk p x y ∧ Step e y z := by
  constructor
  · intro h
    cases h with
    | cons hp he => exact ⟨_, hp, he⟩
  · rintro ⟨_, hp, he⟩
    exact .cons hp he

theorem Walk.reverse (h : Walk p x y) : Walk p x.reverse y.reverse := by
  induction h with
  | nil hx => exact .nil (by simpa only [reverse_vertex] using hx)
  | cons _ he ih => exact .cons ih he.reverse

@[simp]
theorem walk_reverse_iff : Walk p x.reverse y.reverse ↔ Walk p x y := by
  refine ⟨fun h ↦ ?_, Walk.reverse⟩
  induction p generalizing y with
  | nil =>
    obtain ⟨he, hx⟩ := walk_nil_iff.mp h
    rw [← reverseEquiv_apply, ← reverseEquiv_apply] at he
    exact walk_nil_iff.mpr ⟨(reverseEquiv w).injective he, by simpa only [reverse_vertex] using hx⟩
  | cons p e ih =>
    obtain ⟨u, hp, he⟩ := walk_cons_iff.mp h
    obtain ⟨v, rfl⟩ := (reverseEquiv w).surjective u
    simp only [reverseEquiv_apply] at hp he
    exact .cons (ih hp) (step_reverse_iff.mp he)

/-- Uniqueness for individual steps gives uniqueness for every path. -/
theorem HasUniqueSteps.walk_eq (hw : HasUniqueSteps w)
    (h : Walk p x y) (g : Walk p x z) : y = z := by
  induction h generalizing z with
  | nil => exact (walk_nil_iff.mp g).1
  | cons _ he ih =>
    obtain ⟨_, h', he'⟩ := walk_cons_iff.mp g
    obtain rfl := ih h'
    exact hw.eq he he'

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

/-- On a string, each arrow has at most one source at each destination. -/
theorem _root_.TauCeti.PathAlgebra.IsString.step_eq_of_target_eq (hw : IsString I w)
    (h : Step e x z) (g : Step e y z) : x = y := by
  apply ext_length
  rcases h with h | h <;> rcases g with g | g
  · exact Nat.add_right_cancel (h.left_length_eq.symm.trans g.left_length_eq)
  -- In the doubled quiver the reverse of the positive arrow is the negative arrow.
  · exact (hw.reduced e.toPos (h.comp g).isInfix).elim
  · exact (hw.reduced e.toPos (g.comp h).isInfix).elim
  · exact h.left_length_eq.trans g.left_length_eq.symm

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
    exact Or.inl (segment_nil_iff.mpr ⟨rfl, hx⟩)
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

private theorem walk_of_segment (h : Segment (Symmetrify.of.mapPath p) x y) : Walk p x y := by
  induction p generalizing y with
  | nil =>
    obtain ⟨rfl, hx⟩ := segment_nil_iff.mp h
    exact .nil hx
  | cons p e ih =>
    rw [Prefunctor.mapPath_cons, ← Path.comp_toPath_eq_cons, segment_comp_iff] at h
    obtain ⟨_, hp, he⟩ := h
    -- Symmetrify.of.map e reduces to e.toPos, the positive arrow used by Step.
    exact .cons (ih hp) (Or.inl he)

/-- A directed path can be read between two cuts precisely when it occurs there
in the word or between the corresponding cuts in the reversed word. -/
theorem walk_iff : Walk p x y ↔ Segment (Symmetrify.of.mapPath p) x y ∨
    Segment (Symmetrify.of.mapPath p) x.reverse y.reverse := by
  refine ⟨Walk.segment_or_segment_reverse, ?_⟩
  exact Or.rec walk_of_segment (fun h ↦ walk_reverse_iff.mp (walk_of_segment h))

end

/-- The path spelled by a nonempty walk on a string survives its relations. -/
theorem Walk.notMem {p : Path i j} (h : Walk p x y) (hw : IsString I w) (hn : p.length ≠ 0) :
    (ofPath ⟨i, j, p⟩ : pathAlgebra k Q) ∉ I := by
  rcases h.segment_or_segment_reverse with g | g
  · exact hw.direct p hn g.isInfix
  · exact hw.reverse.direct p hn g.isInfix

end TauCeti.PathAlgebra.Position

namespace TauCeti.PathAlgebra.IsString

open _root_.Quiver
open _root_.Quiver.Path (Position)

variable {k : Type*} [Semiring k] {Q : Type*} [Quiver Q] [Finite Q]
variable {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] {a b : Symmetrify Q} {w : Path a b}

/-- Both endpoints of a positive letter of a string survive the relations. -/
theorem endpoints_notMem_of_arrow (hw : IsString I w) {i j : Q} (f : i ⟶ j)
    (hf : f.toPos.toPath.IsInfix w) :
    (vertexIdempotent k i : pathAlgebra k Q) ∉ I ∧
    (vertexIdempotent k j : pathAlgebra k Q) ∉ I := by
  have h : (ofPath ⟨i, j, f.toPath⟩ : pathAlgebra k Q) ∉ I := by
    apply hw.direct f.toPath (by simp)
    rw [Prefunctor.mapPath_toPath]
    exact hf
  refine ⟨fun hi => h ?_, fun hj => h ?_⟩
  · rw [← ofPath_mul_vertexIdempotent]
    exact I.mul_mem_left _ hi
  · rw [← vertexIdempotent_mul_ofPath]
    exact I.mul_mem_right _ hj

/-- The vertices of either orientation of a letter survive in the quotient. -/
theorem endpoints_notMem_of_letter (hw : IsString I w) {c d : Symmetrify Q} (e : c ⟶ d)
    (he : e.toPath.IsInfix w) :
    (vertexIdempotent k c : pathAlgebra k Q) ∉ I ∧
    (vertexIdempotent k d : pathAlgebra k Q) ∉ I := by
  rcases e with f | f
  · exact hw.endpoints_notMem_of_arrow (show @Quiver.Hom Q _ c d from f) he
  · have h : (@Quiver.Hom.toNeg Q _ d c f).toPath.IsInfix w := he
    have h' := h.reverse
    rw [@Hom.reverse_toNeg_toPath Q _ d c f] at h'
    exact (hw.reverse.endpoints_notMem_of_arrow (i := d) (j := c) f h').symm

/-- Every position of a nonempty string is incident to a surviving arrow. In particular
the vertex idempotent at that position survives, even for nonadmissible ideals. -/
theorem vertexIdempotent_notMem_of_position (hw : IsString I w) (hn : w.length ≠ 0)
    (x : Position w) : (vertexIdempotent k x.vertex : pathAlgebra k Q) ∉ I := by
  obtain ⟨c, l, r, h⟩ := x
  cases l with
  | nil =>
    rw [Path.nil_comp] at h
    obtain ⟨d, e, q, rfl, -⟩ := r.length_ne_zero_iff_eq_comp.mp (h.symm ▸ hn)
    exact (hw.endpoints_notMem_of_letter e (h ▸ Path.isInfix_comp_right e.toPath q)).1
  | cons p e =>
    refine (hw.endpoints_notMem_of_letter e ?_).2
    rw [Path.isInfix_def]
    exact ⟨p, r, by rw [Path.comp_toPath_eq_cons, h]⟩

end TauCeti.PathAlgebra.IsString
