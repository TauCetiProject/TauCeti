/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Bisection.Basic

/-!
# Good paths for a bisection

Following Vila-Freyer and Crawley-Boevey, *The structure of biserial algebras*,
Definitions 1–3, a path is good when the signs agree at every join. We keep track of
the end signs so that concatenation becomes composition of relations on `Bool`.
A trivial path passes either sign through unchanged.
-/

public section

namespace TauCeti.PathAlgebra.Bisection

open _root_.Quiver (Path)

universe u v

variable {Q : Type u} [Quiver.{v} Q] (s : Bisection Q) {i j l m : Q}

/-- Traverse a path starting with sign `x` and finishing with sign `y`, matching the
signs at each internal vertex. -/
def HasSigns : {i j : Q} → Path i j → Bool → Bool → Prop
  | _, _, .nil, x, y => x = y
  | _, _, .cons p a, x, y => HasSigns p x (s.sourceSign a) ∧ s.targetSign a = y

@[simp]
theorem hasSigns_nil {x y : Bool} : s.HasSigns (.nil : Path i i) x y ↔ x = y := by
  rw [HasSigns]

@[simp]
theorem hasSigns_cons (p : Path i j) (a : j ⟶ l) {x y : Bool} :
    s.HasSigns (p.cons a) x y ↔ s.HasSigns p x (s.sourceSign a) ∧ s.targetSign a = y := by
  rw [HasSigns]

@[simp]
theorem hasSigns_toPath (a : i ⟶ j) {x y : Bool} :
    s.HasSigns a.toPath x y ↔ x = s.sourceSign a ∧ s.targetSign a = y := by
  simp [_root_.Quiver.Hom.toPath]

/-- At the join there must be a common sign for the two pieces. -/
theorem hasSigns_comp (p : Path i j) (q : Path j l) {x z : Bool} :
    s.HasSigns (p.comp q) x z ↔ ∃ y, s.HasSigns p x y ∧ s.HasSigns q y z := by
  induction q generalizing z with
  | nil => simp
  | cons q a ih =>
    rw [Path.comp_cons, hasSigns_cons, ih, ← exists_and_right]
    simp only [hasSigns_cons, and_assoc]

/-- A path is good if it can be traversed with compatible signs. -/
def IsGood (p : Path i j) : Prop := ∃ x y, s.HasSigns p x y

theorem isGood_iff (p : Path i j) : s.IsGood p ↔ ∃ x y, s.HasSigns p x y :=
  Iff.rfl

@[simp]
theorem isGood_nil : s.IsGood (.nil : Path i i) :=
  ⟨false, false, (s.hasSigns_nil).2 rfl⟩

@[simp]
theorem isGood_toPath (a : i ⟶ j) : s.IsGood a.toPath :=
  ⟨_, _, (s.hasSigns_toPath a).2 ⟨rfl, rfl⟩⟩

/-- Two consecutive arrows impose just one additional sign test. -/
@[simp]
theorem isGood_cons_cons (p : Path i j) (a : j ⟶ l) (b : l ⟶ m) :
    s.IsGood ((p.cons a).cons b) ↔
      s.IsGood (p.cons a) ∧ s.sourceSign b = s.targetSign a := by
  simp [IsGood, exists_and_right, eq_comm]

@[simp]
theorem isGood_pair (a : i ⟶ j) (b : j ⟶ l) :
    s.IsGood (a.toPath.cons b) ↔ s.sourceSign b = s.targetSign a := by
  exact (s.isGood_cons_cons .nil a b).trans (and_iff_right (s.isGood_toPath a))

/-- A composite is good precisely when its two parts admit matching end signs. -/
theorem isGood_comp_iff (p : Path i j) (q : Path j l) :
    s.IsGood (p.comp q) ↔ ∃ y, (∃ x, s.HasSigns p x y) ∧ ∃ z, s.HasSigns q y z := by
  simp only [IsGood, hasSigns_comp]
  exact ⟨fun ⟨x, z, y, hp, hq⟩ => ⟨y, ⟨x, hp⟩, z, hq⟩,
    fun ⟨y, ⟨x, hp⟩, z, hq⟩ => ⟨x, z, y, hp, hq⟩⟩

variable {s} {p : Path i j} {q : Path j l}

/-- Every prefix of a good path is good. -/
theorem IsGood.left (h : s.IsGood (p.comp q)) : s.IsGood p := by
  obtain ⟨y, ⟨x, hp⟩, _⟩ := (s.isGood_comp_iff p q).mp h
  exact ⟨x, y, hp⟩

/-- Every suffix of a good path is good. -/
theorem IsGood.right (h : s.IsGood (p.comp q)) : s.IsGood q := by
  obtain ⟨y, _, z, hq⟩ := (s.isGood_comp_iff p q).mp h
  exact ⟨y, z, hq⟩

/-- Every contiguous factor of a good path is good. -/
theorem IsGood.factor {r : Path l m} (h : s.IsGood ((p.comp q).comp r)) : s.IsGood q :=
  h.left.right

variable (s)

/-- The length-two obstructions to goodness, with their endpoints. -/
def badPairs : Set (Quiver.TotalPath Q) :=
  {p | ∃ (j : Q) (a : p.1 ⟶ j) (b : j ⟶ p.2.1),
    p.2.2 = a.toPath.cons b ∧ s.sourceSign b ≠ s.targetSign a}

theorem mem_badPairs_iff (p : Quiver.TotalPath Q) :
    p ∈ s.badPairs ↔ ∃ (j : Q) (a : p.1 ⟶ j) (b : j ⟶ p.2.1),
      p.2.2 = a.toPath.cons b ∧ s.sourceSign b ≠ s.targetSign a :=
  Iff.rfl

open Quiver.TotalPath (pathsContaining mem_pathsContaining_iff)

/-- A bad path contains a pair with opposite signs at the join. -/
@[simp high]
theorem mem_pathsContaining_badPairs_iff (p : Path i j) :
    (⟨i, j, p⟩ : Quiver.TotalPath Q) ∈ pathsContaining s.badPairs ↔ ¬ s.IsGood p := by
  constructor
  · intro h hp
    obtain ⟨⟨u, v, t⟩, ⟨w, a, b, ht, hne⟩, l, r, he⟩ := mem_pathsContaining_iff.mp h
    dsimp only at he ht
    rw [he, ht] at hp
    exact hne ((s.isGood_pair a b).mp hp.factor)
  · induction p with
    | nil => exact fun h => (h s.isGood_nil).elim
    | @cons j l p b ih =>
      intro h
      by_cases hp : s.IsGood p
      · cases p with
        | nil => exact (h (s.isGood_toPath b)).elim
        | @cons u _ q a =>
          have hne := fun he => h ((s.isGood_cons_cons q a b).mpr ⟨hp, he⟩)
          exact mem_pathsContaining_iff.mpr ⟨⟨u, l, a.toPath.cons b⟩,
            ⟨j, a, b, rfl, hne⟩, q, .nil, rfl⟩
      · obtain ⟨t, ht, l, r, he⟩ := mem_pathsContaining_iff.mp (ih hp)
        exact mem_pathsContaining_iff.mpr ⟨t, ht, l, r.cons b,
          congrArg (fun q : Path i j => q.cons b) he⟩

end TauCeti.PathAlgebra.Bisection
