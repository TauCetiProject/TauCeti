/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.Steps
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.WeightedAction

/-!
# The path algebra action on a finite string

Each visit to a vertex contributes one basis vector, including repeated visits.
A vertex idempotent projects onto all its visits. An arrow takes a basis vector
to the sum of its possible destinations. On strings there is at most one.

## References

* M. C. R. Butler and C. M. Ringel, *Auslander–Reiten sequences with few middle terms
  and applications to string algebras* (1987), §3.
-/

public section

namespace TauCeti.PathAlgebra.Position

open _root_.Quiver
open _root_.Quiver.Path (Position)

universe u v t

variable (k : Type t) [CommSemiring k] {Q : Type u} [Quiver.{v} Q] {a b : Symmetrify Q}
variable (w : Path a b)

variable {i j : Q}

/-- All positions reachable by a single step labelled by the given arrow. -/
noncomputable def destinations {w : Path a b} (e : i ⟶ j) (x : Position w) :
    Finset (Position w) :=
  (Set.toFinite {y | Step e x y}).toFinset

@[simp]
theorem mem_destinations {w : Path a b} {e : i ⟶ j} {x y : Position w} :
    y ∈ destinations e x ↔ Step e x y := by
  simp [destinations]

/-- The incidence data of a word, with identity weight on every step. -/
noncomputable def steps : WeightedSteps k Q (Position w) k where
  vertex x := x.vertex
  Occ e := {p : Position w × Position w // Step e p.1 p.2}
  src p := p.val.1
  tgt p := p.val.2
  vertex_src p := p.property.source
  vertex_tgt p := p.property.target
  weight _ := LinearMap.id

variable [Finite Q]

/-- Path algebra action on the free module on the positions of a word.
Each arrow acts by summing over all possible destinations of its step. -/
noncomputable def action : pathAlgebra k Q →ₐ[k] Module.End k (Position w →₀ k) :=
  (steps k w).action

/-- The word action is the weighted action with identity weights. -/
theorem action_def : action k w = (steps k w).action := (rfl)

variable {w} {e : i ⟶ j} {x y : Position w}

open Classical in
/-- Project onto all positions over the given vertex. -/
@[simp]
theorem action_vertexIdempotent_single (i : Q) (x : Position w) :
    action k w (vertexIdempotent k i) (Finsupp.single x 1) =
      if x.vertex = i then Finsupp.single x 1 else 0 := by
  rw [action, WeightedSteps.action_vertexIdempotent, Finsupp.fiberProjection_single]
  -- The vertex of a string step is the underlying vertex in the doubled quiver.
  rfl

/-- The arrow action sums over every possible destination, even on unreduced words. -/
theorem action_ofArrow_single (e : i ⟶ j) (x : Position w) :
    action k w (ofArrow e) (Finsupp.single x 1) =
      ∑ y ∈ destinations e x, Finsupp.single y 1 := by
  classical
  let := Fintype.ofFinite ((steps k w).Occ e)
  rw [action, WeightedSteps.action_ofArrow_single, ← Finset.sum_filter]
  -- An occurrence is a step pair, so fixing its first coordinate leaves the destination.
  refine Finset.sum_bij (fun p _ => p.val.2) ?_ ?_ ?_ ?_
  · intro p hp
    have hx : x = p.val.1 := (Finset.mem_filter.mp hp).2
    exact mem_destinations.mpr (hx.symm ▸ p.property)
  · intro p hp q hq he
    apply Subtype.ext
    exact Prod.ext ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2) he
  · intro y hy
    exact ⟨⟨(x, y), mem_destinations.mp hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro p _
    -- Each weight is the identity.
    rfl

/-- An arrow with no outgoing step at this position kills its basis vector. -/
theorem action_ofArrow_single_eq_zero (h : ¬ ∃ y, Step e x y) :
    action k w (ofArrow e) (Finsupp.single x 1) = 0 := by
  refine (steps k w).action_ofArrow_single_eq_zero 1 ?_
  rintro ⟨⟨⟨u, v⟩, huv⟩, rfl⟩
  exact h ⟨v, huv⟩

/-- On a string an arrow sends the basis vector to the one at its unique destination. -/
theorem action_ofArrow_single_of_step (hw : HasUniqueSteps w) (h : Step e x y) :
    action k w (ofArrow e) (Finsupp.single x 1) = Finsupp.single y 1 := by
  have hi : Function.Injective ((steps k w).src (e := e)) := by
    rintro ⟨⟨u, v⟩, hv⟩ ⟨⟨u', v'⟩, hv'⟩ he
    have hu : u = u' := he
    subst u'
    exact Subtype.ext (Prod.ext rfl (hw.eq hv hv'))
  exact (steps k w).action_ofArrow_single_of_injective hi ⟨(x, y), h⟩ 1

omit [Finite Q] in
/-- Forgetting the identity weights of the word gives an ordinary walk. -/
theorem walk_of_steps_walk {p : Path i j} (h : (steps k w).Walk p x y) : Walk p x y := by
  induction h with
  | nil he => exact .nil he
  | cons p he _ ih =>
    subst_vars
    exact .cons ih p.property

/-- Every nonzero image is witnessed by a walk starting at the given position. -/
theorem exists_walk_of_action_ne_zero {k : Type t} [CommSemiring k] {p : Path i j}
    (h : action k w (ofPath ⟨i, j, p⟩) (Finsupp.single x 1) ≠ 0) :
    ∃ y, Walk p x y := by
  by_contra hn
  apply h
  refine (steps k w).action_ofPath_single_eq_zero 1 ?_
  rintro ⟨y, hy⟩
  exact hn ⟨y, walk_of_steps_walk k hy⟩

end TauCeti.PathAlgebra.Position
