/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.OfArrows
public import TauCeti.LinearAlgebra.Finsupp.FiberProjection
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Monomial.Basic

/-!
# Weighted arrow occurrences

A vertex carries the sum of copies of a fixed module indexed by its fiber.
Each occurrence of an arrow contributes its weight from one summand to another.
This gives both the ordinary action on a word and the twisted action on a band.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver

universe u v w t r s

/-- Incidence data for a path algebra action with linear weights on arrow occurrences. -/
structure WeightedSteps (k : Type w) [Semiring k] (Q : Type u) [Quiver.{v} Q]
    (X : Type r) (V : Type t) [AddCommMonoid V] [Module k V] where
  /-- The vertex supporting each summand. -/
  vertex : X → Q
  /-- Occurrences of an arrow, including possible repetitions. -/
  Occ : ∀ {i j : Q}, (i ⟶ j) → Type s
  /-- Only finitely many occurrences contribute to each arrow. -/
  [finite : ∀ {i j : Q} (e : i ⟶ j), Finite (Occ e)]
  /-- Source summand. -/
  src : ∀ {i j : Q} {e : i ⟶ j}, Occ e → X
  /-- Target summand. -/
  tgt : ∀ {i j : Q} {e : i ⟶ j}, Occ e → X
  /-- Source compatibility. -/
  vertex_src : ∀ {i j : Q} {e : i ⟶ j} (p : Occ e), vertex (src p) = i
  /-- Target compatibility. -/
  vertex_tgt : ∀ {i j : Q} {e : i ⟶ j} (p : Occ e), vertex (tgt p) = j
  /-- Linear map contributed by an occurrence. -/
  weight : ∀ {i j : Q} {e : i ⟶ j}, Occ e → Module.End k V

namespace WeightedSteps

attribute [instance] finite

open Finsupp (fiberProjection fiberProjection_single completeOrthogonalIdempotents_fiberProjection)

section Steps

variable {k : Type w} [Semiring k] {Q : Type u} [Quiver.{v} Q]
  {X : Type r} {V : Type t} [AddCommMonoid V] [Module k V]
  (D : WeightedSteps k Q X V) {i j : Q}

private noncomputable def occurrenceMap (e : i ⟶ j)
    (p : D.Occ e) : Module.End k (X →₀ V) :=
  (Finsupp.lsingle (D.tgt p)).comp <|
    (D.weight p).comp (FunLike.evalLinearMap k (X →₀ V) (D.src p))

private noncomputable def move (e : i ⟶ j) :
    Module.End k (X →₀ V) :=
  letI := Fintype.ofFinite (D.Occ e)
  ∑ p : D.Occ e, occurrenceMap D e p

open Classical in
private theorem occurrenceMap_single (e : i ⟶ j) (p : D.Occ e)
    (x : X) (z : V) :
    occurrenceMap D e p (Finsupp.single x z) =
      if x = D.src p then Finsupp.single (D.tgt p) (D.weight p z)
      else 0 := by
  simp only [occurrenceMap, LinearMap.comp_apply, FunLike.evalLinearMap_apply,
    Finsupp.single_apply, Finsupp.lsingle_apply]
  by_cases h : x = D.src p
  · simp [h]
  · simp [h, Ne.symm h]

open Classical in
private theorem project_occurrenceMap (e : i ⟶ j) (p : D.Occ e) :
    fiberProjection k D.vertex j * occurrenceMap D e p = occurrenceMap D e p := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, occurrenceMap_single]
  split
  · rw [fiberProjection_single, ite_eq_left (D.vertex_tgt p)]
  · exact map_zero _

open Classical in
private theorem occurrenceMap_project (e : i ⟶ j) (p : D.Occ e) :
    occurrenceMap D e p * fiberProjection k D.vertex i = occurrenceMap D e p := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, fiberProjection_single]
  split
  · rfl
  · rename_i h
    rw [map_zero, occurrenceMap_single, ite_eq_right]
    rintro rfl
    exact h (D.vertex_src p)

open Classical in
private theorem project_move (e : i ⟶ j) :
    fiberProjection k D.vertex j * move D e = move D e := by
  simp only [move, Finset.mul_sum, project_occurrenceMap]

open Classical in
private theorem move_project (e : i ⟶ j) :
    move D e * fiberProjection k D.vertex i = move D e := by
  simp only [move, Finset.sum_mul, occurrenceMap_project]

/-- A walk over a path chooses a composable occurrence for each arrow. -/
inductive Walk : ∀ {i j : Q}, Path i j → X → X → Prop
  | nil {i : Q} {x : X} (h : D.vertex x = i) : Walk (.nil : Path i i) x x
  | cons {i j m : Q} {q : Path i j} {e : j ⟶ m} {x y : X}
      (p : D.Occ e) (h : D.src p = y) (hq : Walk q x y) :
      Walk (q.cons e) x (D.tgt p)

end Steps

variable {k : Type w} [CommSemiring k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {X : Type r} {V : Type t} [AddCommMonoid V] [Module k V]
  (D : WeightedSteps k Q X V) {i j : Q}

open Classical in
/-- The action on the sum of the vertex fibers, with the given weights. -/
noncomputable def action : pathAlgebra k Q →ₐ[k] Module.End k (X →₀ V) :=
  letI := Fintype.ofFinite Q
  liftAlgHomOfArrows k (fiberProjection k D.vertex)
    (completeOrthogonalIdempotents_fiberProjection k D.vertex) D.move
    D.project_move D.move_project

open Classical in
/-- Vertex idempotents project onto the corresponding fibers. -/
@[simp]
theorem action_vertexIdempotent (i : Q) :
    D.action (vertexIdempotent k i) = fiberProjection k D.vertex i := by
  let := Fintype.ofFinite Q
  rw [action, liftAlgHomOfArrows_vertexIdempotent
    (k := k) (hl := D.project_move) (hr := D.move_project)]

open Classical in
/-- Each outgoing occurrence contributes its weight at its target. -/
theorem action_ofArrow_single (e : i ⟶ j) (x : X) (z : V) :
    letI := Fintype.ofFinite (D.Occ e)
    D.action (ofArrow e) (Finsupp.single x z) = ∑ p : D.Occ e,
      if x = D.src p then Finsupp.single (D.tgt p) (D.weight p z) else 0 := by
  let := Fintype.ofFinite Q
  rw [action, ofArrow_eq_ofPath, liftAlgHomOfArrows_ofPath_toPath
    (k := k) (hl := D.project_move) (hr := D.move_project), move, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun p _ => D.occurrenceMap_single e p x z

/-- A summand without outgoing occurrences is killed by the arrow. -/
theorem action_ofArrow_single_eq_zero {e : i ⟶ j} {x : X} (z : V)
    (h : ¬ ∃ p : D.Occ e, D.src p = x) :
    D.action (ofArrow e) (Finsupp.single x z) = 0 := by
  rw [action_ofArrow_single]
  exact Finset.sum_eq_zero fun p _ => ite_eq_right fun he => h ⟨p, he.symm⟩

/-- If the source determines the occurrence, a generator has a single weighted image. -/
theorem action_ofArrow_single_of_injective {e : i ⟶ j}
    (h : Function.Injective (D.src (e := e))) (p : D.Occ e) (z : V) :
    D.action (ofArrow e) (Finsupp.single (D.src p) z) =
      Finsupp.single (D.tgt p) (D.weight p z) := by
  classical
  let := Fintype.ofFinite (D.Occ e)
  rw [action_ofArrow_single, Finset.sum_eq_single_of_mem p (Finset.mem_univ _), ite_eq_left rfl]
  exact fun q _ hq => ite_eq_right fun he => hq (h he.symm)

/-- Each occurrence contributes the weighted source coordinate at its target. -/
theorem action_ofArrow_apply (e : i ⟶ j) (m : X →₀ V) :
    letI := Fintype.ofFinite (D.Occ e)
    D.action (ofArrow e) m =
      ∑ p : D.Occ e, Finsupp.single (D.tgt p) (D.weight p (m (D.src p))) := by
  classical
  let := Fintype.ofFinite Q
  rw [action, ofArrow_eq_ofPath, liftAlgHomOfArrows_ofPath_toPath
    (k := k) (hl := D.project_move) (hr := D.move_project), move, LinearMap.sum_apply]
  simp only [occurrenceMap, LinearMap.comp_apply, FunLike.evalLinearMap_apply,
    Finsupp.lsingle_apply]

/-- If the target determines the occurrence, read its output from a single source. -/
theorem action_ofArrow_apply_of_injective {e : i ⟶ j}
    (h : Function.Injective (D.tgt (e := e))) (p : D.Occ e) (m : X →₀ V) :
    D.action (ofArrow e) m (D.tgt p) = D.weight p (m (D.src p)) := by
  classical
  let := Fintype.ofFinite (D.Occ e)
  rw [action_ofArrow_apply, ← FunLike.evalLinearMap_apply k (X →₀ V) (D.tgt p), map_sum]
  simp only [FunLike.evalLinearMap_apply]
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _), Finsupp.single_eq_same]
  exact fun q _ hq => Finsupp.single_eq_of_ne (h.ne hq.symm)

/-- A coordinate with no incoming occurrence is zero after applying the arrow. -/
theorem action_ofArrow_apply_eq_zero {e : i ⟶ j} {x : X} (m : X →₀ V)
    (h : ¬ ∃ p : D.Occ e, D.tgt p = x) : D.action (ofArrow e) m x = 0 := by
  classical
  rw [action_ofArrow_apply, ← FunLike.evalLinearMap_apply k (X →₀ V) x, map_sum]
  simp only [FunLike.evalLinearMap_apply]
  exact Finset.sum_eq_zero fun p _ => Finsupp.single_eq_of_ne (fun he => h ⟨p, he.symm⟩)

private theorem apply_action_eq_zero_of_walk (q : Path i j) (x : X) (z : V)
    (f : Module.End k (X →₀ V))
    (h : ∀ y, D.Walk q x y → ∀ u, f (Finsupp.single y u) = 0) :
    f (D.action (ofPath ⟨i, j, q⟩) (Finsupp.single x z)) = 0 := by
  induction q generalizing f with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath, action_vertexIdempotent, fiberProjection_single]
    split
    · exact h x (.nil ‹_›) z
    · exact map_zero _
  | cons q e ih =>
    rw [← ofArrow_mul_ofPath, map_mul, mul_apply_eq_comp]
    refine ih (f.comp (D.action (ofArrow e))) fun y hy u => ?_
    rw [LinearMap.comp_apply, action_ofArrow_single, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    split
    · rename_i he
      exact h _ (.cons p he.symm hy) _
    · exact map_zero _

/-- A path with no lift starting at a summand annihilates that summand. -/
theorem action_ofPath_single_eq_zero {q : Path i j} {x : X} (z : V)
    (h : ¬ ∃ y, D.Walk q x y) :
    D.action (ofPath ⟨i, j, q⟩) (Finsupp.single x z) = 0 :=
  D.apply_action_eq_zero_of_walk q x z LinearMap.id fun y hy _ => (h ⟨y, hy⟩).elim

/-- If every path with a lift survives a monomial ideal, the action kills that ideal. -/
theorem action_eq_zero_of_mem {I : Ideal (pathAlgebra k Q)} (hm : IsMonomialIdeal I)
    (h : ∀ {i j} {q : Path i j} {x y}, D.Walk q x y → (ofPath ⟨i, j, q⟩ : pathAlgebra k Q) ∉ I)
    {r : pathAlgebra k Q} (hr : r ∈ I) : D.action r = 0 := by
  refine hm.map_eq_zero_of_mem D.action.toLinearMap ?_ hr
  rintro ⟨i, j, q⟩ hq
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun z => ?_
  exact D.action_ofPath_single_eq_zero z fun ⟨_, hy⟩ => h hy hq

end WeightedSteps

end TauCeti.PathAlgebra
