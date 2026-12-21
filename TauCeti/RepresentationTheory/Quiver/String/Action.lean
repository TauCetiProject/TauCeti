/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.Steps
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.OfArrows

/-!
# The path algebra action on a finite string

Each visit to a vertex contributes one basis vector, including repeated visits.
A vertex idempotent projects onto all its visits. An arrow takes a basis vector
to the one at the end of its step, or to zero if there is no such step.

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

open Classical in
private noncomputable def project (i : Q) : Module.End k (Position w →₀ k) :=
  Finsupp.linearCombination k fun x =>
    if x.vertex = i then Finsupp.single x 1 else 0

open Classical in
private theorem project_single (i : Q) (x : Position w) :
    project k w i (Finsupp.single x 1) =
      if x.vertex = i then Finsupp.single x 1 else 0 := by
  simp only [project, Finsupp.linearCombination_single, one_smul]

private theorem projections [Fintype Q] :
    CompleteOrthogonalIdempotents (project k w) where
  idem i := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, project_single]
    split
    · next h => rw [project_single, ite_eq_left h]
    · exact map_zero _
  ortho i j hij := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp,
      project_single, LinearMap.zero_apply]
    split
    · next h => rw [project_single, ite_eq_right (fun g => hij (g.symm.trans h))]
    · exact map_zero _
  complete := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sum_apply, one_apply_eq_self]
    rw [Finset.sum_eq_single_of_mem (show Q from x.vertex) (Finset.mem_univ _)]
    · rw [project_single, ite_eq_left rfl]
    · intro j _ hj
      rw [project_single]
      exact ite_eq_right hj.symm

variable {i j : Q}

open Classical in
private noncomputable def move (e : i ⟶ j) : Module.End k (Position w →₀ k) :=
  Finsupp.linearCombination k fun x =>
    if h : ∃ y, Step e x y then Finsupp.single h.choose 1 else 0

open Classical in
private theorem move_single (e : i ⟶ j) (x : Position w) :
    move k w e (Finsupp.single x 1) =
      if h : ∃ y, Step e x y then Finsupp.single h.choose 1 else 0 := by
  simp only [move, Finsupp.linearCombination_single, one_smul]

private theorem project_move (e : i ⟶ j) : project k w j * move k w e = move k w e := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, move_single]
  split
  · next h => rw [project_single, ite_eq_left h.choose_spec.target]
  · exact map_zero _

private theorem move_project (e : i ⟶ j) : move k w e * project k w i = move k w e := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, project_single]
  split
  · rfl
  · next h =>
      rw [map_zero, move_single, dite_eq_right]
      exact fun ⟨_, g⟩ => h g.source

variable [Finite Q]

/-- Path algebra action on the free module on the positions of a word.
The definition chooses a destination if a step is possible. For strings the
destination is unique, as expressed by `action_ofArrow`. -/
noncomputable def action : pathAlgebra k Q →ₐ[k] Module.End k (Position w →₀ k) :=
  letI := Fintype.ofFinite Q
  liftAlgHomOfArrows k (project k w) (projections k w) (move k w)
    (project_move k w) (move_project k w)

variable {w} {e : i ⟶ j} {x y : Position w}

open Classical in
/-- Project onto all positions over the given vertex. -/
@[simp]
theorem action_vertexIdempotent (i : Q) (x : Position w) :
    action k w (vertexIdempotent k i) (Finsupp.single x 1) =
      if x.vertex = i then Finsupp.single x 1 else 0 := by
  simp only [action, liftAlgHomOfArrows_vertexIdempotent, project_single]

/-- An arrow with no outgoing step at this position kills its basis vector. -/
theorem action_ofArrow_eq_zero (h : ¬ ∃ y, Step e x y) :
    action k w (ofArrow e) (Finsupp.single x 1) = 0 := by
  simp only [action, ofArrow_eq_ofPath, liftAlgHomOfArrows_ofPath_toPath,
    move_single, dite_eq_right h]

/-- Where a step is possible the action follows one such step. -/
theorem exists_step_action_ofArrow (h : ∃ y, Step e x y) :
    ∃ y, Step e x y ∧ action k w (ofArrow e) (Finsupp.single x 1) = Finsupp.single y 1 := by
  refine ⟨h.choose, h.choose_spec, ?_⟩
  simp only [action, ofArrow_eq_ofPath, liftAlgHomOfArrows_ofPath_toPath, move_single,
    dite_eq_left h]

/-- On a string an arrow sends the basis vector to the one at its unique destination. -/
theorem action_ofArrow (hw : HasUniqueSteps w) (h : Step e x y) :
    action k w (ofArrow e) (Finsupp.single x 1) = Finsupp.single y 1 := by
  obtain ⟨z, g, hz⟩ := exists_step_action_ofArrow k (show ∃ z, Step e x z from ⟨y, h⟩)
  rw [hz, hw.eq g h]

end TauCeti.PathAlgebra.Position
