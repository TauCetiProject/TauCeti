/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.Action
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.OfArrows

/-!
# Reversing the basis of a string module

Reversing the word exchanges the two directions of traversal, while preserving
the source and target of every arrow step. The permutation of basis vectors
therefore intertwines the two path-algebra actions.
-/

public section

namespace TauCeti.PathAlgebra.Position

open _root_.Quiver
open _root_.Quiver.Path (Position)
open _root_.Quiver.Path.Position

universe u v t

variable {Q : Type u} [Quiver.{v} Q] {a b : Symmetrify Q}
variable (k : Type t) [Semiring k] {w : Path a b}

/-- Send each cut of the word to the corresponding cut of its inverse. -/
noncomputable def reversal (w : Path a b) :
    (Position w →₀ k) ≃ₗ[k] (Position w.reverse →₀ k) :=
  Finsupp.domLCongr (revEquiv w)

@[simp]
theorem reversal_single (x : Position w) (c : k) :
    reversal k w (Finsupp.single x c) = Finsupp.single x.rev c := by
  rw [reversal, Finsupp.domLCongr_single, revEquiv_apply]

variable {k : Type t} [CommSemiring k] [Finite Q]

private theorem conj_action_of_basis (r : pathAlgebra k Q)
    (h : ∀ x : Position w, reversal k w (action k w r (Finsupp.single x 1)) =
      action k w.reverse r (Finsupp.single x.rev 1)) :
    (LinearEquiv.conjAlgEquiv k (reversal k w)) (action k w r) = action k w.reverse r := by
  refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
  obtain ⟨x, rfl⟩ := (revEquiv w).surjective y
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, revEquiv_apply,
    LinearEquiv.conjAlgEquiv_apply_apply]
  rw [← reversal_single, LinearEquiv.symm_apply_apply, reversal_single, h]

/-- Reversal conjugates the path-algebra action to that of the inverse word. -/
theorem reversal_conj (k : Type t) [CommSemiring k] (hw : HasUniqueSteps w) :
    (LinearEquiv.conjAlgEquiv k (reversal k w)).toAlgHom.comp (action k w) =
      action k w.reverse := by
  apply algHom_ext_vertexIdempotent_ofArrow
  · intro i
    refine conj_action_of_basis _ fun x => ?_
    rw [action_vertexIdempotent, action_vertexIdempotent, rev_vertex,
      apply_ite (reversal k w), reversal_single, map_zero]
  · intro i j e
    refine conj_action_of_basis _ fun x => ?_
    by_cases h : ∃ y, Step e x y
    · obtain ⟨y, hy⟩ := h
      rw [action_ofArrow k hw hy, action_ofArrow k hw.reverse hy.rev, reversal_single]
    · have h' : ¬ ∃ y, Step e x.rev y := by
        rintro ⟨y, hy⟩
        obtain ⟨z, rfl⟩ := (revEquiv w).surjective y
        rw [revEquiv_apply] at hy
        exact h ⟨z, step_rev_iff.mp hy⟩
      rw [action_ofArrow_eq_zero k h, action_ofArrow_eq_zero k h', map_zero]

/-- The basis reversal intertwines the actions of every element of the path algebra. -/
theorem reversal_action (hw : HasUniqueSteps w) (r : pathAlgebra k Q) (v : Position w →₀ k) :
    reversal k w (action k w r v) = action k w.reverse r (reversal k w v) := by
  rw [← reversal_conj k hw]
  -- Evaluate the composite algebra homomorphism before cancelling the inverse.
  change _ = (LinearEquiv.conjAlgEquiv k (reversal k w)) (action k w r) (reversal k w v)
  rw [LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.symm_apply_apply]

end TauCeti.PathAlgebra.Position
