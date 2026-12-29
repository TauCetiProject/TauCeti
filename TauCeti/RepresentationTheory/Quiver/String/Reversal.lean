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
noncomputable def reverseLinearEquiv (w : Path a b) :
    (Position w →₀ k) ≃ₗ[k] (Position w.reverse →₀ k) :=
  Finsupp.domLCongr (reverseEquiv w)

@[simp]
theorem reverseLinearEquiv_single (x : Position w) (c : k) :
    reverseLinearEquiv k w (Finsupp.single x c) = Finsupp.single x.reverse c := by
  rw [reverseLinearEquiv, Finsupp.domLCongr_single, reverseEquiv_apply]

variable {k : Type t} [CommSemiring k] [Finite Q]

private theorem conj_action_of_basis (r : pathAlgebra k Q)
    (h : ∀ x : Position w, reverseLinearEquiv k w (action k w r (Finsupp.single x 1)) =
      action k w.reverse r (Finsupp.single x.reverse 1)) :
    (LinearEquiv.conjAlgEquiv k (reverseLinearEquiv k w)) (action k w r) =
      action k w.reverse r := by
  refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
  obtain ⟨x, rfl⟩ := (reverseEquiv w).surjective y
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, reverseEquiv_apply,
    LinearEquiv.conjAlgEquiv_apply_apply]
  rw [← reverseLinearEquiv_single, LinearEquiv.symm_apply_apply, reverseLinearEquiv_single, h]

/-- Reversal conjugates the path-algebra action to that of the inverse word. -/
theorem reverseLinearEquiv_conj (k : Type t) [CommSemiring k] (w : Path a b) :
    (LinearEquiv.conjAlgEquiv k (reverseLinearEquiv k w)).toAlgHom.comp (action k w) =
      action k w.reverse := by
  apply algHom_ext_vertexIdempotent_ofArrow
  · intro i
    refine conj_action_of_basis _ fun x => ?_
    rw [action_vertexIdempotent_single, action_vertexIdempotent_single, reverse_vertex,
      apply_ite (reverseLinearEquiv k w), reverseLinearEquiv_single, map_zero]
  · intro i j e
    refine conj_action_of_basis _ fun x => ?_
    rw [action_ofArrow_single, action_ofArrow_single, map_sum]
    refine Finset.sum_equiv (reverseEquiv w) ?_ ?_
    · intro y
      simp only [mem_destinations, reverseEquiv_apply, step_reverse_iff]
    · intro y _
      rw [reverseLinearEquiv_single, reverseEquiv_apply]

/-- Basis reversal intertwines the actions of every element of the path algebra. -/
theorem reverseLinearEquiv_action (r : pathAlgebra k Q) (v : Position w →₀ k) :
    reverseLinearEquiv k w (action k w r v) = action k w.reverse r (reverseLinearEquiv k w v) := by
  rw [← reverseLinearEquiv_conj k w, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.symm_apply_apply]

end TauCeti.PathAlgebra.Position
