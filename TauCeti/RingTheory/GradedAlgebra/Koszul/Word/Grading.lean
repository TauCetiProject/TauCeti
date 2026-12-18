/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/- Adapted from an earlier unpublished formalization by The Tau Ceti contributors. -/

module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Quadraticity
public import TauCeti.RingTheory.GradedAlgebra.Koszul.QuadraticCover.Grading
import TauCeti.Algebra.GradedFunLike

/-!
# Word length in the canonical quadratic presentation

For a right Koszul algebra, evaluation reflects the tensor-length grading because
it is injective. Surjectivity then identifies each length piece with the corresponding
homogeneous component of the algebra.
-/

public noncomputable section

namespace TauCeti.InternalGrading

universe u v

variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    {G : InternalGrading k A ℤ} [GradedAlgebra G.piece]

attribute [local instance] pieceLeftModule pieceRightModule pieceLeftTower pieceRightTower
  pieceActionsComm

open RelativeQuadraticAlgebra

/-- A class has degree `p` in the quadratic cover exactly when its evaluation has degree `p`. -/
theorem IsRightKoszul.mem_quadraticCoverLengthGrading_piece_iff (h : G.IsRightKoszul)
    (p : ℤ) (x : G.quadraticCover) :
    x ∈ G.quadraticCoverLengthGrading.piece p ↔ G.quadraticCoverEval x ∈ G.piece p :=
  (Graded.map_mem_iff_of_injective_of_map_mem G.quadraticCoverLengthGrading.piece
    G.piece G.quadraticCoverEval h.quadraticCoverEval_injective
    (fun _ _ hx ↦ G.quadraticCoverEval_mem hx)).symm

/-- Evaluation takes the length-`n` submodule onto the given degree-`n` piece. -/
theorem IsRightKoszul.map_quadraticCoverEval_lengthPiece (h : G.IsRightKoszul) (n : ℕ) :
    (lengthPiece G.degreeTwoRelations n).map G.quadraticCoverEval.toLinearMap =
      G.piece (n : ℤ) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact G.quadraticCoverEval_mem_of_mem_lengthPiece hx
  · intro y hy
    obtain ⟨x, rfl⟩ := h.quadraticCoverEval_surjective y
    rw [← G.quadraticCoverLengthGrading_piece_natCast]
    exact Submodule.mem_map_of_mem ((h.mem_quadraticCoverLengthGrading_piece_iff _ x).2 hy)

/-- Evaluation restricts to a ground-linear equivalence between words of length `n` and
the given homogeneous component of internal degree `n`. -/
def IsRightKoszul.quadraticCoverLengthEquiv (h : G.IsRightKoszul)
    (n : ℕ) : lengthPiece G.degreeTwoRelations n ≃ₗ[k] G.piece (n : ℤ) :=
  (h.quadraticCoverEquiv.toLinearEquiv.submoduleMap (lengthPiece G.degreeTwoRelations n)).trans
    (LinearEquiv.ofEq _ _ (by
      rw [AlgEquiv.toLinearEquiv_toLinearMap, h.quadraticCoverEquiv_toLinearMap,
        h.map_quadraticCoverEval_lengthPiece]))

-- Ignore bundled type keys affected by numeric cast normalization so both rules match
-- degree-zero and degree-one applications across module boundaries.
/-- The equivalence on a word-length submodule applies the canonical evaluation. -/
@[simp] theorem IsRightKoszul.coe_quadraticCoverLengthEquiv_apply (h : G.IsRightKoszul) (n : ℕ)
    (x : lengthPiece G.degreeTwoRelations n) :
    (DFunLike.coe (F := no_index _) (h.quadraticCoverLengthEquiv n) x).val =
      G.quadraticCoverEval x.val := by
  rw [quadraticCoverLengthEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.submoduleMap_apply]
  exact h.quadraticCoverEquiv_apply _

/-- The inverse equivalence on a homogeneous component agrees with the inverse canonical
algebra equivalence. -/
@[simp] theorem IsRightKoszul.coe_quadraticCoverLengthEquiv_symm_apply (h : G.IsRightKoszul)
    (n : ℕ) (a : G.piece (n : ℤ)) :
    (DFunLike.coe (α := no_index _)
      (LinearEquiv.symm (M₂ := no_index _) (h.quadraticCoverLengthEquiv n)) a).val =
      h.quadraticCoverEquiv.symm a.val := by
  apply h.quadraticCoverEval_injective
  rw [h.quadraticCoverEval_quadraticCoverEquiv_symm,
    ← h.coe_quadraticCoverLengthEquiv_apply n, LinearEquiv.apply_symm_apply]

/-- The recursive lift of a homogeneous element lies in the corresponding word-length piece. -/
theorem IsRightKoszul.quadraticWordLift_mem_lengthPiece (h : G.IsRightKoszul) (n : ℕ)
    (a : G.piece (n : ℤ)) : h.quadraticWordLift n a ∈ lengthPiece G.degreeTwoRelations n := by
  rw [← G.quadraticCoverLengthGrading_piece_natCast, h.mem_quadraticCoverLengthGrading_piece_iff,
    h.quadraticCoverEval_quadraticWordLift]
  exact a.prop

/-- The inverse of canonical evaluation is also homogeneous of degree zero. -/
theorem IsRightKoszul.isHomogeneous_quadraticCoverEquiv_symm (h : G.IsRightKoszul) :
    LinearMap.IsHomogeneous h.quadraticCoverEquiv.symm.toLinearEquiv.toLinearMap G.piece
      G.quadraticCoverLengthGrading.piece 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  rw [h.mem_quadraticCoverLengthGrading_piece_iff, LinearEquiv.coe_toLinearMap,
    AlgEquiv.coe_toLinearEquiv, h.quadraticCoverEval_quadraticCoverEquiv_symm]
  simpa using hx

end TauCeti.InternalGrading
