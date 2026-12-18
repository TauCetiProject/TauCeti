/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/- Adapted from an earlier unpublished formalization by The Tau Ceti contributors. -/

module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Quadraticity
public import TauCeti.RingTheory.GradedAlgebra.QuadraticCover.Grading

/-!
# Word length in the canonical quadratic presentation

For a right Koszul algebra, the recursive word lift preserves length and the inverse of
canonical evaluation is homogeneous of degree zero. The general length equivalence applies
with the bijectivity of evaluation proved in `Koszul/Quadraticity`.
-/

public noncomputable section

namespace TauCeti.InternalGrading

universe u v

variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    {G : InternalGrading k A ℤ} [GradedAlgebra G.piece]

attribute [local instance] pieceLeftModule pieceRightModule pieceLeftTower pieceRightTower
  pieceActionsComm

open RelativeQuadraticAlgebra

/-- The recursive lift of a homogeneous element lies in the corresponding word-length piece. -/
theorem IsRightKoszul.quadraticWordLift_mem_lengthPiece (h : G.IsRightKoszul) (n : ℕ)
    (a : G.piece (n : ℤ)) : h.quadraticWordLift n a ∈ lengthPiece G.degreeTwoRelations n := by
  rw [← G.quadraticCoverLengthGrading_piece_natCast,
    G.mem_quadraticCoverLengthGrading_piece_iff h.quadraticCoverEval_injective,
    h.quadraticCoverEval_quadraticWordLift]
  exact a.prop

/-- The inverse of canonical evaluation is also homogeneous of degree zero. -/
theorem IsRightKoszul.isHomogeneous_quadraticCoverEquiv_symm (h : G.IsRightKoszul) :
    LinearMap.IsHomogeneous h.quadraticCoverEquiv.symm.toLinearEquiv.toLinearMap G.piece
      G.quadraticCoverLengthGrading.piece 0 := by
  rw [AlgEquiv.toLinearEquiv_symm]
  apply LinearMap.IsHomogeneous.linearEquiv_symm
  rw [AlgEquiv.toLinearEquiv_toLinearMap, h.quadraticCoverEquiv_toLinearMap]
  exact G.isHomogeneous_quadraticCoverEval

end TauCeti.InternalGrading
