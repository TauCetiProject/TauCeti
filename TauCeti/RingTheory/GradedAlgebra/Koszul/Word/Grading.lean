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

For a right Koszul algebra, the recursive word lift preserves length. The general length
equivalence and graded inverse apply with the bijectivity of evaluation proved in
`Koszul/Quadraticity`.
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

end TauCeti.InternalGrading
