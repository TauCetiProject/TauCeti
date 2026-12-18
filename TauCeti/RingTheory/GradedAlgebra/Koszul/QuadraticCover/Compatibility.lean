/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.QuadraticCover.Grading
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Word.Grading
import TauCeti.Algebra.GradedFunLike

/-!
# Comparing the two gradings on a right Koszul quadratic cover

For a right Koszul algebra the grading transported through the quadratic presentation
agrees with the intrinsic tensor-length grading, since evaluation is graded and injective.
-/

public section

namespace TauCeti.InternalGrading

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {G : InternalGrading k A ℤ} [GradedAlgebra G.piece]

/-- Transport through the right Koszul presentation gives the same grading as tensor length. -/
theorem IsRightKoszul.quadraticCoverGrading_eq_lengthGrading (h : G.IsRightKoszul) :
    h.quadraticCoverGrading = G.quadraticCoverLengthGrading := by
  refine InternalGrading.ext fun p ↦ ?_
  ext x
  rw [h.mem_quadraticCoverGrading_piece_iff]
  exact Graded.map_mem_iff_of_injective_of_map_mem G.quadraticCoverLengthGrading.piece
    G.piece G.quadraticCoverEval h.quadraticCoverEval_injective
    (fun _ _ hx ↦ G.quadraticCoverEval_mem hx)

end TauCeti.InternalGrading
