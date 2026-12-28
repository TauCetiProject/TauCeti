/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.QuadraticCover.Basic

/-!
# Image and kernel criteria for the quadratic cover

The image of evaluation is the subalgebra generated in degrees zero and one.
Injectivity says precisely that the relations among the generators follow from the
quadratic relations. Together these criteria characterize quadratic presentations
without assuming Koszulity or nonnegativity.
-/

public section

namespace TauCeti.InternalGrading

attribute [local instance] pieceLeftModule pieceRightModule pieceLeftTower pieceRightTower
  pieceActionsComm

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

/-- The quadratic approximation maps onto the subalgebra generated in degrees zero and one. -/
theorem range_quadraticCoverEval :
    G.quadraticCoverEval.range = Algebra.adjoin k ((G.piece 0 : Set A) ∪ G.piece 1) := by
  have hs : Function.Surjective G.quadraticCoverMk :=
    RelativeQuadraticAlgebra.mk_surjective G.degreeTwoRelations
  rw [← G.range_degreeOneTensorEval, ← G.quadraticCoverEval_comp_quadraticCoverMk]
  exact SetLike.coe_injective (hs.range_comp G.quadraticCoverEval).symm

/-- The quadratic cover surjects exactly when degrees zero and one generate. -/
theorem quadraticCoverEval_surjective_iff :
    Function.Surjective G.quadraticCoverEval ↔
      Algebra.adjoin k ((G.piece 0 : Set A) ∪ G.piece 1) = ⊤ := by
  rw [← AlgHom.range_eq_top, G.range_quadraticCoverEval]

/-- Evaluation is injective exactly when the balanced degree-two relations generate the
entire kernel of tensor evaluation as a two-sided ideal. -/
theorem quadraticCoverEval_injective_iff :
    Function.Injective G.quadraticCoverEval ↔
      RingHom.ker G.degreeOneTensorEval.toRingHom =
        (RelativeQuadraticAlgebra.relationIdeal G.degreeTwoRelations).asIdeal := by
  rw [← G.quadraticCoverEval_comp_quadraticCoverMk]
  exact RelativeQuadraticAlgebra.injective_iff_ker_comp_mk G.degreeTwoRelations _

/-- The canonical evaluation is bijective exactly for a quadratic presentation over degree
zero, with generators given by the degree-one piece. -/
theorem quadraticCoverEval_bijective_iff :
    Function.Bijective G.quadraticCoverEval ↔
      Algebra.adjoin k ((G.piece 0 : Set A) ∪ G.piece 1) = ⊤ ∧
        RingHom.ker G.degreeOneTensorEval.toRingHom =
          (RelativeQuadraticAlgebra.relationIdeal G.degreeTwoRelations).asIdeal := by
  rw [Function.Bijective, G.quadraticCoverEval_injective_iff, G.quadraticCoverEval_surjective_iff,
    and_comm]

end TauCeti.InternalGrading
