/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.QuadraticCover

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

private theorem quadraticCoverMk_surjective : Function.Surjective G.quadraticCoverMk := by
  intro x
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (I :=
    (RelativeQuadraticAlgebra.relationIdeal G.degreeTwoRelations).asIdeal) x
  exact ⟨t, (RelativeQuadraticAlgebra.mk_eq_quotient_mk G.degreeTwoRelations t).trans ht⟩

/-- The quadratic approximation maps onto the subalgebra generated in degrees zero and one. -/
theorem range_quadraticCoverEval :
    G.quadraticCoverEval.range = Algebra.adjoin k ((G.piece 0 : Set A) ∪ G.piece 1) := by
  have he : G.quadraticCoverEval.comp G.quadraticCoverMk = G.degreeOneTensorEval :=
    AlgHom.ext G.quadraticCoverEval_mk
  rw [← Algebra.map_top G.quadraticCoverEval,
    ← (AlgHom.range_eq_top _).2 G.quadraticCoverMk_surjective,
    ← AlgHom.range_comp, he, ← Algebra.map_top G.degreeOneTensorEval,
    ← RelativeTensorAlgebra.adjoin_range_base_union_range_ι k (G.piece 0) (G.piece 1),
    AlgHom.map_adjoin, Set.image_union, ← Set.range_comp, ← Set.range_comp]
  have hb : G.degreeOneTensorEval ∘ G.degreeOneTensorBase = Subtype.val :=
    funext G.degreeOneTensorEval_base
  have hv : G.degreeOneTensorEval ∘ G.degreeOneTensorGenerator = Subtype.val :=
    funext G.degreeOneTensorEval_generator
  rw [hb, hv, Subtype.range_val, Subtype.range_val]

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
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h
    ext t
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      ← G.quadraticCoverEval_mk, TwoSidedIdeal.mem_asIdeal,
      ← RelativeQuadraticAlgebra.mk_eq_zero_iff]
    exact ⟨h _, fun ht => by rw [ht, map_zero]⟩
  · intro h x
    obtain ⟨t, rfl⟩ := G.quadraticCoverMk_surjective x
    rw [G.quadraticCoverEval_mk, RelativeQuadraticAlgebra.mk_eq_zero_iff,
      ← TwoSidedIdeal.mem_asIdeal, ← h, RingHom.mem_ker]
    exact id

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
