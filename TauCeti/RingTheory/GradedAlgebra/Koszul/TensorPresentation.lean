/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Generators
public import TauCeti.RingTheory.GradedAlgebra.PieceActions
public import TauCeti.LinearAlgebra.TensorAlgebra.Relative.Basic

/-!
# The relative tensor algebra on the degree-one piece

Multiplication on each side gives each homogeneous piece a bimodule structure over the
degree-zero ring. Evaluating words gives an algebra map from the tensor algebra on the
degree-one piece to the original algebra. This map is surjective when degrees zero and one
generate the algebra, in particular for a right Koszul algebra.

This construction accompanies the first-presentation development adapted from an earlier
unpublished formalization by The Tau Ceti contributors.
-/

public noncomputable section

open MulOpposite

namespace TauCeti.InternalGrading

universe u v

variable {k : Type v} {A : Type u}

attribute [local instance] pieceLeftModule pieceRightModule pieceLeftTower pieceRightTower
  pieceActionsComm

variable [CommRing k] [Ring A] [Algebra k A]

section RelativeTensor

variable (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

/-- The tensor algebra over the degree-zero ring of its degree-one bimodule. -/
abbrev degreeOneTensorAlgebra := RelativeTensorAlgebra k (G.piece 0) (G.piece 1)

/-- The copy of the degree-zero ring in the relative tensor algebra. -/
abbrev degreeOneTensorBase : G.piece 0 →ₐ[k] G.degreeOneTensorAlgebra :=
  RelativeTensorAlgebra.base k (G.piece 0) (G.piece 1)

/-- The degree-one generators of the relative tensor algebra. -/
abbrev degreeOneTensorGenerator : G.piece 1 →ₗ[k] G.degreeOneTensorAlgebra :=
  RelativeTensorAlgebra.ι k (G.piece 0) (G.piece 1)

/-- Evaluation at the actual degree-zero and degree-one elements of the graded algebra. -/
def degreeOneTensorEval : G.degreeOneTensorAlgebra →ₐ[k] A :=
  RelativeTensorAlgebra.lift (S := G.piece 0) (SetLike.GradeZero.subalgebra G.piece).val
    (G.piece 1).subtype (fun _ _ => rfl) (fun _ _ => rfl)

/-- Tensor evaluation is the relative tensor lift of the degree-zero and degree-one inclusions. -/
theorem degreeOneTensorEval_eq_lift :
    G.degreeOneTensorEval =
      (RelativeTensorAlgebra.lift (S := G.piece 0) (SetLike.GradeZero.subalgebra G.piece).val
        (G.piece 1).subtype (fun _ _ => rfl) (fun _ _ => rfl) :
          G.degreeOneTensorAlgebra →ₐ[k] A) := by
  rfl

/-- Evaluation on tensor length zero agrees with the inclusion of the base. -/
@[simp] theorem degreeOneTensorEval_base (s : G.piece 0) :
    G.degreeOneTensorEval (G.degreeOneTensorBase s) = s.val :=
  RelativeTensorAlgebra.lift_base _ _ _ _ _

/-- Evaluation on tensor length one agrees with the inclusion of degree one. -/
@[simp] theorem degreeOneTensorEval_generator (v : G.piece 1) :
    G.degreeOneTensorEval (G.degreeOneTensorGenerator v) = v.val :=
  RelativeTensorAlgebra.lift_ι_apply _ _ _ _ _

/-- Tensor evaluation has image the subalgebra generated in degrees zero and one. -/
theorem range_degreeOneTensorEval :
    G.degreeOneTensorEval.range = Algebra.adjoin k ((G.piece 0 : Set A) ∪ G.piece 1) := by
  have hb : G.degreeOneTensorEval ∘ G.degreeOneTensorBase = Subtype.val :=
    funext G.degreeOneTensorEval_base
  have hv : G.degreeOneTensorEval ∘ G.degreeOneTensorGenerator = Subtype.val :=
    funext G.degreeOneTensorEval_generator
  rw [← Algebra.map_top G.degreeOneTensorEval,
    ← RelativeTensorAlgebra.adjoin_range_base_union_range_ι k (G.piece 0) (G.piece 1),
    AlgHom.map_adjoin]
  simp only [Set.image_union, ← Set.range_comp, hb, hv]
  rw [Subtype.range_val, Subtype.range_val]

/-- Evaluation is surjective when degrees zero and one generate the algebra. -/
theorem degreeOneTensorEval_surjective_of_adjoin_eq_top
    (h : Algebra.adjoin k ((G.piece 0 : Set A) ∪ (G.piece 1 : Set A)) = ⊤) :
    Function.Surjective G.degreeOneTensorEval := by
  rw [← AlgHom.range_eq_top, G.range_degreeOneTensorEval, h]

end RelativeTensor

/-- Evaluation is surjective for a right Koszul algebra. -/
theorem IsRightKoszul.degreeOneTensorEval_surjective {G : InternalGrading k A ℤ}
    [GradedAlgebra G.piece] (h : G.IsRightKoszul) : Function.Surjective G.degreeOneTensorEval :=
  G.degreeOneTensorEval_surjective_of_adjoin_eq_top h.adjoin_eq_top

end TauCeti.InternalGrading
