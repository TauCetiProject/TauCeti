/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Ideal
public import TauCeti.Algebra.Module.GradedModule.Opposite
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Grading
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Two.Coordinates
import TauCeti.RingTheory.Idempotents.Hom

/-!
# Graded right projectives modulo the square of the arrow ideal

A vertex gives a graded projective right ideal. Left multiplication by an arrow
gives a map from the projective at its source, shifted by one, to the projective
at its target. The map is `TauCeti.cornerToSpanSingletonHom` applied to the
corresponding corner in the opposite algebra.

See Assem, Simson and Skowroński, *Elements of the Representation Theory of
Associative Algebras I*, Chapter II. Adapted from the unpublished drafts
`BoundThreeVertexProjectives` and `BoundThreeVertexArrowMap` by the Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.PathAlgebra.Truncation.Two

open CategoryTheory GradedModuleCat InternalGrading MulOpposite

universe u v w
variable (k : Type w) [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

attribute [local instance] integerGradedAlgebra

/-- The class of a stationary path has degree zero. -/
theorem vertexClass_mem (i : Q) : vertexClass k i ∈ (arrowIdealQuotientGrading k Q 2).piece 0 := by
  rw [arrowIdealQuotientGrading, ofDecomposition_piece]
  exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
    (vertexIdempotent_mem_integerGrade_zero k Q i)

/-- The class of an arrow has degree one. -/
theorem arrowClass_mem {i j : Q} (a : i ⟶ j) :
    arrowClass k a ∈ (arrowIdealQuotientGrading k Q 2).piece 1 := by
  rw [arrowIdealQuotientGrading, ofDecomposition_piece]
  apply TauCeti.GradedAlgebra.mk_mem_quotientPiece (integerGrade k Q) (arrowIdeal k Q ^ 2)
  rw [← Nat.cast_one, integerGrade_ofNat]
  exact ofArrow_mem_grade_one a

/-- The right ideal of a vertex is homogeneous. -/
theorem vertexRightIdeal_homogeneous (i : Q) :
    (Ideal.span {op (vertexClass k i)} : Ideal (algebra k Q)ᵐᵒᵖ).IsHomogeneous
      (arrowIdealQuotientGrading k Q 2).opposite.piece :=
  Ideal.isHomogeneous_span_singleton _
    ⟨0, ((arrowIdealQuotientGrading k Q 2).op_mem_opposite_piece_iff _ _).2 (vertexClass_mem k i)⟩

/-- The graded projective right ideal at vertex `i`. -/
abbrev rightProjective (i : Q) :
    GradedModuleCat (arrowIdealQuotientGrading k Q 2).opposite.piece :=
  ofIdeal _ _ (vertexRightIdeal_homogeneous k i)

instance (i : Q) : Projective (rightProjective k i) :=
  projective_ofIdeal_span_singleton (vertexClass_idempotent k i).op
    (vertexRightIdeal_homogeneous k i)

local notation "P" => rightProjective k

/-- The distinguished generator of the right projective at a vertex. -/
abbrev vertexGenerator (i : Q) : P i := spanSingletonGenerator (op (vertexClass k i))

/-- The underlying element of the projective generator is the vertex idempotent. -/
@[simp] theorem vertexGenerator_val (i : Q) :
    (vertexGenerator k i).val.unop = vertexClass k i := by
  rw [vertexGenerator, coe_spanSingletonGenerator, unop_op]

/-- Every element of the right projective is fixed on the left by its vertex idempotent. -/
@[simp] theorem projective_fixed (i : Q) (x : P i) :
    vertexClass k i * x.val.unop = x.val.unop := by
  simpa only [unop_mul, unop_op] using congrArg unop
    ((mem_span_singleton_iff_mul_eq_self (vertexClass_idempotent k i).op).1 x.prop)

/-- Left multiplication by an arrow is a degree-zero map on its shifted source projective. -/
def arrowMap {i j : Q} (arr : i ⟶ j) : (P i).shiftObj 1 ⟶ P j := by
  have hc : op (arrowClass k arr) ∈
      cornerSubmodule k (op (vertexClass k i)) (op (vertexClass k j)) := by
    refine (mem_cornerSubmodule_iff k (vertexClass_idempotent k i).op
      (vertexClass_idempotent k j).op).mpr ?_
    rw [← op_mul, arrowClass_mul_vertexClass, ← op_mul, vertexClass_mul_arrowClass]
  apply ofHom (cornerToSpanSingletonHom ⟨_, hc⟩)
  refine LinearMap.isHomogeneous_def.2 fun p x hx => ?_
  rw [add_zero]
  apply (mem_ofIdeal_piece_iff (vertexRightIdeal_homogeneous k j)).2
  have hx' := (mem_ofIdeal_piece_iff (vertexRightIdeal_homogeneous k i)).1
    (((P i).mem_shiftObj_piece_iff 1 p x).1 hx)
  have ha := ((arrowIdealQuotientGrading k Q 2).op_mem_opposite_piece_iff _ _).2
    (arrowClass_mem k arr)
  have h := SetLike.mul_mem_graded hx' ha
  rw [sub_add_cancel] at h
  rw [coe_cornerToSpanSingletonHom_apply]
  exact h

/-- Evaluation on an underlying right ideal element is quotient multiplication. -/
theorem arrowMap_val {i j : Q} (arr : i ⟶ j) (x : P i) :
    ((arrowMap k arr).hom x).val.unop = arrowClass k arr * x.val.unop := by
  rw [arrowMap, hom_ofHom, coe_cornerToSpanSingletonHom_apply, unop_mul, unop_op]

/-- Each arrow sends its source generator to its own class. -/
@[simp] theorem arrowMap_generator {i j : Q} (arr : i ⟶ j) :
    ((arrowMap k arr).hom (vertexGenerator k i)).val.unop = arrowClass k arr := by
  rw [arrowMap_val, vertexGenerator_val, arrowClass_mul_vertexClass]

end TauCeti.PathAlgebra.Truncation.Two
