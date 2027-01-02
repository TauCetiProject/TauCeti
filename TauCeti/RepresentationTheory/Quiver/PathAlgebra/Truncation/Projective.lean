/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Ideal
public import TauCeti.Algebra.Module.GradedModule.Opposite
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Grading
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Coordinates
import TauCeti.RingTheory.Idempotents.Hom

/-!
# Graded right projectives in truncated path algebras

A vertex gives a graded projective right ideal. Left multiplication by an arrow
gives a map from the projective at its source, shifted by one, to the projective
at its target. The map is `TauCeti.cornerToSpanSingletonHom` applied to the
corresponding corner in the opposite algebra.

See Assem, Simson and Skowroński, *Elements of the Representation Theory of
Associative Algebras I*, Chapter II. Adapted from the unpublished drafts
`BoundThreeVertexProjectives` and `BoundThreeVertexArrowMap` by the Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.PathAlgebra.Truncation

open CategoryTheory GradedModuleCat InternalGrading MulOpposite

universe u v w
variable (k : Type w) [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q] (n : ℕ)

attribute [local instance] integerGradedAlgebra

/-- The class of a stationary path has degree zero. -/
theorem vertexClass_mem_piece_zero (i : Q) :
    vertexClass k n i ∈ (arrowIdealQuotientGrading k Q n).piece 0 := by
  rw [arrowIdealQuotientGrading, ofDecomposition_piece]
  exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
    (vertexIdempotent_mem_integerGrade_zero k Q i)

/-- The class of an arrow has degree one. -/
theorem arrowClass_mem_piece_one {i j : Q} (a : i ⟶ j) :
    arrowClass k n a ∈ (arrowIdealQuotientGrading k Q n).piece 1 := by
  rw [arrowIdealQuotientGrading, ofDecomposition_piece]
  apply TauCeti.GradedAlgebra.mk_mem_quotientPiece (integerGrade k Q) (arrowIdeal k Q ^ n)
  rw [← Nat.cast_one, integerGrade_ofNat]
  exact ofArrow_mem_grade_one a

/-- The right ideal of a vertex is homogeneous. -/
theorem isHomogeneous_span_op_vertexClass (i : Q) :
    (Ideal.span {op (vertexClass k n i)} : Ideal (algebra k Q n)ᵐᵒᵖ).IsHomogeneous
      (arrowIdealQuotientGrading k Q n).opposite.piece :=
  Ideal.isHomogeneous_span_singleton _
    ⟨0, ((arrowIdealQuotientGrading k Q n).op_mem_opposite_piece_iff _ _).2
      (vertexClass_mem_piece_zero k n i)⟩

/-- The graded projective right ideal at vertex `i`. -/
abbrev rightProjective (i : Q) :
    GradedModuleCat (arrowIdealQuotientGrading k Q n).opposite.piece :=
  ofIdeal _ _ (isHomogeneous_span_op_vertexClass k n i)

instance (i : Q) : Projective (rightProjective k n i) :=
  projective_ofIdeal_span_singleton (isIdempotentElem_vertexClass k n i).op
    (isHomogeneous_span_op_vertexClass k n i)

local notation "P" => rightProjective k n

/-- The distinguished generator of the right projective at a vertex. -/
abbrev vertexGenerator (i : Q) : P i := spanSingletonGenerator (op (vertexClass k n i))

/-- The underlying element of the projective generator is the vertex idempotent. -/
theorem unop_val_vertexGenerator (i : Q) :
    (vertexGenerator k n i).val.unop = vertexClass k n i := by
  rw [vertexGenerator, coe_spanSingletonGenerator, unop_op]

/-- Every element of the right projective is fixed on the left by its vertex idempotent. -/
@[simp] theorem vertexClass_mul_unop_val (i : Q) (x : P i) :
    vertexClass k n i * x.val.unop = x.val.unop := by
  simpa only [unop_mul, unop_op] using congrArg unop
    ((mem_span_singleton_iff_mul_eq_self (isIdempotentElem_vertexClass k n i).op).1 x.prop)

/-- Left multiplication by an arrow is a degree-zero map on its shifted source projective. -/
def arrowMap {i j : Q} (arr : i ⟶ j) : (P i).shiftObj 1 ⟶ P j := by
  have hc : op (arrowClass k n arr) ∈
      cornerSubmodule k (op (vertexClass k n i)) (op (vertexClass k n j)) := by
    refine (mem_cornerSubmodule_iff k (isIdempotentElem_vertexClass k n i).op
      (isIdempotentElem_vertexClass k n j).op).mpr ?_
    rw [← op_mul, arrowClass_mul_vertexClass, ← op_mul, vertexClass_mul_arrowClass]
  apply ofHom (cornerToSpanSingletonHom ⟨_, hc⟩)
  refine LinearMap.isHomogeneous_def.2 fun p x hx => ?_
  rw [add_zero]
  apply (mem_ofIdeal_piece_iff (isHomogeneous_span_op_vertexClass k n j)).2
  have hx' := (mem_ofIdeal_piece_iff (isHomogeneous_span_op_vertexClass k n i)).1
    (((P i).mem_shiftObj_piece_iff 1 p x).1 hx)
  have ha := ((arrowIdealQuotientGrading k Q n).op_mem_opposite_piece_iff _ _).2
    (arrowClass_mem_piece_one k n arr)
  have h := SetLike.mul_mem_graded hx' ha
  rw [sub_add_cancel] at h
  rw [coe_cornerToSpanSingletonHom_apply]
  exact h

-- Keep the shifted domain of the linear map out of the simplifier's lookup key.
/-- Evaluation on an underlying right ideal element is quotient multiplication. -/
@[simp] theorem unop_val_arrowMap_hom_apply {i j : Q} (arr : i ⟶ j) (x : P i) :
    MulOpposite.unop ((no_index ((arrowMap k n arr).hom x)).val) =
      arrowClass k n arr * x.val.unop := by
  rw [arrowMap, hom_ofHom, coe_cornerToSpanSingletonHom_apply, unop_mul, unop_op]

/-- Each arrow sends its source generator to its own class. -/
theorem unop_val_arrowMap_hom_vertexGenerator {i j : Q} (arr : i ⟶ j) :
    ((arrowMap k n arr).hom (vertexGenerator k n i)).val.unop = arrowClass k n arr := by
  rw [unop_val_arrowMap_hom_apply, unop_val_vertexGenerator, arrowClass_mul_vertexClass]

/-- An arrow map kills precisely the elements whose coordinates on paths short
enough to survive appending the arrow all vanish. -/
theorem arrowMap_hom_apply_eq_zero_iff {i j : Q} (a : i ⟶ j) (x : P i) :
    (arrowMap k n a).hom x = 0 ↔
      ∀ p : ShortPath Q n, p.val.2.2.length + 1 < n →
        (arrowIdealQuotientBasis k Q n).repr x.val.unop p = 0 := by
  constructor
  · intro hx p hp
    have hm : arrowClass k n a * x.val.unop = 0 := by
      rw [← unop_val_arrowMap_hom_apply, hx, Submodule.coe_zero, unop_zero]
    classical
    by_cases ht : p.val.2.1 = i
    · exact (arrowClass_mul_eq_zero_iff k n a x.val.unop).mp hm p ht hp
    · rw [← vertexClass_mul_unop_val k n i x, repr_vertexClass_mul, ite_eq_right ht]
  · intro hx
    apply Subtype.ext
    apply unop_injective
    rw [unop_val_arrowMap_hom_apply, Submodule.coe_zero, unop_zero]
    exact (arrowClass_mul_eq_zero_iff k n a x.val.unop).2 fun p _ hp => hx p hp

/-- An arrow starting at a vertex without incoming arrows gives a monomorphism
when the truncation keeps arrows. -/
theorem mono_arrowMap_of_isEmpty (hn : 1 < n) {i j : Q} (a : i ⟶ j)
    [IsEmpty ((s : Q) × (s ⟶ i))] : Mono (arrowMap k n a) := by
  apply (GradedModuleCat.mono_iff_injective (arrowMap k n a)).2
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  have hn' := Nat.zero_lt_of_lt hn
  have hc := (arrowMap_hom_apply_eq_zero_iff k n a x).mp hx (vertexIndex hn' i)
    (by simpa only [Quiver.Path.length_nil, Nat.zero_add] using hn)
  apply Subtype.ext
  apply unop_injective
  rw [Submodule.coe_zero, unop_zero, ← vertexClass_mul_unop_val k n i x,
    vertexClass_mul_of_isEmpty k n hn' i, hc, zero_smul]

end TauCeti.PathAlgebra.Truncation
