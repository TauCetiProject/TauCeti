/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Yoneda.BoundLine.Coordinates
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Grading
public import TauCeti.Algebra.Category.GradedModuleCat.Ideal
public import TauCeti.Algebra.Module.GradedModule.Opposite
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.Algebra.Group.Idempotent
import TauCeti.RingTheory.TwoSidedIdeal.Homogeneous

/-!
# The graded right projectives of the bound line

In the quotient by `ba`, multiplication by `a` injects the first right projective into
the middle one. The image is the kernel of multiplication by `b`. Both arrows have
weight one. Starting at the sink projective and moving up its resolution,
the two differentials have source shifts one and two, respectively.

The projectives are the homogeneous ideals of the opposite algebra, using
`TauCeti.GradedModuleCat.ofIdeal`. See Assem, Simson and Skowroński, *Elements
of the Representation Theory of Associative Algebras I*, Chapter II, for the
description of vertex projectives by paths.

This adapts the unpublished drafts `BoundThreeVertexProjectives`,
`BoundThreeVertexArrowMap`, `BoundThreeVertexObstruction` and `BoundThreeVertexResolution`
by the Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.PathAlgebra.BoundLine

open CategoryTheory GradedModuleCat InternalGrading MulOpposite

variable (k : Type*) [CommRing k]
local notation "V" => LineQuiver 3
local notation "π" => Ideal.Quotient.mk (arrowIdeal k V ^ 2)
local notation "C" => Module.Basis.repr (arrowIdealQuotientBasis k V 2)

attribute [local instance] integerGradedAlgebra

/-- The grading induced by path length on the bound quotient. -/
abbrev quotientPiece := TauCeti.GradedAlgebra.quotientPiece (integerGrade k V) (arrowIdeal k V ^ 2)

/-- The arrow ideal squared is homogeneous for the integral path grading. -/
theorem homogeneous_arrowIdeal_sq :
    (arrowIdeal k V ^ 2).IsHomogeneous (integerGrade k V) := by
  rw [← relationIdeal_eq]
  apply TwoSidedIdeal.homogeneous_span
  rintro _ (rfl : _ = ofArrow lastArrow * ofArrow firstArrow)
  refine ⟨(2 : ℕ), ?_⟩
  rw [integerGrade_ofNat]
  exact SetLike.mul_mem_graded (ofArrow_mem_grade_one lastArrow) (ofArrow_mem_grade_one firstArrow)

instance : GradedAlgebra (quotientPiece k) :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ _ (homogeneous_arrowIdeal_sq k)

/-- The internal grading used to form graded right modules. -/
abbrev quotientGrading := ofDecomposition (quotientPiece k)

/-- Vertex idempotents remain idempotent in the quotient. -/
theorem vertexClass_idempotent (i : V) : IsIdempotentElem (vertexClass k i) :=
  (show IsIdempotentElem (vertexIdempotent k i) from vertexIdempotent_mul_self i).map π

/-- The class of a stationary path has degree zero. -/
theorem vertexClass_mem (i : V) : vertexClass k i ∈ (quotientGrading k).piece 0 := by
  rw [quotientGrading, ofDecomposition_piece]
  exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
    (vertexIdempotent_mem_integerGrade_zero k V i)

/-- The class of an arrow has degree one. -/
theorem arrowClass_mem {i j : V} (a : i ⟶ j) :
    arrowClass k a ∈ (quotientGrading k).piece 1 := by
  rw [quotientGrading, ofDecomposition_piece]
  apply TauCeti.GradedAlgebra.mk_mem_quotientPiece (integerGrade k V) (arrowIdeal k V ^ 2)
  rw [← Nat.cast_one, integerGrade_ofNat]
  exact ofArrow_mem_grade_one a

/-- The right ideal of a vertex is homogeneous. -/
theorem vertexRightIdeal_homogeneous (i : V) :
    (Ideal.span {op (vertexClass k i)} : Ideal (algebra k)ᵐᵒᵖ).IsHomogeneous
      (quotientGrading k).opposite.piece :=
  Ideal.isHomogeneous_span_singleton _
    ⟨0, ((quotientGrading k).op_mem_opposite_piece_iff _ _).2 (vertexClass_mem k i)⟩

/-- The graded projective right ideal at vertex `i`. -/
abbrev rightProjective (i : V) : GradedModuleCat (quotientGrading k).opposite.piece :=
  ofIdeal _ _ (vertexRightIdeal_homogeneous k i)

instance (i : V) : Projective (rightProjective k i) :=
  projective_ofIdeal_span_singleton (vertexClass_idempotent k i).op
    (vertexRightIdeal_homogeneous k i)

/-- The target on the left and source on the right fix the arrow class. -/
theorem arrowClass_endpoints {i j : V} (arr : i ⟶ j) :
    vertexClass k j * arrowClass k arr = arrowClass k arr ∧
      arrowClass k arr * vertexClass k i = arrowClass k arr := by
  exact ⟨(map_mul π _ _).symm.trans (congrArg π (vertexIdempotent_mul_ofArrow_self arr)),
    (map_mul π _ _).symm.trans (congrArg π (ofArrow_mul_vertexIdempotent_self arr))⟩

/-- All products of two arrow classes vanish in the square-zero quotient. -/
@[simp] theorem arrowClass_mul_arrowClass {i j s t : V} (b : s ⟶ t) (a : i ⟶ j) :
    arrowClass k b * arrowClass k a = 0 := by
  unfold arrowClass
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Submodule.pow_succ, Submodule.pow_one]
  exact Submodule.mul_mem_mul (ofArrow_mem_arrowIdeal b) (ofArrow_mem_arrowIdeal a)

local notation "P" => rightProjective k

/-- The distinguished generator of the right projective at a vertex. -/
abbrev vertexGenerator (i : V) : P i := spanSingletonGenerator (op (vertexClass k i))

/-- Left multiplication by an arrow is a degree-zero map on its shifted source projective. -/
def arrowMap {i j : V} (arr : i ⟶ j) : (P i).shiftObj 1 ⟶ P j := by
  let f : (P i).shiftObj 1 →ₗ[(algebra k)ᵐᵒᵖ] P j := {
    toFun := fun x => ⟨x.val * op (arrowClass k arr), by
      apply (mem_span_singleton_iff_mul_eq_self (vertexClass_idempotent k j).op).2
      rw [mul_assoc]
      exact congrArg (x.val * ·) (congrArg op (arrowClass_endpoints k arr).1)⟩
    map_add' := fun x y => Subtype.ext (add_mul x.val y.val _)
    map_smul' := fun b x => Subtype.ext (mul_assoc b x.val _)
  }
  apply ofHom f
  refine LinearMap.isHomogeneous_def.2 fun p x hx => ?_
  rw [add_zero]
  apply (mem_ofIdeal_piece_iff (vertexRightIdeal_homogeneous k j)).2
  have hx' := (mem_ofIdeal_piece_iff (vertexRightIdeal_homogeneous k i)).1
    (((P i).mem_shiftObj_piece_iff 1 p x).1 hx)
  have ha := ((quotientGrading k).op_mem_opposite_piece_iff _ _).2 (arrowClass_mem k arr)
  have h := SetLike.mul_mem_graded hx' ha
  rw [sub_add_cancel] at h
  exact h

/-- Evaluation on an underlying right ideal element is actual quotient multiplication. -/
theorem arrowMap_val {i j : V} (arr : i ⟶ j) (x : P i) :
    ((arrowMap k arr).hom x).val.unop = arrowClass k arr * x.val.unop := by
  unfold arrowMap
  rfl

/-- Each arrow sends the projective generator at its source to its own class. -/
@[simp] theorem arrowMap_generator {i j : V} (arr : i ⟶ j) :
    ((arrowMap k arr).hom (vertexGenerator k i)).val.unop = arrowClass k arr := by
  rw [arrowMap_val, vertexGenerator, coe_spanSingletonGenerator, unop_op,
    (arrowClass_endpoints k arr).2]

private theorem projective_fixed (i : V) (x : P i) :
    vertexClass k i * x.val.unop = x.val.unop :=
  congrArg unop ((mem_span_singleton_iff_mul_eq_self (vertexClass_idempotent k i).op).1 x.prop)

private theorem scalar_arrow_zero {i j : V} (arr : i ⟶ j) (c : k)
    (hc : c • arrowClass k arr = 0) : c = 0 := by
  have hC := congrArg (fun z => C z (arrowIndex arr)) hc
  simpa only [map_smul, smul_apply, repr_arrowClass, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, map_zero, zero_apply] using hC

/-- The projective at the first vertex maps injectively by the first arrow. -/
instance mono_firstArrow : Mono (arrowMap k firstArrow) := by
  apply (GradedModuleCat.mono_iff_injective (arrowMap k firstArrow)).2
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  let c := C x.val.unop (vertexIndex first)
  have he : x.val.unop = c • vertexClass k first :=
    (projective_fixed k first x).symm.trans (first_mul k x.val.unop)
  have hz := (arrowMap_val k firstArrow x).symm.trans
    (congrArg (fun y : P middle => y.val.unop) hx)
  rw [he, mul_smul_comm, (arrowClass_endpoints k firstArrow).2] at hz
  have hc := scalar_arrow_zero k firstArrow c hz
  apply Subtype.ext
  apply unop_injective
  exact he.trans (hc ▸ zero_smul k _)

/-- Multiplying the middle projective by the last arrow kills precisely the multiples of the
first arrow. -/
theorem lastArrow_kernel (x : P middle) (hx : arrowClass k lastArrow * x.val.unop = 0) :
    x.val.unop = C x.val.unop (arrowIndex firstArrow) • arrowClass k firstArrow := by
  let c := C x.val.unop (vertexIndex middle)
  let s := C x.val.unop (arrowIndex firstArrow)
  have he : x.val.unop = c • vertexClass k middle + s • arrowClass k firstArrow :=
    (projective_fixed k middle x).symm.trans (middle_mul k x.val.unop)
  have hz : c • arrowClass k lastArrow = 0 := by
    calc
      _ = arrowClass k lastArrow *
          (c • vertexClass k middle + s • arrowClass k firstArrow) := by
        rw [mul_add, mul_smul_comm, mul_smul_comm, (arrowClass_endpoints k lastArrow).2,
          arrowClass_mul_arrowClass, smul_zero, add_zero]
      _ = 0 := (congrArg (arrowClass k lastArrow * ·) he.symm).trans hx
  have hc := scalar_arrow_zero k lastArrow c hz
  simpa only [hc, zero_smul, zero_add] using he

/-- The two arrow maps are exact after shifting the first by one. -/
theorem arrowMaps_exact : Function.Exact ((shiftFunctor 1).map (arrowMap k firstArrow)).hom
    (arrowMap k lastArrow).hom := by
  intro x
  constructor
  · intro hx
    have hz := (arrowMap_val k lastArrow x).symm.trans
      (congrArg (fun y : P last => y.val.unop) hx)
    let c := C x.val.unop (arrowIndex firstArrow)
    refine ⟨c • vertexGenerator k first, ?_⟩
    apply Subtype.ext
    apply unop_injective
    rw [hom_shiftFunctor_map, arrowMap_val]
    -- The shifted ideal uses the restricted scalar action on its underlying subtype.
    change arrowClass k firstArrow * (c • (vertexGenerator k first).val.unop) = _
    rw [mul_smul_comm, ← arrowMap_val, arrowMap_generator]
    exact (lastArrow_kernel k x hz).symm
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    apply unop_injective
    rw [arrowMap_val, hom_shiftFunctor_map, arrowMap_val, ← mul_assoc,
      arrowClass_mul_arrowClass, zero_mul]
    rfl

/-- A lift of `b` through multiplication by `b` still sends `a` to `a`. -/
theorem mul_firstArrow_of_lastArrow_mul (x : P middle)
    (hx : arrowClass k lastArrow * x.val.unop = arrowClass k lastArrow) :
    x.val.unop * arrowClass k firstArrow = arrowClass k firstArrow := by
  let y := x - vertexGenerator k middle
  have hy : y.val.unop = x.val.unop - vertexClass k middle := by
    simp [y, vertexGenerator]
  have hk := lastArrow_kernel k y (by
    rw [hy, mul_sub, (arrowClass_endpoints k lastArrow).2, hx, sub_self])
  have hz : y.val.unop * arrowClass k firstArrow = 0 := by
    rw [hk, smul_mul_assoc, arrowClass_mul_arrowClass, smul_zero]
  rw [hy, sub_mul, (arrowClass_endpoints k firstArrow).1] at hz
  exact sub_eq_zero.mp hz

end TauCeti.PathAlgebra.BoundLine
