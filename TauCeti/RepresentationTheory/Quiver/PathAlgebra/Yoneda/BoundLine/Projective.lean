/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Two.Projective
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Yoneda.BoundLine.Coordinates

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

open CategoryTheory GradedModuleCat MulOpposite Truncation.Two

variable (k : Type*) [CommRing k]
local notation "C" => Module.Basis.repr (arrowIdealQuotientBasis k (LineQuiver 3) 2)
local notation "P" => rightProjective k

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
  rw [he, mul_smul_comm, arrowClass_mul_vertexClass] at hz
  have hc := eq_zero_of_smul_arrowClass_eq_zero k firstArrow c hz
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
        simp only [mul_add, mul_smul_comm, arrowClass_mul_vertexClass,
          arrowClass_mul_arrowClass, smul_zero, add_zero]
      _ = 0 := (congrArg (arrowClass k lastArrow * ·) he.symm).trans hx
  have hc := eq_zero_of_smul_arrowClass_eq_zero k lastArrow c hz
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
    rw [arrowMap_val, hom_shiftFunctor_map, arrowMap_val]
    rw [← mul_assoc, arrowClass_mul_arrowClass, zero_mul]
    simp

/-- A lift of `b` through multiplication by `b` still sends `a` to `a`. -/
theorem mul_firstArrow_of_lastArrow_mul (x : P middle)
    (hx : arrowClass k lastArrow * x.val.unop = arrowClass k lastArrow) :
    x.val.unop * arrowClass k firstArrow = arrowClass k firstArrow := by
  let y := x - vertexGenerator k middle
  have hy : y.val.unop = x.val.unop - vertexClass k middle := by
    simp [y]
  have hk := lastArrow_kernel k y (by
    rw [hy, mul_sub, arrowClass_mul_vertexClass, hx, sub_self])
  have hz : y.val.unop * arrowClass k firstArrow = 0 := by
    rw [hk, smul_mul_assoc, arrowClass_mul_arrowClass, smul_zero]
  rw [hy, sub_mul, vertexClass_mul_arrowClass] at hz
  exact sub_eq_zero.mp hz

end TauCeti.PathAlgebra.BoundLine
