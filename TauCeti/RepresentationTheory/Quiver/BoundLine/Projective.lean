/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Head
public import TauCeti.RepresentationTheory.Quiver.BoundLine.Coordinates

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

open CategoryTheory GradedModuleCat MulOpposite Truncation Truncation.Two

variable (k : Type*) [CommRing k]
local notation "C" => Module.Basis.repr (arrowIdealQuotientBasis k (LineQuiver 3) 2)
local notation "P" => rightProjective k 2

/-- At the source the head projection already identifies the projective with its head. -/
def firstHeadIso : P first ≅ rightHead k 2 first :=
  have := isIso_rightHeadπ_of_isEmpty k 2 first
  asIso (rightHeadπ k 2 first)

/-- The identification of the first projective with its head uses the quotient projection. -/
@[simp] theorem firstHeadIso_hom : (firstHeadIso k).hom = rightHeadπ k 2 first := by
  rw [firstHeadIso, asIso_hom]

/-- The projective at the first vertex maps injectively by the first arrow. -/
instance mono_arrowMap_firstArrow : Mono (arrowMap k 2 firstArrow) := by
  apply (GradedModuleCat.mono_iff_injective (arrowMap k 2 firstArrow)).2
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  let c := C x.val.unop (vertexIndex first)
  have he : x.val.unop = c • vertexClass k 2 first :=
    (vertexClass_mul_val_unop k 2 first x).symm.trans (vertexClass_first_mul k x.val.unop)
  have hz := (arrowMap_val k 2 firstArrow x).symm.trans
    (congrArg (fun y : P middle => y.val.unop) hx)
  rw [Submodule.coe_zero, unop_zero, arrowClass_mul, smul_arrowClass_eq_zero_iff] at hz
  have hc : c = 0 := hz
  apply Subtype.ext
  apply unop_injective
  exact he.trans (hc ▸ zero_smul k _)

/-- Multiplying the middle projective by the last arrow kills precisely the multiples of the
first arrow. -/
theorem val_unop_eq_smul_arrowClass_of_lastArrow_mul_eq_zero (x : P middle)
    (hx : arrowClass k 2 lastArrow * x.val.unop = 0) :
    x.val.unop = C x.val.unop (arrowIndex firstArrow) • arrowClass k 2 firstArrow := by
  rw [arrowClass_mul, smul_arrowClass_eq_zero_iff] at hx
  have he := (vertexClass_mul_val_unop k 2 middle x).symm.trans
    (vertexClass_middle_mul k x.val.unop)
  simpa only [hx, zero_smul, zero_add] using he

/-- The two arrow maps are exact after shifting the first by one. -/
theorem exact_arrowMap_firstArrow_arrowMap_lastArrow :
    Function.Exact ((shiftFunctor 1).map (arrowMap k 2 firstArrow)).hom
      (arrowMap k 2 lastArrow).hom := by
  intro x
  constructor
  · intro hx
    have hz := (arrowMap_val k 2 lastArrow x).symm.trans
      (congrArg (fun y : P last => y.val.unop) hx)
    let c := C x.val.unop (arrowIndex firstArrow)
    refine ⟨c • vertexGenerator k 2 first, ?_⟩
    apply Subtype.ext
    apply unop_injective
    rw [hom_shiftFunctor_map, arrowMap_val]
    rw [Submodule.coe_smul_of_tower, unop_smul, mul_smul_comm, vertexGenerator_val,
      arrowClass_mul_vertexClass]
    exact (val_unop_eq_smul_arrowClass_of_lastArrow_mul_eq_zero k x hz).symm
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    apply unop_injective
    rw [arrowMap_val, hom_shiftFunctor_map, arrowMap_val]
    rw [← mul_assoc, arrowClass_mul_arrowClass, zero_mul]
    simp

end TauCeti.PathAlgebra.BoundLine
