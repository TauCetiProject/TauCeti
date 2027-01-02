/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Projective
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Two.Coordinates

/-!
# Graded right projectives modulo the square of the arrow ideal

The square-zero relation makes every arrow map kill the arrow classes in its
source projective. At a vertex without incoming arrows an outgoing arrow map
is injective. At a vertex with one incoming arrow the kernel of any outgoing
arrow map is the image of the shifted incoming arrow map.

The proofs adapt the unpublished drafts `BoundThreeVertexProjectives`,
`BoundThreeVertexArrowMap`, `BoundThreeVertexObstruction` and `BoundThreeVertexResolution`
by the Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.PathAlgebra.Truncation.Two

open CategoryTheory GradedModuleCat MulOpposite

universe u v w
variable (k : Type w) [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

local notation "C" => Module.Basis.repr (arrowIdealQuotientBasis k Q 2)
local notation "P" => rightProjective k 2

/-- An arrow starting at a vertex without incoming arrows gives a monomorphism. -/
instance mono_arrowMap_of_isEmpty {i j : Q} (a : i ⟶ j)
    [IsEmpty ((s : Q) × (s ⟶ i))] : Mono (arrowMap k 2 a) := by
  apply (GradedModuleCat.mono_iff_injective (arrowMap k 2 a)).2
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  let c := C x.val.unop (vertexIndex i)
  have he : x.val.unop = c • vertexClass k 2 i :=
    (vertexClass_mul_val_unop k 2 i x).symm.trans
      (vertexClass_mul_of_isEmpty k i x.val.unop)
  have hz := (val_unop_arrowMap_hom_apply k 2 a x).symm.trans
    (congrArg (fun y : P j => y.val.unop) hx)
  rw [Submodule.coe_zero, unop_zero, arrowClass_mul, smul_arrowClass_eq_zero_iff] at hz
  have hc : c = 0 := hz
  apply Subtype.ext
  apply unop_injective
  exact he.trans (hc ▸ zero_smul k _)

/-- An outgoing arrow kills only multiples of the unique incoming arrow in its source
projective. -/
theorem val_unop_eq_smul_arrowClass_of_arrowClass_mul_eq_zero {i j l : Q}
    (a : i ⟶ j) (b : j ⟶ l) [Subsingleton ((s : Q) × (s ⟶ j))] (x : P j)
    (hx : arrowClass k 2 b * x.val.unop = 0) :
    x.val.unop = C x.val.unop (arrowIndex a) • arrowClass k 2 a := by
  rw [arrowClass_mul, smul_arrowClass_eq_zero_iff] at hx
  have he := (vertexClass_mul_val_unop k 2 j x).symm.trans
    (vertexClass_mul_of_subsingleton k a x.val.unop)
  simpa only [hx, zero_smul, zero_add] using he

/-- At a vertex with one incoming arrow, the shifted incoming arrow map and any
outgoing arrow map are exact. -/
theorem exact_arrowMap_arrowMap {i j l : Q} (a : i ⟶ j) (b : j ⟶ l)
    [Subsingleton ((s : Q) × (s ⟶ j))] :
    Function.Exact ((shiftFunctor 1).map (arrowMap k 2 a)).hom
      (arrowMap k 2 b).hom := by
  intro x
  constructor
  · intro hx
    have hz := (val_unop_arrowMap_hom_apply k 2 b x).symm.trans
      (congrArg (fun y : P l => y.val.unop) hx)
    let c := C x.val.unop (arrowIndex a)
    refine ⟨c • vertexGenerator k 2 i, ?_⟩
    apply Subtype.ext
    apply unop_injective
    rw [hom_shiftFunctor_map, val_unop_arrowMap_hom_apply]
    rw [Submodule.coe_smul_of_tower, unop_smul, mul_smul_comm, val_unop_vertexGenerator,
      arrowClass_mul_vertexClass]
    exact (val_unop_eq_smul_arrowClass_of_arrowClass_mul_eq_zero k a b x hz).symm
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    apply unop_injective
    rw [val_unop_arrowMap_hom_apply, hom_shiftFunctor_map, val_unop_arrowMap_hom_apply]
    rw [← mul_assoc, arrowClass_mul_arrowClass, zero_mul]
    simp

end TauCeti.PathAlgebra.Truncation.Two
