/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Group

/-!
# Points of an abelian scheme over a field and of its abelian variety

Let `A` be an abelian scheme over `Spec K` for a field `K`, and let `L` be a `K`-algebra. The group
`A(L)` has two forms: the type `TauCeti.SchemePointTopology.Points`, which carries the point
topology and the analytic families, and the group `AbelianVariety.Points` of the abelian variety
`A.toAbelianVariety`, on which torsion, Tate modules and Galois actions are defined. Both consist
of the morphisms `Spec L ⟶ A` over `Spec K`, with the group law of `A`; this file identifies them,
naturally in `A`.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianScheme.pointsEquiv`: the isomorphism between the two groups.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

universe u

variable {K : Type u} [Field K] (A : AbelianScheme (Spec (.of K)))
  {B : AbelianScheme (Spec (.of K))} (L : Type u) [CommRing L] [Algebra K L]

/-- **The two groups of `L`-points of an abelian scheme** `A` over `Spec K` agree: the points of the
abelian variety `A.toAbelianVariety` are the points `TauCeti.SchemePointTopology.Points` of `A`. -/
noncomputable def pointsEquiv :
    A.toAbelianVariety.Points L ≃+ Additive (SchemePointTopology.Points (R := L) A.toOver.hom) :=
  -- The adapter `toAbelianVariety` keeps `toOver` and its group law definitionally.
  (SchemePointTopology.overHomMulEquiv L A.toOver).toAdditive

variable {A L}

/-- Corresponding points have the same underlying morphism of schemes. -/
@[simp]
theorem toMul_pointsEquiv_val (P : A.toAbelianVariety.Points L) :
    (A.pointsEquiv L P).toMul.val = P.toMul.left :=
  -- By definition of `pointsEquiv`, `(A.pointsEquiv L P).toMul` is
  -- `overHomMulEquiv L A.toOver P.toMul`. The proof is a term because `rw` does not unfold the
  -- adapter `toAbelianVariety` in the type of `P`.
  (congrArg (fun φ ↦ (φ P.toMul).val)
    (SchemePointTopology.coe_overHomMulEquiv (R := L) (A := A.toOver))).trans
      (SchemePointTopology.overHomEquiv_apply_val P.toMul)

/-- The point of `A.toAbelianVariety` of a point `Q` of `A` has the same underlying morphism of
schemes. -/
@[simp]
theorem toMul_pointsEquiv_symm_left
    (Q : Additive (SchemePointTopology.Points (R := L) A.toOver.hom)) :
    ((A.pointsEquiv L).symm Q).toMul.left = Q.toMul.val := by
  rw [← toMul_pointsEquiv_val, AddEquiv.apply_symm_apply]

/-- The identification of the two groups of points is natural in the abelian scheme. -/
theorem pointsEquiv_mapHom (f : A ⟶ B) (P : A.toAbelianVariety.Points L) :
    B.pointsEquiv L (AbelianVariety.Points.mapHom L (toAbelianVarietyHom f) P) =
      (SchemePointTopology.mapMonoidHom (R := L) (toOverHom f)).toAdditive (A.pointsEquiv L P) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [toMul_pointsEquiv_val, AbelianVariety.Points.toMul_mapHom,
    toOverHom_toAbelianVarietyHom, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    SchemePointTopology.mapMonoidHom_apply, SchemePointTopology.map_val, toMul_pointsEquiv_val]
  exact Over.comp_left _ _

end TauCeti.AlgebraicGeometry.AbelianScheme
