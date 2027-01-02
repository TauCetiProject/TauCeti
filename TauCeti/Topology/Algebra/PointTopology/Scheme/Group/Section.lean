/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.OverPoints.Section
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Group

/-!
# Points of a monoid scheme over the base ring as sections

The `k`-points of a scheme over `Spec k` are its sections over `Spec k`
(`TauCeti.SchemePointTopology.unitHomEquiv`). For a monoid scheme `A` this identification is an
isomorphism of monoids (`TauCeti.SchemePointTopology.unitHomMulEquiv`). Left multiplication by a
section `Q` moves a point `p` to the product `Q * p`
(`TauCeti.SchemePointTopology.val_comp_mulLeft_left`).

## Main definitions

* `TauCeti.SchemePointTopology.unitHomMulEquiv`: the `k`-points of a monoid scheme over `Spec k`
  are its sections, as an isomorphism of monoids.

## Main results

* `TauCeti.SchemePointTopology.val_comp_mulLeft_left`: left multiplication by a section `Q` sends a
  point `p` to `Q * p`.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.SchemePointTopology

variable {k : Type u} [CommRing k]

variable (A : Over (Spec (.of k))) [MonObj A]

/-- The `k`-points of a monoid scheme `A` over `Spec k` are its sections over `Spec k`, as an
isomorphism of monoids. -/
noncomputable def unitHomMulEquiv : (𝟙_ (Over (Spec (.of k))) ⟶ A) ≃* Points (R := k) A.hom where
  __ := unitHomEquiv A
  map_mul' P Q := (unitHomEquiv_apply (P * Q)).trans <|
    (congrArg (overHomEquiv k A) (MonObj.comp_mul _ P Q)).trans <|
      (overHomEquiv_mul _ _).trans <|
        congrArg₂ (· * ·) (unitHomEquiv_apply P).symm (unitHomEquiv_apply Q).symm

/-- The isomorphism `unitHomMulEquiv` is the bijection `unitHomEquiv`. -/
theorem coe_unitHomMulEquiv : ⇑(unitHomMulEquiv A) = unitHomEquiv A :=
  (rfl)

/-- The inverse of the isomorphism `unitHomMulEquiv` is the inverse of `unitHomEquiv`. -/
theorem coe_unitHomMulEquiv_symm : ⇑(unitHomMulEquiv A).symm = (unitHomEquiv A).symm :=
  (rfl)

/-- The point of a section is its underlying morphism. -/
@[simp]
theorem unitHomMulEquiv_apply_val (P : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    (unitHomMulEquiv A P).val = P.left :=
  unitHomEquiv_apply_val P

/-- The section of a point has the point as underlying morphism. -/
@[simp]
theorem unitHomMulEquiv_symm_apply_left (p : Points (R := k) A.hom) :
    ((unitHomMulEquiv A).symm p).left = p.val :=
  unitHomEquiv_symm_apply_left p

/-- Left multiplication by a section `Q` moves a point `p` to `Q * p`. -/
theorem val_comp_mulLeft_left (Q : 𝟙_ (Over (Spec (.of k))) ⟶ A)
    (p : Points (R := k) A.hom) :
    p.val ≫ (TauCeti.MonObj.mulLeft Q).left = (unitHomMulEquiv A Q * p).val := by
  obtain ⟨P, rfl⟩ := (overHomEquiv k A).surjective p
  rw [← map_val _ (Over.w (TauCeti.MonObj.mulLeft Q)), ← overHomEquiv_comp,
    TauCeti.MonObj.comp_mulLeft, overHomEquiv_mul, coe_unitHomMulEquiv, unitHomEquiv_apply,
    CartesianMonoidalCategory.toUnit_unique (CartesianMonoidalCategory.toUnit _)
      (CartesianMonoidalCategory.toUnit _)]

end TauCeti.SchemePointTopology
