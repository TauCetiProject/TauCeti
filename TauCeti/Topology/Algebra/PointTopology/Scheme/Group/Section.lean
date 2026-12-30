/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Sections
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Group

/-!
# Points over the base ring as sections

Let `X` be a scheme over `Spec k`. Its `k`-points (`TauCeti.SchemePointTopology.Points`) are its
sections over `Spec k`, that is the morphisms from the monoidal unit of the category of schemes over
`Spec k` (`TauCeti.SchemePointTopology.unitHomEquiv`). For a monoid scheme `A` this identification
is an isomorphism of monoids (`TauCeti.SchemePointTopology.unitHomMulEquiv`). Left multiplication by
a section `Q` moves a point `p` to the product `Q * p`
(`TauCeti.SchemePointTopology.val_comp_mulLeft_left`).

## Main definitions

* `TauCeti.SchemePointTopology.unitHomEquiv`: the `k`-points of a scheme over `Spec k` are its
  sections.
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

/-- The `k`-points of a scheme `X` over `Spec k` are its sections over `Spec k`. -/
noncomputable def unitHomEquiv (X : Over (Spec (.of k))) :
    (𝟙_ (Over (Spec (.of k))) ⟶ X) ≃ Points (R := k) X.hom :=
  ((eqToIso (Scheme.Spec_asOver_self_eq_tensorUnit k)).symm.homCongr (.refl X)).trans
    (overHomEquiv k X)

/-- The point of a section `P`, as the point of the morphism `P` from `Spec k` over itself. -/
theorem unitHomEquiv_apply {X : Over (Spec (.of k))} (P : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    unitHomEquiv X P = overHomEquiv k X (CartesianMonoidalCategory.toUnit _ ≫ P) :=
  (congrArg (overHomEquiv k X) ((Iso.homCongr_apply _ _ P).trans
    (congrArg (_ ≫ ·) (Category.comp_id P)))).trans
      (congrArg (fun t ↦ overHomEquiv k X (t ≫ P)) (CartesianMonoidalCategory.toUnit_unique _ _))

/-- The point of a section is its underlying morphism. -/
@[simp]
theorem unitHomEquiv_apply_val {X : Over (Spec (.of k))} (P : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    (unitHomEquiv X P).val = P.left := by
  simp [unitHomEquiv_apply, overHomEquiv_apply_val]

/-- The section of a point has the point as underlying morphism. -/
@[simp]
theorem unitHomEquiv_symm_apply_left {X : Over (Spec (.of k))} (p : Points (R := k) X.hom) :
    ((unitHomEquiv X).symm p).left = p.val := by
  rw [← unitHomEquiv_apply_val, Equiv.apply_symm_apply]

variable (A : Over (Spec (.of k))) [MonObj A]

/-- The `k`-points of a monoid scheme `A` over `Spec k` are its sections over `Spec k`, as an
isomorphism of monoids. -/
noncomputable def unitHomMulEquiv : (𝟙_ (Over (Spec (.of k))) ⟶ A) ≃* Points (R := k) A.hom :=
  (specSectionsMulEquiv k A).trans (overHomMulEquiv k A)

/-- The point of a section `P`, as the point of the morphism `P` from `Spec k` over itself. -/
theorem unitHomMulEquiv_apply (P : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    unitHomMulEquiv A P =
      overHomEquiv k A (CartesianMonoidalCategory.toUnit _ ≫ P) :=
  (congrFun (coe_overHomMulEquiv (R := k) A) _).trans
    (congrArg (overHomEquiv k A) (specSectionsMulEquiv_apply k A P))

/-- The point of a section is its underlying morphism. -/
@[simp]
theorem unitHomMulEquiv_apply_val (P : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    (unitHomMulEquiv A P).val = P.left := by
  simp [unitHomMulEquiv_apply, overHomEquiv_apply_val]

/-- The section of a point has the point as underlying morphism. -/
@[simp]
theorem unitHomMulEquiv_symm_apply_left (p : Points (R := k) A.hom) :
    ((unitHomMulEquiv A).symm p).left = p.val := by
  rw [← unitHomMulEquiv_apply_val, MulEquiv.apply_symm_apply]

/-- Left multiplication by a section `Q` moves a point `p` to `Q * p`. -/
theorem val_comp_mulLeft_left (Q : 𝟙_ (Over (Spec (.of k))) ⟶ A)
    (p : Points (R := k) A.hom) :
    p.val ≫ (TauCeti.MonObj.mulLeft Q).left = (unitHomMulEquiv A Q * p).val := by
  obtain ⟨P, rfl⟩ := (overHomEquiv k A).surjective p
  rw [← map_val _ (Over.w (TauCeti.MonObj.mulLeft Q)), ← overHomEquiv_comp,
    TauCeti.MonObj.comp_mulLeft, overHomEquiv_mul, unitHomMulEquiv_apply,
    CartesianMonoidalCategory.toUnit_unique (CartesianMonoidalCategory.toUnit _)
      (CartesianMonoidalCategory.toUnit _)]

end TauCeti.SchemePointTopology
