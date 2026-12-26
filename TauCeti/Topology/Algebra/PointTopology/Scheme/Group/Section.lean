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

Let `A` be a monoid scheme over `Spec k`. Its `k`-points (`TauCeti.SchemePointTopology.Points`)
are its sections over `Spec k`, that is the morphisms from the monoidal unit of the category of
schemes over `Spec k`, and this identification is an isomorphism of monoids
(`TauCeti.SchemePointTopology.unitHomMulEquiv`, obtained from
`AlgebraicGeometry.specSectionsMulEquiv`). Left multiplication by a section `Q` moves a point `p`
to the product `Q * p` (`TauCeti.SchemePointTopology.val_comp_mulLeft_left`).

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

variable {k : Type u} [CommRing k] (A : Over (Spec (.of k))) [MonObj A]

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
