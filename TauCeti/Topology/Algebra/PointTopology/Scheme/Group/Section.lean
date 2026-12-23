/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Grp.Translation
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Group

/-!
# Points over the base ring as sections

Let `A` be a scheme over `Spec k`. Its `k`-points (`TauCeti.SchemePointTopology.Points`) are the
sections of `A` over `Spec k`, that is the morphisms from the monoidal unit of the category of
schemes over `Spec k`; for a monoid scheme this identification is an isomorphism of monoids
(`TauCeti.SchemePointTopology.unitHomMulEquiv`). Left multiplication by a section `Q` moves a
point `p` to the product `Q * p` (`TauCeti.SchemePointTopology.val_comp_mulLeft_left`).

## Main definitions

* `TauCeti.SchemePointTopology.unitHomEquiv`: the `k`-points of a scheme over `Spec k` are its
  sections.
* `TauCeti.SchemePointTopology.unitHomMulEquiv`: the same identification for a monoid scheme, as
  an isomorphism of monoids.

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

/-- The structure morphism of `Spec k` as a `k`-algebra is the identity. -/
theorem spec_algebraMap_self : Spec.algebraMap k k = 𝟙 (Spec (.of k)) := by
  rw [Spec.algebraMap, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

/-- `Spec k` over itself through `Spec.algebraMap k k` is the monoidal unit. -/
noncomputable def overMkAlgebraMapSelfIso :
    Over.mk (Spec.algebraMap k k) ≅ 𝟙_ (Over (Spec (.of k))) :=
  Over.isoMk (Iso.refl _) (by simp [spec_algebraMap_self])

variable (A : Over (Spec (.of k)))

/-- The `k`-points of a scheme `A` over `Spec k` are its sections over `Spec k`. -/
noncomputable def unitHomEquiv : (𝟙_ (Over (Spec (.of k))) ⟶ A) ≃ Points (R := k) A.hom :=
  (overMkAlgebraMapSelfIso.homCongr (Iso.refl A)).symm.trans (overHomEquiv k A)

/-- The point of a section is its underlying morphism. -/
@[simp]
theorem unitHomEquiv_apply_val (P : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    (unitHomEquiv A P).val = P.left := by
  simp [unitHomEquiv, overMkAlgebraMapSelfIso]

/-- The section of a point has the point as underlying morphism. -/
@[simp]
theorem unitHomEquiv_symm_apply_left (p : Points (R := k) A.hom) :
    ((unitHomEquiv A).symm p).left = p.val := by
  rw [← unitHomEquiv_apply_val, Equiv.apply_symm_apply]

/-- The point of a section `P`, as the point of the morphism `P` from `Spec k` over itself. -/
theorem unitHomEquiv_apply (P : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    unitHomEquiv A P = overHomEquiv k A (overMkAlgebraMapSelfIso.hom ≫ P) := by
  change overHomEquiv k A (_ ≫ P ≫ 𝟙 A) = _
  rw [Category.comp_id]

/-- The identification `unitHomEquiv` of the sections of a monoid scheme with its `k`-points, as
an isomorphism of monoids. -/
noncomputable def unitHomMulEquiv [MonObj A] :
    (𝟙_ (Over (Spec (.of k))) ⟶ A) ≃* Points (R := k) A.hom where
  __ := unitHomEquiv A
  map_mul' f g := by
    change overHomEquiv k A (overMkAlgebraMapSelfIso.hom ≫ (f * g) ≫ 𝟙 A) =
      overHomEquiv k A (overMkAlgebraMapSelfIso.hom ≫ f ≫ 𝟙 A) *
        overHomEquiv k A (overMkAlgebraMapSelfIso.hom ≫ g ≫ 𝟙 A)
    rw [← overHomEquiv_mul, Category.comp_id, Category.comp_id, Category.comp_id,
      MonObj.comp_mul]

/-- The isomorphism `unitHomMulEquiv` is the bijection `unitHomEquiv`. -/
@[simp]
theorem coe_unitHomMulEquiv [MonObj A] : ⇑(unitHomMulEquiv A) = unitHomEquiv A :=
  (rfl)

/-- The inverse of the isomorphism `unitHomMulEquiv` is the inverse of `unitHomEquiv`. -/
@[simp]
theorem coe_unitHomMulEquiv_symm [MonObj A] : ⇑(unitHomMulEquiv A).symm = (unitHomEquiv A).symm :=
  (rfl)

/-- Left multiplication by a section `Q` moves a point `p` to `Q * p`. -/
theorem val_comp_mulLeft_left [MonObj A] (Q : 𝟙_ (Over (Spec (.of k))) ⟶ A)
    (p : Points (R := k) A.hom) :
    p.val ≫ (TauCeti.MonObj.mulLeft Q).left = (unitHomEquiv A Q * p).val := by
  obtain ⟨P, rfl⟩ := (overHomEquiv k A).surjective p
  rw [← map_val _ (Over.w (TauCeti.MonObj.mulLeft Q)), ← overHomEquiv_comp,
    TauCeti.MonObj.comp_mulLeft, overHomEquiv_mul, unitHomEquiv_apply,
    CartesianMonoidalCategory.toUnit_unique (CartesianMonoidalCategory.toUnit _)
      overMkAlgebraMapSelfIso.hom]

end TauCeti.SchemePointTopology
