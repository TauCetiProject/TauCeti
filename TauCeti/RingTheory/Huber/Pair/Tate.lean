/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair.Category
public import TauCeti.RingTheory.Huber.Pair.PowerBounded

/-!
# Power-bounded replacement on Tate pairs

For a functor `Y` on Tate pairs, the restriction `Y(R, R⁺) → Y(R, R°)` in the relative
compactification formula comes from a natural transformation on the test pairs.

* `TauCeti.HuberPairCat.powerBoundedFunctor` replaces the plus ring of a Tate pair by
  the ring of power-bounded elements.
* `TauCeti.HuberPairCat.toPowerBoundedNatTrans` is the natural map from the identity to
  this functor. Its component at a replaced pair and the image of each component are
  identities after identifying the double replacement with the single replacement
  (`powerBoundedFunctor_obj_obj`, `toPowerBoundedNatTrans_app_obj`,
  `powerBoundedFunctor_map_app`).

## References

* Peter Scholze, *Étale cohomology of diamonds*, Proposition 18.6, pp. 103–104.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.HuberPairCat

open Huber

/-- Replace the plus ring of a Tate pair by the ring of power-bounded elements. -/
noncomputable def powerBoundedFunctor :
    isTate.{u}.FullSubcategory ⥤ isTate.{u}.FullSubcategory where
  obj X := ⟨of (Pair.powerBounded X.obj), X.property⟩
  map {X Y} f := by
    letI : IsTateRing X.obj := X.property
    exact ObjectProperty.homMk
      (ofHom (Pair.powerBoundedHom f.hom.hom.toRingHom f.hom.hom.continuous_toRingHom))
  map_id X := by
    apply ObjectProperty.hom_ext
    apply hom_ext
    simp
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply hom_ext
    simp

variable (X : isTate.{u}.FullSubcategory)

/-- On objects the replacement keeps the Tate ring and takes its maximal plus ring. -/
-- Keep the functor visible for the two identity rules below.
theorem powerBoundedFunctor_obj :
    powerBoundedFunctor.obj X = ⟨of (Pair.powerBounded X.obj), X.property⟩ := (rfl)

/-- On maps the replacement takes the induced morphism of power-bounded pairs. -/
@[simp]
theorem powerBoundedFunctor_map_hom {X Y : isTate.{u}.FullSubcategory} (f : X ⟶ Y) :
    letI : IsTateRing X.obj := X.property
    (powerBoundedFunctor.map f).hom =
      eqToHom (congrArg (·.obj) (powerBoundedFunctor_obj X)) ≫
        ofHom (Pair.powerBoundedHom f.hom.hom.toRingHom f.hom.hom.continuous_toRingHom) ≫
        eqToHom (congrArg (·.obj) (powerBoundedFunctor_obj Y).symm) := by
  -- Both transports reduce to identities after unfolding the object assignment.
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  simp [powerBoundedFunctor]

/-- The inclusions of plus rings into the power-bounded subrings give a natural map. -/
noncomputable def toPowerBoundedNatTrans : 𝟭 _ ⟶ powerBoundedFunctor.{u} where
  app X := ObjectProperty.homMk (ofHom X.obj.pair.toPowerBounded)
  naturality {X Y} f := by
    let _ : IsTateRing X.obj := X.property
    apply ObjectProperty.hom_ext
    simpa [powerBoundedFunctor] using congrArg ofHom f.hom.hom.toPowerBounded_naturality

/-- The component at a Tate pair is its canonical morphism to the power-bounded pair. -/
@[simp]
theorem toPowerBoundedNatTrans_app_hom :
    (toPowerBoundedNatTrans.app X).hom =
      ofHom X.obj.pair.toPowerBounded ≫
        eqToHom (congrArg (·.obj) (powerBoundedFunctor_obj X).symm) := by
  simp [toPowerBoundedNatTrans, powerBoundedFunctor]

/-- Replacing the plus ring twice gives the same Tate pair as replacing it once. -/
@[simp]
theorem powerBoundedFunctor_obj_obj :
    powerBoundedFunctor.obj (powerBoundedFunctor.obj X) = powerBoundedFunctor.obj X := by
  simp [powerBoundedFunctor_obj]

/-- At a power-bounded pair the canonical morphism is the identity. -/
@[simp]
theorem toPowerBoundedNatTrans_app_obj :
    toPowerBoundedNatTrans.app (powerBoundedFunctor.obj X) =
      eqToHom (powerBoundedFunctor_obj_obj X).symm := by
  -- The two endpoints agree definitionally only after unfolding powerBoundedFunctor.
  erw [eqToHom_refl]
  apply ObjectProperty.hom_ext
  simp [toPowerBoundedNatTrans, powerBoundedFunctor]

/-- Power-bounded replacement sends each component of the natural map to an identity. -/
@[simp]
theorem powerBoundedFunctor_map_app :
    powerBoundedFunctor.map (toPowerBoundedNatTrans.app X) =
      eqToHom (powerBoundedFunctor_obj_obj X).symm := by
  -- The two endpoints agree definitionally only after unfolding powerBoundedFunctor.
  erw [eqToHom_refl]
  apply ObjectProperty.hom_ext
  apply hom_ext
  erw [ObjectProperty.FullSubcategory.id_hom, hom_id, Pair.Hom.toRingHom_id]
  let _ : IsTateRing X.obj := X.property
  simp only [powerBoundedFunctor, toPowerBoundedNatTrans]
  exact (Pair.Hom.toRingHom_powerBoundedHom X.obj.pair.toPowerBounded.toRingHom
    X.obj.pair.toPowerBounded.continuous_toRingHom).trans
      (Pair.Hom.toRingHom_toPowerBounded X.obj.pair)

end TauCeti.HuberPairCat
