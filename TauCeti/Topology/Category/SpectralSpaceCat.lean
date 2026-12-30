/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Spectral.Basic
public import Mathlib.Topology.Spectral.Hom

/-!
# The category of spectral spaces

`TauCeti.SpectralSpaceCat` is the category whose objects are spectral spaces (Mathlib's
`SpectralSpace`: T₀, quasi-compact, quasi-sober, quasi-separated, with a basis of quasi-compact
open sets) and whose morphisms are the spectral maps (Mathlib's `SpectralMap`: continuous maps
under which preimages of quasi-compact open sets are quasi-compact). It is a concrete category,
with forgetful functor to types sending a spectral map to its underlying function.

Spectral maps, rather than all continuous maps, are the morphisms because these are the maps
that pull quasi-compact open sets back to quasi-compact open sets: this is what makes the lattice
of quasi-compact open sets a contravariant functor, under which the category is dual to bounded
distributive lattices (Stone duality for spectral spaces).

A homeomorphism of spectral spaces and its inverse are spectral, so it is an isomorphism in this
category (`TauCeti.SpectralSpaceCat.isoOfHomeo`).
-/

public section

universe u

open CategoryTheory

namespace TauCeti

/-- The category of spectral spaces: a type with a topology that is a spectral space. -/
structure SpectralSpaceCat : Type (u + 1) where
  /-- The spectral space with the given underlying type. -/
  of ::
  /-- The underlying type. -/
  carrier : Type u
  [str : TopologicalSpace carrier]
  [isSpectral : SpectralSpace carrier]

attribute [instance] SpectralSpaceCat.str SpectralSpaceCat.isSpectral

namespace SpectralSpaceCat

instance : CoeSort SpectralSpaceCat.{u} (Type u) :=
  ⟨SpectralSpaceCat.carrier⟩

@[simp]
theorem coe_of (X : Type u) [TopologicalSpace X] [SpectralSpace X] : (of X : Type u) = X :=
  rfl

/-- The type of morphisms in `TauCeti.SpectralSpaceCat`. -/
@[ext]
structure Hom (X Y : SpectralSpaceCat.{u}) where
  _mkInternal ::
  /-- The underlying spectral map. -/
  hom' : SpectralMap X Y

/-- Spectral spaces form a category, with the spectral maps as morphisms. -/
instance : Category SpectralSpaceCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨SpectralMap.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance : ConcreteCategory SpectralSpaceCat.{u} (fun X Y ↦ SpectralMap X Y) where
  hom := Hom.hom'
  ofHom := Hom._mkInternal

/-- The spectral map underlying a morphism of spectral spaces. -/
abbrev Hom.hom {X Y : SpectralSpaceCat.{u}} (f : X ⟶ Y) : SpectralMap X Y :=
  ConcreteCategory.hom (C := SpectralSpaceCat) f

/-- A spectral map, as a morphism of spectral spaces. -/
abbrev ofHom {X Y : Type u} [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace Y]
    [SpectralSpace Y] (f : SpectralMap X Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := SpectralSpaceCat) f

/-- Use the `ConcreteCategory.hom` projection for `@[simps]` lemmas. -/
def Hom.Simps.hom (X Y : SpectralSpaceCat.{u}) (f : X ⟶ Y) : SpectralMap X Y :=
  f.hom

initialize_simps_projections Hom (hom' → hom)

@[ext]
theorem hom_ext {X Y : SpectralSpaceCat.{u}} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
theorem hom_id (X : SpectralSpaceCat.{u}) : (𝟙 X : X ⟶ X).hom = SpectralMap.id X :=
  rfl

@[simp]
theorem hom_comp {X Y Z : SpectralSpaceCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom :=
  rfl

@[simp]
theorem hom_ofHom {X Y : Type u} [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace Y]
    [SpectralSpace Y] (f : SpectralMap X Y) : (ofHom f).hom = f :=
  rfl

@[simp]
theorem ofHom_hom {X Y : SpectralSpaceCat.{u}} (f : X ⟶ Y) : ofHom f.hom = f :=
  rfl

@[simp]
theorem ofHom_id {X : Type u} [TopologicalSpace X] [SpectralSpace X] :
    ofHom (SpectralMap.id X) = 𝟙 (of X) :=
  rfl

@[simp]
theorem ofHom_comp {X Y Z : Type u} [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace Y]
    [SpectralSpace Y] [TopologicalSpace Z] [SpectralSpace Z] (f : SpectralMap X Y)
    (g : SpectralMap Y Z) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g :=
  rfl

theorem ofHom_apply {X Y : Type u} [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace Y]
    [SpectralSpace Y] (f : SpectralMap X Y) (x : X) : ofHom f x = f x :=
  rfl

theorem coe_id {X : SpectralSpaceCat.{u}} : (𝟙 X : X → X) = id :=
  rfl

theorem coe_comp {X Y Z : SpectralSpaceCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} :
    (f ≫ g : X → Z) = g ∘ f :=
  rfl

/-- A homeomorphism of spectral spaces is an isomorphism in the category of spectral spaces. -/
def isoOfHomeo {X Y : SpectralSpaceCat.{u}} (e : X ≃ₜ Y) : X ≅ Y where
  hom := ofHom ⟨e, e.isProperMap.isSpectralMap⟩
  inv := ofHom ⟨e.symm, e.symm.isProperMap.isSpectralMap⟩
  hom_inv_id := ConcreteCategory.hom_ext _ _ e.symm_apply_apply
  inv_hom_id := ConcreteCategory.hom_ext _ _ e.apply_symm_apply

@[simp]
theorem isoOfHomeo_hom_apply {X Y : SpectralSpaceCat.{u}} (e : X ≃ₜ Y) (x : X) :
    (isoOfHomeo e).hom x = e x :=
  (rfl)

@[simp]
theorem isoOfHomeo_inv_apply {X Y : SpectralSpaceCat.{u}} (e : X ≃ₜ Y) (y : Y) :
    (isoOfHomeo e).inv y = e.symm y :=
  (rfl)

/-- Forget that a spectral space is spectral and that its morphisms preserve compact opens
under inverse image. -/
-- Expose the object and map so that topological limits use the original carriers.
@[expose, simps]
def toTopCat : SpectralSpaceCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of X
  map f := TopCat.ofHom f.hom.toContinuousMap

/-- Forgetting to topological spaces does not change the underlying function. -/
theorem coe_toTopCat_map {X Y : SpectralSpaceCat.{u}} (f : X ⟶ Y) :
    ⇑(toTopCat.map f) = f := (rfl)

/-- A spectral map is determined by the underlying continuous map. -/
instance : toTopCat.{u}.Faithful where
  map_injective {X Y} f g h := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact ConcreteCategory.congr_hom h x

/-- The underlying topological space of a spectral space is spectral. -/
instance (X : SpectralSpaceCat.{u}) : SpectralSpace (toTopCat.obj X) :=
  inferInstanceAs (SpectralSpace X)

/-- The underlying continuous map of a spectral map is spectral. -/
theorem isSpectralMap_toTopCat_map {X Y : SpectralSpaceCat.{u}} (f : X ⟶ Y) :
    IsSpectralMap (toTopCat.map f) := by
  rw [coe_toTopCat_map]
  exact f.hom.spectral'

section

variable {J : Type*} [Category* J] (F : J ⥤ SpectralSpaceCat.{u})

/-- The diagram underlying a diagram of spectral spaces consists of spectral spaces. -/
instance (i : J) : SpectralSpace ((F ⋙ toTopCat).obj i) :=
  inferInstanceAs (SpectralSpace (toTopCat.obj (F.obj i)))

/-- The underlying diagram has spectral transition maps. -/
theorem isSpectralMap_comp_toTopCat_map {i j : J} (a : i ⟶ j) :
    IsSpectralMap ((F ⋙ toTopCat).map a) :=
  isSpectralMap_toTopCat_map (F.map a)

end

end SpectralSpaceCat

end TauCeti
