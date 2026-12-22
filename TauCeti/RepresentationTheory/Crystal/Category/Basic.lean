/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import TauCeti.RepresentationTheory.Crystal.Basic
import Mathlib.CategoryTheory.Elementwise

/-!
# The category of normal crystals

`TauCeti.NormalCrystalCat P b` bundles normal crystals over a root datum `P` with base `b`, with
strict morphisms (`TauCeti.NormalCrystal.StrictHom`) as morphisms. Its isomorphisms are the strict
isomorphisms (`TauCeti.NormalCrystal.StrictIso`).

## Main definitions and results

* `TauCeti.NormalCrystalCat`: the bundled category, with object constructor `of`.
* `TauCeti.NormalCrystalCat.Hom.hom` and `TauCeti.NormalCrystalCat.ofHom`: conversions between
  categorical morphisms and strict morphisms.
* `TauCeti.NormalCrystalCat.hom_id`, `TauCeti.NormalCrystalCat.hom_comp`,
  `TauCeti.NormalCrystalCat.hom_ofHom`, `TauCeti.NormalCrystalCat.ofHom_hom`: the conversion laws.
* `TauCeti.NormalCrystalCat.hom_ext`: equality of morphisms from their strict morphisms.
* `TauCeti.NormalCrystal.StrictIso.toIso` and `CategoryTheory.Iso.toStrictIso`: conversion
  between strict isomorphisms and categorical isomorphisms.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.
-/

public section

open CategoryTheory

universe x u v w

namespace TauCeti

variable {ι : Type u} {X : Type v} {Y : Type w} [AddCommGroup X] [AddCommGroup Y]

/-- Normal crystals over the root datum `P` with base `b`, as objects of a category whose
morphisms are the strict morphisms. -/
structure NormalCrystalCat (P : RootDatum ι X Y) (b : P.Base) where
  /-- The underlying type. -/
  carrier : Type x
  /-- The normal crystal structure. -/
  crystal : NormalCrystal P b carrier

namespace NormalCrystalCat

variable {P : RootDatum ι X Y} {b : P.Base}

instance : CoeSort (NormalCrystalCat.{x} P b) (Type x) :=
  ⟨NormalCrystalCat.carrier⟩

/-- Bundle a normal crystal. -/
abbrev of {B : Type x} (c : NormalCrystal P b B) : NormalCrystalCat.{x} P b := ⟨B, c⟩

/-- A strict morphism between bundled normal crystals. -/
@[ext]
structure Hom (c d : NormalCrystalCat.{x} P b) where
  /-- The underlying strict morphism. Use `Hom.hom` to access it. -/
  hom' : NormalCrystal.StrictHom c.crystal d.crystal

instance : Category (NormalCrystalCat.{x} P b) where
  Hom c d := Hom c d
  id c := ⟨NormalCrystal.StrictHom.id c.crystal⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance : ConcreteCategory (NormalCrystalCat.{x} P b)
    (fun c d ↦ NormalCrystal.StrictHom c.crystal d.crystal) where
  hom := Hom.hom'
  ofHom := Hom.mk
  id_apply x := NormalCrystal.StrictHom.id_apply x
  comp_apply f g x := NormalCrystal.StrictHom.comp_apply f.hom' x g.hom'

variable {c d e : NormalCrystalCat.{x} P b}

/-- The strict morphism underlying a categorical morphism. -/
abbrev Hom.hom (f : c ⟶ d) : NormalCrystal.StrictHom c.crystal d.crystal :=
  ConcreteCategory.hom f

/-- Regard a strict morphism as a categorical morphism. -/
abbrev ofHom (f : NormalCrystal.StrictHom c.crystal d.crystal) : c ⟶ d :=
  ConcreteCategory.ofHom f

@[simp]
theorem hom_id : (𝟙 c : c ⟶ c).hom = NormalCrystal.StrictHom.id c.crystal := rfl

@[simp]
theorem hom_comp (f : c ⟶ d) (g : d ⟶ e) : (f ≫ g).hom = g.hom.comp f.hom := rfl

@[simp]
theorem hom_ofHom (f : NormalCrystal.StrictHom c.crystal d.crystal) : (ofHom f).hom = f := rfl

@[simp]
theorem ofHom_hom (f : c ⟶ d) : ofHom f.hom = f := rfl

@[simp]
theorem ofHom_id : ofHom (NormalCrystal.StrictHom.id c.crystal) = 𝟙 c := rfl

@[simp]
theorem ofHom_comp (f : NormalCrystal.StrictHom c.crystal d.crystal)
    (g : NormalCrystal.StrictHom d.crystal e.crystal) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

/-- Morphisms are equal if their underlying strict morphisms agree. -/
@[ext]
theorem hom_ext {f g : c ⟶ d} (h : f.hom = g.hom) : f = g := ConcreteCategory.ext h

end NormalCrystalCat

namespace NormalCrystal.StrictIso

variable {P : RootDatum ι X Y} {b : P.Base} {B B' : Type x}
  {c : NormalCrystal P b B} {d : NormalCrystal P b B'}

/-- A strict isomorphism of normal crystals is an isomorphism in `TauCeti.NormalCrystalCat`. -/
def toIso (ψ : StrictIso c d) : NormalCrystalCat.of c ≅ NormalCrystalCat.of d where
  hom := NormalCrystalCat.ofHom ψ.toStrictHom
  inv := NormalCrystalCat.ofHom ψ.symm.toStrictHom
  hom_inv_id := by ext x; simp
  inv_hom_id := by ext x; simp

@[simp]
theorem toIso_hom (ψ : StrictIso c d) : ψ.toIso.hom = NormalCrystalCat.ofHom ψ.toStrictHom := (rfl)

@[simp]
theorem toIso_inv (ψ : StrictIso c d) :
    ψ.toIso.inv = NormalCrystalCat.ofHom ψ.symm.toStrictHom := (rfl)

end NormalCrystal.StrictIso

end TauCeti

namespace CategoryTheory.Iso

open TauCeti

variable {ι : Type u} {X : Type v} {Y : Type w} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base} {c d : NormalCrystalCat.{x} P b}

/-- An isomorphism in `TauCeti.NormalCrystalCat` is a strict isomorphism of normal crystals. -/
def toStrictIso (e : c ≅ d) : NormalCrystal.StrictIso c.crystal d.crystal where
  toFun := e.hom.hom
  invFun := e.inv.hom
  left_inv x := by simp
  right_inv y := by simp
  wt_toFun := e.hom.hom.wt_apply
  e_toFun := e.hom.hom.e_apply

@[simp]
theorem toStrictIso_apply (e : c ≅ d) (x : c) : e.toStrictIso x = e.hom.hom x := (rfl)

@[simp]
theorem toStrictIso_symm_apply (e : c ≅ d) (y : d) : e.toStrictIso.symm y = e.inv.hom y :=
  EquivLike.injective e.toStrictIso (by simp)

@[simp]
theorem toStrictIso_toIso (e : c ≅ d) : e.toStrictIso.toIso = e := by
  ext x
  simp

end CategoryTheory.Iso

namespace TauCeti.NormalCrystal.StrictIso

variable {ι : Type u} {X : Type v} {Y : Type w} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base} {B B' : Type x}
  {c : NormalCrystal P b B} {d : NormalCrystal P b B'}

@[simp]
theorem toIso_toStrictIso (ψ : StrictIso c d) : ψ.toIso.toStrictIso = ψ := by
  ext x
  -- `simp` alone stops at `ψ.toIso.toStrictIso x = ψ x`: it does not fire
  -- `Iso.toStrictIso_apply` on the coercion at the bundled objects `of c`, `of d`.
  rw [CategoryTheory.Iso.toStrictIso_apply]
  simp

end TauCeti.NormalCrystal.StrictIso
