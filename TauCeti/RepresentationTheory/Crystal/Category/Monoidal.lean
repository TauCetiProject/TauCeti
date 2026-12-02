/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import TauCeti.RepresentationTheory.Crystal.Category.Basic
public import TauCeti.RepresentationTheory.Crystal.WeightTwist

/-!
# The monoidal category of normal crystals

The tensor product of normal crystals (`TauCeti.NormalCrystal.tensor`, with Kashiwara's tie
convention) makes `TauCeti.NormalCrystalCat P b` a monoidal category. The tensor product of
morphisms is `TauCeti.NormalCrystal.StrictHom.tensor`, the associator is
`TauCeti.NormalCrystal.tensorAssoc`, and the unit is the one-element crystal of weight `0`,
`TauCeti.NormalCrystal.central 0`, whose unitors are the projections. Functoriality and the
inverse laws of the associator are the universe-polymorphic lemmas
`TauCeti.NormalCrystal.StrictHom.tensor_id`, `TauCeti.NormalCrystal.StrictHom.tensor_comp` and
`TauCeti.NormalCrystal.tensorAssoc_comp_tensorAssocInv`.

## Main definitions

* `TauCeti.NormalCrystalCat.instMonoidalCategory`: the monoidal structure.
* `TauCeti.NormalCrystalCat.tensorUnitCrystal`: the unit crystal, of weight `0`.
* `TauCeti.NormalCrystalCat.leftUnitorHom`, `TauCeti.NormalCrystalCat.rightUnitorHom`: the
  unitors, as strict morphisms, with inverses `leftUnitorInv` and `rightUnitorInv`.

## Main results

* `TauCeti.NormalCrystalCat.hom_tensorHom`, `TauCeti.NormalCrystalCat.hom_hom_associator` and
  their companions: the tensor product of morphisms and the associator are those of
  `TauCeti.NormalCrystal`.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.
-/

public section

open CategoryTheory MonoidalCategory

universe x u v w

namespace TauCeti.NormalCrystalCat

variable {ι : Type u} {X : Type v} {Y : Type w} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base}

open NormalCrystal

/-- The unit crystal: the one-element crystal of weight `0`. -/
abbrev tensorUnitCrystal : NormalCrystal P b PUnit.{x + 1} := central 0 (by simp)

/-- The projection `𝟙 ⊗ B → B`. -/
def leftUnitorHom (c : NormalCrystalCat.{x} P b) :
    StrictHom ((tensorUnitCrystal (P := P) (b := b)).tensor c.crystal) c.crystal where
  toFun := Prod.snd
  wt_toFun x := by simp
  e_toFun i y := by
    simpa using (c.crystal.centralTensor 0 (by simp)).e_apply i y

/-- The insertion `B → 𝟙 ⊗ B`. -/
def leftUnitorInv (c : NormalCrystalCat.{x} P b) :
    StrictHom c.crystal ((tensorUnitCrystal (P := P) (b := b)).tensor c.crystal) where
  toFun y := (PUnit.unit, y)
  wt_toFun x := by simp
  e_toFun i y := by
    simpa using (c.crystal.centralTensorInv 0 (by simp)).e_apply i y

/-- The projection `B ⊗ 𝟙 → B`. -/
def rightUnitorHom (c : NormalCrystalCat.{x} P b) :
    StrictHom (c.crystal.tensor (tensorUnitCrystal (P := P) (b := b))) c.crystal where
  toFun := Prod.fst
  wt_toFun x := by simp
  e_toFun i y := by
    simpa using (c.crystal.tensorCentral 0 (by simp)).e_apply i y

/-- The insertion `B → B ⊗ 𝟙`. -/
def rightUnitorInv (c : NormalCrystalCat.{x} P b) :
    StrictHom c.crystal (c.crystal.tensor (tensorUnitCrystal (P := P) (b := b))) where
  toFun y := (y, PUnit.unit)
  wt_toFun x := by simp
  e_toFun i y := by simp

@[simp]
theorem leftUnitorHom_apply (c : NormalCrystalCat.{x} P b) (y : PUnit.{x + 1} × c) :
    leftUnitorHom c y = y.2 := (rfl)

@[simp]
theorem leftUnitorInv_apply (c : NormalCrystalCat.{x} P b) (y : c) :
    leftUnitorInv c y = (PUnit.unit, y) := (rfl)

@[simp]
theorem rightUnitorHom_apply (c : NormalCrystalCat.{x} P b) (y : c × PUnit.{x + 1}) :
    rightUnitorHom c y = y.1 := (rfl)

@[simp]
theorem rightUnitorInv_apply (c : NormalCrystalCat.{x} P b) (y : c) :
    rightUnitorInv c y = (y, PUnit.unit) := (rfl)

instance instMonoidalCategory : MonoidalCategory (NormalCrystalCat.{x} P b) where
  tensorObj c d := of (c.crystal.tensor d.crystal)
  whiskerLeft c _ _ f := ofHom ((StrictHom.id c.crystal).tensor f.hom)
  whiskerRight f d := ofHom (f.hom.tensor (StrictHom.id d.crystal))
  tensorHom f g := ofHom (f.hom.tensor g.hom)
  tensorUnit := of tensorUnitCrystal
  associator c d e :=
    { hom := ofHom (c.crystal.tensorAssoc d.crystal e.crystal)
      inv := ofHom (c.crystal.tensorAssocInv d.crystal e.crystal)
      hom_inv_id := hom_ext (tensorAssocInv_comp_tensorAssoc ..)
      inv_hom_id := hom_ext (tensorAssoc_comp_tensorAssocInv ..) }
  leftUnitor c :=
    { hom := ofHom (leftUnitorHom c)
      inv := ofHom (leftUnitorInv c)
      hom_inv_id := by ext x : 2; simp
      inv_hom_id := by ext x : 2; simp }
  rightUnitor c :=
    { hom := ofHom (rightUnitorHom c)
      inv := ofHom (rightUnitorInv c)
      hom_inv_id := by ext x : 2; simp
      inv_hom_id := by ext x : 2; simp }
  tensorHom_def _ _ := by ext x : 2; simp
  id_tensorHom_id _ _ := hom_ext StrictHom.tensor_id
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    hom_ext (StrictHom.tensor_comp f₁.hom g₁.hom f₂.hom g₂.hom).symm
  whiskerLeft_id _ _ := by ext x : 2; simp
  id_whiskerRight _ _ := by ext x : 2; simp
  associator_naturality _ _ _ := by ext x : 2; simp
  leftUnitor_naturality _ := by ext x : 2; simp
  rightUnitor_naturality _ := by ext x : 2; simp
  pentagon _ _ _ _ := by ext x : 2; simp
  triangle _ _ := by ext x : 2; simp

variable {c c' d d' e : NormalCrystalCat.{x} P b}

@[simp]
theorem hom_tensorHom (f : c ⟶ c') (g : d ⟶ d') : (f ⊗ₘ g).hom = f.hom.tensor g.hom := rfl

@[simp]
theorem hom_whiskerLeft (f : d ⟶ d') :
    (c ◁ f).hom = (StrictHom.id c.crystal).tensor f.hom := rfl

@[simp]
theorem hom_whiskerRight (f : c ⟶ c') :
    (f ▷ d).hom = f.hom.tensor (StrictHom.id d.crystal) := rfl

@[simp]
theorem hom_hom_associator : (α_ c d e).hom.hom = c.crystal.tensorAssoc d.crystal e.crystal := rfl

@[simp]
theorem hom_inv_associator :
    (α_ c d e).inv.hom = c.crystal.tensorAssocInv d.crystal e.crystal := rfl

@[simp]
theorem hom_hom_leftUnitor : (λ_ c).hom.hom = leftUnitorHom c := rfl

@[simp]
theorem hom_inv_leftUnitor : (λ_ c).inv.hom = leftUnitorInv c := rfl

@[simp]
theorem hom_hom_rightUnitor : (ρ_ c).hom.hom = rightUnitorHom c := rfl

@[simp]
theorem hom_inv_rightUnitor : (ρ_ c).inv.hom = rightUnitorInv c := rfl

@[simp]
theorem tensorObj_carrier (c d : NormalCrystalCat.{x} P b) :
    (c ⊗ d).carrier = (c.carrier × d.carrier) := (rfl)

@[simp]
theorem tensorObj_crystal (c d : NormalCrystalCat.{x} P b) :
    (c ⊗ d).crystal = c.crystal.tensor d.crystal := (rfl)

@[simp]
theorem tensorUnit_carrier : (𝟙_ (NormalCrystalCat.{x} P b)).carrier = PUnit := (rfl)

@[simp]
theorem tensorUnit_crystal : (𝟙_ (NormalCrystalCat.{x} P b)).crystal = tensorUnitCrystal := (rfl)

end TauCeti.NormalCrystalCat
