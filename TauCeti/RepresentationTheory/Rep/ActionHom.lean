/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.CategoryTheory.Action.Preadditive

/-!
# The representation on morphisms between objects with a group action

For objects `A` and `B` with an action of a group `G` in a preadditive category, `Action.homRep` is
the integral representation on the morphisms `A.V ⟶ B.V`, where `G` acts by conjugation. It is
functorial in `A` and `B` (`Action.homRepMap`) and in the category (`Action.homRepMapFunctor`).
-/

public section

open CategoryTheory

namespace Action

universe v

variable {C : Type*} [Category.{v} C] [Preadditive C] {G : Type*} [Group G]

/-- The integral representation of `G` on the morphisms `A.V ⟶ B.V`, by conjugation. -/
-- Maps out of this representation are applied to morphisms, so its carrier must reduce to them.
@[expose]
noncomputable def homRep (A B : Action C G) : Rep.{v} ℤ G :=
  letI := A.homDistribMulAction B
  Rep.ofDistribMulAction ℤ G (A.V ⟶ B.V)

/-- Conjugation precomposes with the inverse action and postcomposes with the action. -/
@[simp]
lemma homRep_ρ_apply (A B : Action C G) (g : G) (f : A.V ⟶ B.V) :
    (A.homRep B).ρ g f = (A.ρ g⁻¹).asHom ≫ f ≫ (B.ρ g).asHom :=
  A.homDistribMulAction_smul B g f

/-- Composition with equivariant morphisms on both sides, `f ↦ p ≫ f ≫ q`. -/
noncomputable def homRepMap {A A' B B' : Action C G} (p : A' ⟶ A) (q : B ⟶ B') :
    A.homRep B ⟶ A'.homRep B' :=
  Rep.ofHom
    { toLinearMap :=
        ((Preadditive.leftComp _ p.hom).comp (Preadditive.rightComp _ q.hom)).toIntLinearMap
      isIntertwining' := fun g ↦ LinearMap.ext fun (f : A.V ⟶ B.V) ↦ by
        -- Both sides are values of linear maps at `f`, by definition.
        change p.hom ≫ ((A.homRep B).ρ g f) ≫ q.hom = (A'.homRep B').ρ g (p.hom ≫ f ≫ q.hom)
        rw [homRep_ρ_apply, homRep_ρ_apply]
        simp only [Category.assoc, ← p.comm_assoc, q.comm] }

@[simp]
lemma homRepMap_hom_apply {A A' B B' : Action C G} (p : A' ⟶ A) (q : B ⟶ B') (f : A.V ⟶ B.V) :
    (homRepMap p q).hom f = p.hom ≫ f ≫ q.hom :=
  (rfl)

@[simp]
lemma homRepMap_id (A B : Action C G) : homRepMap (𝟙 A) (𝟙 B) = 𝟙 (A.homRep B) := by
  ext (f : A.V ⟶ B.V)
  exact (homRepMap_hom_apply _ _ f).trans (by simp : 𝟙 A.V ≫ f ≫ 𝟙 B.V = f)

@[reassoc]
lemma homRepMap_comp {A A' A'' B B' B'' : Action C G} (p : A' ⟶ A) (p' : A'' ⟶ A') (q : B ⟶ B')
    (q' : B' ⟶ B'') : homRepMap (p' ≫ p) (q ≫ q') = homRepMap p q ≫ homRepMap p' q' := by
  ext (f : A.V ⟶ B.V)
  exact (homRepMap_hom_apply _ _ f).trans <|
    (by simp : (p' ≫ p).hom ≫ f ≫ (q ≫ q').hom = p'.hom ≫ (p.hom ≫ f ≫ q.hom) ≫ q'.hom)

/-- The action `f ↦ F.map f` of an additive functor on morphisms, as a map of representations. -/
noncomputable def homRepMapFunctor {D : Type*} [Category.{v} D] [Preadditive D] (F : C ⥤ D)
    [F.Additive] (A B : Action C G) :
    A.homRep B ⟶ ((F.mapAction G).obj A).homRep ((F.mapAction G).obj B) :=
  Rep.ofHom
    { toLinearMap := (F.mapAddHom (X := A.V) (Y := B.V)).toIntLinearMap
      isIntertwining' := fun g ↦ LinearMap.ext fun (f : A.V ⟶ B.V) ↦ by
        -- Both sides are values of linear maps at `f`, by definition.
        change F.map ((A.homRep B).ρ g f) =
          (((F.mapAction G).obj A).homRep ((F.mapAction G).obj B)).ρ g (F.map f)
        simp only [homRep_ρ_apply, F.map_comp]
        rfl }

@[simp]
lemma homRepMapFunctor_hom_apply {D : Type*} [Category.{v} D] [Preadditive D] (F : C ⥤ D)
    [F.Additive] (A B : Action C G) (f : A.V ⟶ B.V) :
    (homRepMapFunctor F A B).hom f = F.map f :=
  (rfl)

end Action
