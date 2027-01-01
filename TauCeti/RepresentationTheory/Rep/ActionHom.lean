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
functorial in `A` and `B` (`Action.Hom.homRepMap`) and in the category
(`CategoryTheory.Functor.mapHomRep`).

`Rep.hom_comp_apply_eq` evaluates a composite of maps of representations at a morphism `A.V ⟶ B.V`.
-/

public section

open CategoryTheory

universe v

/-- Evaluate a composite of maps of representations in two steps. It applies to elements that are
given in the underlying type of a concrete representation, such as morphisms `A.V ⟶ B.V` for
`Action.homRep A B`, where `rw` does not see them as elements of the representation. -/
lemma Rep.hom_comp_apply_eq {k G : Type*} [Ring k] [Monoid G] {X Y Z : Rep.{v} k G} {φ : X ⟶ Y}
    {ψ : Y ⟶ Z} {x : X} {y : Y} {z : Z} (h : φ.hom x = y) (h' : ψ.hom y = z) :
    (φ ≫ ψ).hom x = z := by
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, h, h']

namespace Action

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
noncomputable def Hom.homRepMap {A A' B B' : Action C G} (p : A' ⟶ A) (q : B ⟶ B') :
    A.homRep B ⟶ A'.homRep B' :=
  Rep.ofHom
    { toLinearMap :=
        ((Preadditive.leftComp _ p.hom).comp (Preadditive.rightComp _ q.hom)).toIntLinearMap
      isIntertwining' := fun g ↦ LinearMap.ext fun (f : A.V ⟶ B.V) ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply]
        -- `leftComp` and `rightComp` have no evaluation lemma, so their values are unfolded here.
        refine (congrArg _ (homRep_ρ_apply A B g f)).trans
          (.trans ?_ (homRep_ρ_apply A' B' g (p.hom ≫ f ≫ q.hom)).symm)
        exact (by simp only [Category.assoc, ← p.comm_assoc, q.comm] :
          p.hom ≫ ((A.ρ g⁻¹).asHom ≫ f ≫ (B.ρ g).asHom) ≫ q.hom =
            (A'.ρ g⁻¹).asHom ≫ (p.hom ≫ f ≫ q.hom) ≫ (B'.ρ g).asHom) }

@[simp]
lemma Hom.homRepMap_hom_apply {A A' B B' : Action C G} (p : A' ⟶ A) (q : B ⟶ B')
    (f : A.V ⟶ B.V) : (p.homRepMap q).hom f = p.hom ≫ f ≫ q.hom :=
  (rfl)

@[simp]
lemma Hom.homRepMap_id (A B : Action C G) :
    Hom.homRepMap (𝟙 A) (𝟙 B) = 𝟙 (A.homRep B) := by
  ext (f : A.V ⟶ B.V)
  exact (Hom.homRepMap_hom_apply _ _ f).trans (by simp : 𝟙 A.V ≫ f ≫ 𝟙 B.V = f)

@[reassoc]
lemma Hom.homRepMap_comp {A A' A'' B B' B'' : Action C G} (p : A' ⟶ A) (p' : A'' ⟶ A')
    (q : B ⟶ B') (q' : B' ⟶ B'') :
    Hom.homRepMap (p' ≫ p) (q ≫ q') = p.homRepMap q ≫ p'.homRepMap q' := by
  ext (f : A.V ⟶ B.V)
  refine (Hom.homRepMap_hom_apply _ _ f).trans (.trans ?_ (Rep.hom_comp_apply_eq
    (Hom.homRepMap_hom_apply p q f) (Hom.homRepMap_hom_apply p' q' (p.hom ≫ f ≫ q.hom))).symm)
  exact (by simp : (p' ≫ p).hom ≫ f ≫ (q ≫ q').hom = p'.hom ≫ (p.hom ≫ f ≫ q.hom) ≫ q'.hom)

end Action

namespace CategoryTheory.Functor

open Action

variable {C D E : Type*} [Category.{v} C] [Preadditive C] [Category.{v} D] [Preadditive D]
  [Category.{v} E] [Preadditive E] {G : Type*} [Group G]

/-- The action `f ↦ F.map f` of an additive functor on morphisms, as a map of representations. -/
noncomputable def mapHomRep (F : C ⥤ D) [F.Additive] (A B : Action C G) :
    A.homRep B ⟶ ((F.mapAction G).obj A).homRep ((F.mapAction G).obj B) :=
  Rep.ofHom
    { toLinearMap := (F.mapAddHom (X := A.V) (Y := B.V)).toIntLinearMap
      isIntertwining' := fun g ↦ LinearMap.ext fun (f : A.V ⟶ B.V) ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap,
          coe_mapAddHom]
        refine (congrArg F.map (homRep_ρ_apply A B g f)).trans (.trans ?_
          (homRep_ρ_apply ((F.mapAction G).obj A) ((F.mapAction G).obj B) g (F.map f)).symm)
        rw [F.map_comp, F.map_comp, F.mapAction_obj_ρ_apply_asHom,
          F.mapAction_obj_ρ_apply_asHom] }

@[simp]
lemma mapHomRep_hom_apply (F : C ⥤ D) [F.Additive] (A B : Action C G) (f : A.V ⟶ B.V) :
    (F.mapHomRep A B).hom f = F.map f :=
  (rfl)

/-- The identity functor induces the identity. -/
@[simp]
lemma mapHomRep_id (A B : Action C G) : (𝟭 C).mapHomRep A B = 𝟙 (A.homRep B) := by
  ext (f : A.V ⟶ B.V)
  exact mapHomRep_hom_apply (𝟭 C) A B f

/-- A composite of functors induces the composite, under the identification
`Functor.mapActionComp` of the two actions on the image objects. -/
lemma mapHomRep_comp (F : C ⥤ D) [F.Additive] (F' : D ⥤ E) [F'.Additive] (A B : Action C G) :
    (F ⋙ F').mapHomRep A B =
      F.mapHomRep A B ≫ F'.mapHomRep ((F.mapAction G).obj A) ((F.mapAction G).obj B) ≫
        ((mapActionComp G F F').hom.app A).homRepMap ((mapActionComp G F F').inv.app B) := by
  ext (f : A.V ⟶ B.V)
  refine (mapHomRep_hom_apply _ A B f).trans (.trans ?_ (Rep.hom_comp_apply_eq
    (F.mapHomRep_hom_apply A B f) (Rep.hom_comp_apply_eq
      (F'.mapHomRep_hom_apply ((F.mapAction G).obj A) ((F.mapAction G).obj B) (F.map f))
      (Hom.homRepMap_hom_apply ((mapActionComp G F F').hom.app A)
        ((mapActionComp G F F').inv.app B) (F'.map (F.map f))))).symm)
  have hA : ((mapActionComp G F F').hom.app A).hom = 𝟙 (F'.obj (F.obj A.V)) := by
    simp [mapActionComp]
  have hB : ((mapActionComp G F F').inv.app B).hom = 𝟙 (F'.obj (F.obj B.V)) := by
    simp [mapActionComp]
  rw [hA, hB]
  -- The goal is an equality in the carrier of `homRep`, which is this group of morphisms of `E`.
  exact (by simp : (F ⋙ F').map f = 𝟙 _ ≫ F'.map (F.map f) ≫ 𝟙 _)

/-- `mapHomRep` is natural in both objects. -/
@[reassoc]
lemma homRepMap_comp_mapHomRep (F : C ⥤ D) [F.Additive] {A A' B B' : Action C G} (p : A' ⟶ A)
    (q : B ⟶ B') :
    p.homRepMap q ≫ F.mapHomRep A' B' =
      F.mapHomRep A B ≫ ((F.mapAction G).map p).homRepMap ((F.mapAction G).map q) := by
  ext (f : A.V ⟶ B.V)
  refine (Rep.hom_comp_apply_eq (Hom.homRepMap_hom_apply p q f)
    (F.mapHomRep_hom_apply A' B' (p.hom ≫ f ≫ q.hom))).trans (.trans ?_
      (Rep.hom_comp_apply_eq (F.mapHomRep_hom_apply A B f) (Hom.homRepMap_hom_apply
        ((F.mapAction G).map p) ((F.mapAction G).map q) (F.map f))).symm)
  exact (by simp : F.map (p.hom ≫ f ≫ q.hom) = F.map p.hom ≫ F.map f ≫ F.map q.hom)

end CategoryTheory.Functor
