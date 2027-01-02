/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Res
public import TauCeti.CategoryTheory.Action.Preadditive
public import TauCeti.CategoryTheory.Action.Restriction
import TauCeti.RepresentationTheory.Rep.Basic

/-!
# The representation on morphisms between objects with a group action

For objects `A` and `B` with an action of a group `G` in a preadditive category, `Action.homRep` is
the integral representation on the morphisms `A.V ⟶ B.V`, where `G` acts by conjugation. It is
functorial in `A` and `B`, also along a homomorphism of groups (`Action.Hom.homRepMap`), and in the
category (`CategoryTheory.Functor.mapHomRep`).
-/

public section

open CategoryTheory

universe v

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

variable {G' G'' : Type*} [Group G'] [Group G''] {A B : Action C G} {A' B' : Action C G'}

/-- Composition with morphisms to and from restricted actions, `f ↦ a ≫ f ≫ b`, as a map of
representations along a homomorphism `q : G' →* G`. -/
noncomputable def Hom.homRepMap (q : G' →* G) (a : A' ⟶ (res C q).obj A)
    (b : (res C q).obj B ⟶ B') : Rep.res q (A.homRep B) ⟶ A'.homRep B' :=
  Rep.ofHom ((Linear.leftComp ℤ B'.V a.hom ∘ₗ Linear.rightComp ℤ A.V b.hom)
    |>.intertwiningMap_of_isIntertwiningMap _ _ fun g f ↦
      -- `Rep.res q M` acts at `g` by `M.ρ (q g)`, and `leftComp` and `rightComp` evaluate to
      -- composition by definition. `LinearMap.comp_apply` does not rewrite here, because the
      -- carriers of the representations and of the restricted actions hide the morphisms of `C`.
      (congrArg (fun f : A.V ⟶ B.V ↦ a.hom ≫ f ≫ b.hom) (homRep_ρ_apply A B (q g) f)).trans
        ((a.comp_conj_comp b g f).trans (homRep_ρ_apply A' B' g (a.hom ≫ f ≫ b.hom)).symm))

@[simp]
lemma Hom.homRepMap_hom_apply (q : G' →* G) (a : A' ⟶ (res C q).obj A)
    (b : (res C q).obj B ⟶ B') (f : A.V ⟶ B.V) :
    (Hom.homRepMap q a b).hom f = a.hom ≫ f ≫ b.hom :=
  (rfl)

@[simp]
lemma Hom.homRepMap_id (A B : Action C G) :
    Hom.homRepMap (MonoidHom.id G) (𝟙 A) (𝟙 B) = 𝟙 (A.homRep B) := by
  ext (f : A.V ⟶ B.V)
  exact (Hom.homRepMap_hom_apply (A := A) (B := B) (MonoidHom.id G) (𝟙 A) (𝟙 B) f).trans
    (.trans (by simp : 𝟙 A.V ≫ f ≫ 𝟙 B.V = f) (Rep.id_apply (A.homRep B) f).symm)

/-- Two successive maps compose along the composite of the homomorphisms of groups. -/
@[reassoc]
lemma Hom.homRepMap_comp {A'' B'' : Action C G''} (q : G' →* G) (r : G'' →* G')
    (a : A' ⟶ (res C q).obj A) (b : (res C q).obj B ⟶ B') (c : A'' ⟶ (res C r).obj A')
    (d : (res C r).obj B' ⟶ B'') :
    (Rep.resFunctor r).map (Hom.homRepMap q a b) ≫ Hom.homRepMap r c d =
      Hom.homRepMap (A := A) (B := B) (q.comp r) (c ≫ (res C r).map a) ((res C r).map b ≫ d) := by
  ext (f : A.V ⟶ B.V)
  refine (Rep.hom_comp_apply_eq
    ((Rep.resMap_hom_apply r (Hom.homRepMap q a b) f).trans
      (Hom.homRepMap_hom_apply (A := A) (B := B) q a b f))
    (Hom.homRepMap_hom_apply (A := A') (B := B') r c d (a.hom ≫ f ≫ b.hom))).trans (.trans ?_
      (Hom.homRepMap_hom_apply (A := A) (B := B) (q.comp r) (c ≫ (res C r).map a)
        ((res C r).map b ≫ d) f).symm)
  have hA : (c ≫ (res C r).map a).hom = c.hom ≫ a.hom :=
    (Action.comp_hom _ _).trans (congrArg (c.hom ≫ ·) (res_map_hom C r a))
  have hB : ((res C r).map b ≫ d).hom = b.hom ≫ d.hom :=
    (Action.comp_hom _ _).trans (congrArg (· ≫ d.hom) (res_map_hom C r b))
  refine .trans ?_
    (congrArg₂ (fun (x : A''.V ⟶ A.V) (y : B.V ⟶ B''.V) ↦ x ≫ f ≫ y) hA hB).symm
  have assoc {X Y Z X' Y' Z' : C} (c : X ⟶ Y) (a : Y ⟶ Z) (f : Z ⟶ X') (b : X' ⟶ Y')
      (d : Y' ⟶ Z') : c ≫ (a ≫ f ≫ b) ≫ d = (c ≫ a) ≫ f ≫ b ≫ d := by
    simp only [Category.assoc]
  -- Associativity in `C`. `simp` does not see it here, because the objects are written as
  -- underlying objects of restricted actions.
  exact assoc c.hom a.hom f b.hom d.hom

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
  exact (mapHomRep_hom_apply (𝟭 C) A B f).trans
    ((Functor.id_map f).trans (Rep.id_apply (A.homRep B) f).symm)

/-- A composite of functors induces the composite, under the identification
`Functor.mapActionComp` of the two actions on the image objects. -/
lemma mapHomRep_comp (F : C ⥤ D) [F.Additive] (F' : D ⥤ E) [F'.Additive] (A B : Action C G) :
    (F ⋙ F').mapHomRep A B =
      F.mapHomRep A B ≫ F'.mapHomRep ((F.mapAction G).obj A) ((F.mapAction G).obj B) ≫
        Hom.homRepMap (MonoidHom.id G) ((mapActionComp G F F').hom.app A)
          ((mapActionComp G F F').inv.app B) := by
  ext (f : A.V ⟶ B.V)
  refine ((F ⋙ F').mapHomRep_hom_apply A B f).trans (.trans ?_
    (Rep.hom_comp_apply_eq (F.mapHomRep_hom_apply A B f) (Rep.hom_comp_apply_eq
      (F'.mapHomRep_hom_apply ((F.mapAction G).obj A) ((F.mapAction G).obj B) (F.map f))
      (Hom.homRepMap_hom_apply (A := (F'.mapAction G).obj ((F.mapAction G).obj A))
        (B := (F'.mapAction G).obj ((F.mapAction G).obj B)) (MonoidHom.id G)
        ((mapActionComp G F F').hom.app A) ((mapActionComp G F F').inv.app B)
        (F'.map (F.map f))))).symm)
  have hA : ((mapActionComp G F F').hom.app A).hom = 𝟙 (F'.obj (F.obj A.V)) := by
    simp [mapActionComp]
  have hB : ((mapActionComp G F F').inv.app B).hom = 𝟙 (F'.obj (F.obj B.V)) := by
    simp [mapActionComp]
  rw [hA, hB]
  -- The goal is an equality in the carrier of `homRep`, which is this group of morphisms of `E`.
  exact (by simp : (F ⋙ F').map f = 𝟙 _ ≫ F'.map (F.map f) ≫ 𝟙 _)

/-- `mapHomRep` is natural in both objects, also along a homomorphism of groups. The functor
commutes with restriction by `Functor.mapActionResIso`. -/
@[reassoc]
lemma homRepMap_comp_mapHomRep {G' : Type*} [Group G'] (F : C ⥤ D) [F.Additive] (q : G' →* G)
    {A B : Action C G} {A' B' : Action C G'} (a : A' ⟶ (res C q).obj A)
    (b : (res C q).obj B ⟶ B') :
    Hom.homRepMap q a b ≫ F.mapHomRep A' B' =
      (Rep.resFunctor q).map (F.mapHomRep A B) ≫
        Hom.homRepMap q ((F.mapAction G').map a ≫ (F.mapActionResIso q).inv.app A)
          ((F.mapActionResIso q).hom.app B ≫ (F.mapAction G').map b) := by
  ext (f : A.V ⟶ B.V)
  refine (Rep.hom_comp_apply_eq (Hom.homRepMap_hom_apply (A := A) (B := B) q a b f)
    (F.mapHomRep_hom_apply A' B' (a.hom ≫ f ≫ b.hom))).trans (.trans ?_
      (Rep.hom_comp_apply_eq
        ((Rep.resMap_hom_apply q (F.mapHomRep A B) f).trans (F.mapHomRep_hom_apply A B f))
        (Hom.homRepMap_hom_apply (A := (F.mapAction G).obj A) (B := (F.mapAction G).obj B) q
          ((F.mapAction G').map a ≫ (F.mapActionResIso q).inv.app A)
          ((F.mapActionResIso q).hom.app B ≫ (F.mapAction G').map b) (F.map f))).symm)
  have hA : ((F.mapAction G').map a ≫ (F.mapActionResIso q).inv.app A).hom = F.map a.hom :=
    (Action.comp_hom _ _).trans
      ((congrArg (F.map a.hom ≫ ·) (F.mapActionResIso_inv_app_hom q A)).trans (Category.comp_id _))
  have hB : ((F.mapActionResIso q).hom.app B ≫ (F.mapAction G').map b).hom = F.map b.hom :=
    (Action.comp_hom _ _).trans
      ((congrArg (· ≫ F.map b.hom) (F.mapActionResIso_hom_app_hom q B)).trans (Category.id_comp _))
  refine .trans ?_ (congrArg₂ (fun (x : F.obj A'.V ⟶ F.obj A.V) (y : F.obj B.V ⟶ F.obj B'.V) ↦
    x ≫ F.map f ≫ y) hA hB).symm
  exact (F.map_comp a.hom (f ≫ b.hom)).trans (congrArg (F.map a.hom ≫ ·) (F.map_comp f b.hom))

omit [Preadditive C] in
/-- The components of `Functor.mapActionResIso` have the identity as underlying morphism, so they
do not change the map on morphisms. -/
lemma homRepMap_mapActionResIso {G' : Type*} [Group G'] (F : C ⥤ D) (q : G' →* G)
    {A B : Action C G} {A' B' : Action C G'} (a : A' ⟶ (res C q).obj A)
    (b : (res C q).obj B ⟶ B') :
    Hom.homRepMap q ((F.mapAction G').map a ≫ (F.mapActionResIso q).inv.app A)
        ((F.mapActionResIso q).hom.app B ≫ (F.mapAction G').map b) =
      Hom.homRepMap q (A := (F.mapAction G).obj A) (B := (F.mapAction G).obj B)
        ((F.mapAction G').map a) ((F.mapAction G').map b) :=
  congrArg₂ (Hom.homRepMap q (A := (F.mapAction G).obj A) (B := (F.mapAction G).obj B))
    (Action.hom_ext _ _ ((Action.comp_hom _ _).trans ((congrArg (F.map a.hom ≫ ·)
      (F.mapActionResIso_inv_app_hom q A)).trans (Category.comp_id _))))
    (Action.hom_ext _ _ ((Action.comp_hom _ _).trans ((congrArg (· ≫ F.map b.hom)
      (F.mapActionResIso_hom_app_hom q B)).trans (Category.id_comp _))))

omit [Preadditive C] in
/-- The maps on morphisms that two functors induce from identity morphisms are the identity. -/
lemma homRepMap_mapAction_id (F F' : C ⥤ D) (A B : Action C G) :
    Hom.homRepMap (MonoidHom.id G) (A := (F.mapAction G).obj A) (B := (F'.mapAction G).obj B)
        ((F.mapAction G).map (𝟙 A)) ((F'.mapAction G).map (𝟙 B)) =
      𝟙 (((F.mapAction G).obj A).homRep ((F'.mapAction G).obj B)) :=
  (congrArg₂ (Hom.homRepMap (MonoidHom.id G) (A := (F.mapAction G).obj A)
    (B := (F'.mapAction G).obj B)) ((F.mapAction G).map_id A) ((F'.mapAction G).map_id B)).trans
      (Hom.homRepMap_id _ _)

omit [Preadditive C] in
/-- The maps on morphisms that two functors induce compose along a composite of homomorphisms of
groups. Both functors commute with restriction on underlying morphisms. -/
@[reassoc]
lemma homRepMap_mapAction_comp {G' G'' : Type*} [Group G'] [Group G''] (F F' : C ⥤ D)
    (q : G' →* G) (r : G'' →* G') {A B : Action C G} {A' B' : Action C G'}
    {A'' B'' : Action C G''} (a : A' ⟶ (res C q).obj A) (b : (res C q).obj B ⟶ B')
    (c : A'' ⟶ (res C r).obj A') (d : (res C r).obj B' ⟶ B'') :
    (Rep.resFunctor r).map (Hom.homRepMap q (A := (F.mapAction G).obj A)
        (B := (F'.mapAction G).obj B) ((F.mapAction G').map a) ((F'.mapAction G').map b)) ≫
      Hom.homRepMap r (A := (F.mapAction G').obj A') (B := (F'.mapAction G').obj B')
        ((F.mapAction G'').map c) ((F'.mapAction G'').map d) =
      Hom.homRepMap (q.comp r) (A := (F.mapAction G).obj A) (B := (F'.mapAction G).obj B)
        ((F.mapAction G'').map (c ≫ (res C r).map a))
        ((F'.mapAction G'').map ((res C r).map b ≫ d)) :=
  -- Each endpoint is an image under `mapAction` and `res` in one of the two orders. Both have the
  -- same underlying object, so the morphisms are compared there, by `F.map_comp`.
  (Hom.homRepMap_comp q r _ _ _ _).trans
    (congrArg₂ (Hom.homRepMap (q.comp r) (A := (F.mapAction G).obj A)
      (B := (F'.mapAction G).obj B))
      (Action.hom_ext _ _ ((Action.comp_hom _ _).trans (F.map_comp c.hom a.hom).symm))
      (Action.hom_ext _ _ ((Action.comp_hom _ _).trans (F'.map_comp b.hom d.hom).symm)))

end CategoryTheory.Functor
