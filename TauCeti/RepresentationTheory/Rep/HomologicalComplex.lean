/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.RepresentationTheory.Rep.Res
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# Underlying module complexes of representations

An element of a monoid acts degreewise on the underlying module complex of a complex of
representations. The differentials are intertwining maps, so these actions are chain maps.
For a noncommutative monoid they need not be morphisms of representations. On homology they induce
the action on the homology of the complex of representations
(`homologyMap_repTranslation_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app` in the
namespace `HomologicalComplex`).

Restriction of a representation changes only its action. The isomorphism
`HomologicalComplex.repResForget₂Iso` identifies the underlying module complexes before
and after restriction, naturally in maps of complexes.
-/

public section

open CategoryTheory

namespace HomologicalComplex

universe u v w t

variable {k : Type u} [Ring k] {G : Type v} [Monoid G] {ι : Type t}
  {c : ComplexShape ι} (C : HomologicalComplex (Rep.{w} k G) c)

/-- The degreewise action of a monoid element on the underlying complex of modules. -/
def repTranslation (g : G) :
    ((forget₂ (Rep k G) (ModuleCat k)).mapHomologicalComplex c).obj C ⟶
      ((forget₂ (Rep k G) (ModuleCat k)).mapHomologicalComplex c).obj C where
  f n := ModuleCat.ofHom ((C.X n).ρ g)
  comm' i j _ := ModuleCat.hom_ext ((C.d i j).hom.isIntertwining' g)

/-- The component of translation is the action on that degree's representation. -/
@[simp]
theorem repTranslation_f (g : G) (n : ι) :
    (C.repTranslation g).f n = ModuleCat.ofHom ((C.X n).ρ g) := (rfl)

/-- The identity monoid element acts as the identity chain map. -/
@[simp]
theorem repTranslation_one : C.repTranslation 1 = 𝟙 _ := by
  ext n : 1
  apply ModuleCat.hom_ext
  simp only [repTranslation_f, HomologicalComplex.id_f, ModuleCat.hom_ofHom,
    map_one, ModuleCat.hom_id, Module.End.one_eq_id]

/-- Translation by a product is successive translation, with categorical composition order. -/
theorem repTranslation_mul (g h : G) :
    C.repTranslation (g * h) = C.repTranslation h ≫ C.repTranslation g := by
  ext n : 1
  apply ModuleCat.hom_ext
  simp only [repTranslation_f, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    ModuleCat.hom_ofHom, map_mul, Module.End.mul_eq_comp]

/-- Chain maps of representations intertwine degreewise translation. -/
@[reassoc]
theorem repTranslation_naturality {D : HomologicalComplex (Rep.{w} k G) c}
    (φ : C ⟶ D) (g : G) :
    C.repTranslation g ≫ ((forget₂ (Rep k G) (ModuleCat k)).mapHomologicalComplex c).map φ =
      ((forget₂ (Rep k G) (ModuleCat k)).mapHomologicalComplex c).map φ ≫
        D.repTranslation g := by
  ext n : 1
  exact ModuleCat.hom_ext ((φ.f n).hom.isIntertwining' g)

/-- **Translation induces the action on homology.** The homology of a complex `C` of
representations is a representation, whose underlying module is the homology of the underlying
complex of modules. Under this identification the action of `g` is the map induced by the
degreewise translation by `g`. -/
@[reassoc]
theorem homologyMap_repTranslation_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app
    (g : G) (i : ι) :
    homologyMap (C.repTranslation g) i ≫ ((forget₂ (Rep.{w} k G)
        (ModuleCat k)).mapHomologicalComplexCompHomologyFunctorIso c i).hom.app C =
      ((forget₂ (Rep.{w} k G)
        (ModuleCat k)).mapHomologicalComplexCompHomologyFunctorIso c i).hom.app C ≫
        ModuleCat.ofHom ((C.homology i).ρ g) := by
  let τ : forget₂ (Rep.{w} k G) (ModuleCat k) ⟶ forget₂ (Rep.{w} k G) (ModuleCat k) :=
    { app A := ModuleCat.ofHom (A.ρ g)
      naturality _ _ f := ModuleCat.hom_ext (f.hom.isIntertwining' g).symm }
  have h := NatTrans.app_homology_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app c i τ C
  have hτ : (NatTrans.mapHomologicalComplex τ c).app C = C.repTranslation g := by
    ext n : 1
    simp [τ]
  rw [hτ, ← Iso.app_inv, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp] at h
  exact h.symm

section Restriction

variable {H : Type*} [Monoid H]
  (D : HomologicalComplex (Rep.{w} k H) c) (φ : G →* H)

/-- Restriction changes only the group action, not the underlying module complex. -/
def repResForget₂Iso :
    ((forget₂ (Rep k G) (ModuleCat k)).mapHomologicalComplex c).obj
        (((Rep.resFunctor φ).mapHomologicalComplex c).obj D) ≅
      ((forget₂ (Rep k H) (ModuleCat k)).mapHomologicalComplex c).obj D :=
  (Functor.mapHomologicalComplexCompIso
    (F := Rep.resFunctor φ) (G := forget₂ (Rep k G) (ModuleCat k))
    (H := forget₂ (Rep k H) (ModuleCat k)) (Iso.refl _) c).app D

/-- The restriction comparison is the component of the induced natural isomorphism on
underlying module complexes. -/
theorem repResForget₂Iso_def :
    D.repResForget₂Iso φ =
      (Functor.mapHomologicalComplexCompIso
        (F := Rep.resFunctor φ) (G := forget₂ (Rep k G) (ModuleCat k))
        (H := forget₂ (Rep k H) (ModuleCat k)) (Iso.refl _) c).app D :=
  (rfl)

/-- The underlying-module identification `repResForget₂Iso` is natural in morphisms of
representation complexes. -/
@[reassoc]
theorem repResForget₂Iso_hom_naturality {D₁ D₂ : HomologicalComplex (Rep.{w} k H) c}
    (φ : G →* H) (f : D₁ ⟶ D₂) :
    ((forget₂ (Rep k G) (ModuleCat k)).mapHomologicalComplex c).map
        (((Rep.resFunctor φ).mapHomologicalComplex c).map f) ≫
      (D₂.repResForget₂Iso φ).hom =
    (D₁.repResForget₂Iso φ).hom ≫
      ((forget₂ (Rep k H) (ModuleCat k)).mapHomologicalComplex c).map f := by
  simpa only [repResForget₂Iso_def, Iso.app_hom, Functor.comp_map] using
    (Functor.mapHomologicalComplexCompIso
      (F := Rep.resFunctor φ) (G := forget₂ (Rep k G) (ModuleCat k))
      (H := forget₂ (Rep k H) (ModuleCat k)) (Iso.refl _) c).hom.naturality f

/-- The comparison after forgetting restriction is the identity in each degree. -/
@[simp]
theorem repResForget₂Iso_hom_f (n : ι) :
    (D.repResForget₂Iso φ).hom.f n = 𝟙 _ := (rfl)

/-- The inverse comparison after forgetting restriction is the identity in each degree. -/
@[simp]
theorem repResForget₂Iso_inv_f (n : ι) :
    (D.repResForget₂Iso φ).inv.f n = 𝟙 _ := (rfl)

end Restriction

end HomologicalComplex
