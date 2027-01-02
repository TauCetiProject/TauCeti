/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.Topology.Category.TopCat.Opens

import TauCeti.CategoryTheory.Thin
import TauCeti.Topology.Sheaves.Functors

/-!
# The endomorphism of a direct image

Let `φ` be an endomorphism of a topological space `X` and let `q : X ⟶ Z` be a continuous map with
`q ∘ φ = q`. The preimage under `q` of an open is stable under `φ`, so a morphism of presheaves
`Φ : F ⟶ φ_* F` acts on the sections of `F` over such preimages. This gives an endomorphism of the
direct image `q_* F`.

## Main definitions

* `TopCat.Presheaf.pushforwardEnd`, `TopCat.Sheaf.pushforwardEnd`: the endomorphism of `q_* F` given
  by `Φ : F ⟶ φ_* F`, for presheaves and for sheaves.

## Main results

* `TopCat.Presheaf.pushforwardEnd_id`, `TopCat.Presheaf.pushforwardEnd_comp`,
  `TopCat.Sheaf.pushforwardEnd_id`, `TopCat.Sheaf.pushforwardEnd_comp`: it sends the canonical
  morphism `F ⟶ (𝟙 X)_* F` to the identity and is compatible with composition.
* `TopCat.Presheaf.pushforward_map_comp_pushforwardEnd`,
  `TopCat.Sheaf.pushforward_map_comp_pushforwardEnd`: it is natural in `(F, Φ)`.
* `TopCat.Presheaf.whiskerRight_pushforwardEnd`, `TopCat.Sheaf.sheafCompose_map_pushforwardEnd`: it
  is compatible with applying a functor to the sections.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace TopCat

variable {X Z : TopCat.{u}} {φ : X ⟶ X} {q : X ⟶ Z}

variable {C : Type*} [Category* C] (w : 𝟙 X ≫ q = φ ≫ q)

/-- The endomorphism of the direct image `q_* F` of a presheaf given by a morphism `Φ : F ⟶ φ_* F`,
where `q ∘ φ = q`: the composite `q_* F ⟶ q_* φ_* F = (φ ≫ q)_* F = q_* F`. On the sections over
`U`, which are those of `F` over the `φ`-stable open `q⁻¹ U`, it is `Φ`. -/
def Presheaf.pushforwardEnd {F : X.Presheaf C} (Φ : F ⟶ (Presheaf.pushforward C φ).obj F) :
    (Presheaf.pushforward C q).obj F ⟶ (Presheaf.pushforward C q).obj F :=
  (Presheaf.pushforward C q).map Φ ≫ (Presheaf.Pushforward.comp φ q F).inv ≫
    (Presheaf.pushforwardEq (w.symm.trans (Category.id_comp q)) F).hom

/-- `pushforwardEnd` as a composite. -/
theorem Presheaf.pushforwardEnd_def {F : X.Presheaf C} (Φ : F ⟶ (Presheaf.pushforward C φ).obj F) :
    pushforwardEnd w Φ = (Presheaf.pushforward C q).map Φ ≫ (Presheaf.Pushforward.comp φ q F).inv ≫
      (Presheaf.pushforwardEq (w.symm.trans (Category.id_comp q)) F).hom :=
  (rfl)

/-- On sections over `U`, `pushforwardEnd` is `Φ` followed by the restriction from `φ⁻¹ (q⁻¹ U)` to
`q⁻¹ U`. -/
@[simp]
theorem Presheaf.pushforwardEnd_app {F : X.Presheaf C} (Φ : F ⟶ (Presheaf.pushforward C φ).obj F)
    (U : (Opens Z)ᵒᵖ) :
    (pushforwardEnd w Φ).app U = Φ.app (op ((Opens.map q).obj U.unop)) ≫
        F.map (homOfLE (Opens.map_obj_le_of_comp_eq w U.unop)).op :=
  (Presheaf.pushforward_map_comp_pushforwardEq_hom_app _ Φ U).trans
    (congrArg (_ ≫ F.map ·) (Subsingleton.elim _ _))

/-- The canonical morphism `F ⟶ (𝟙 X)_* F` gives the identity of `q_* F`. -/
@[simp]
theorem Presheaf.pushforwardEnd_id (w : 𝟙 X ≫ q = 𝟙 X ≫ q) (F : X.Presheaf C) :
    pushforwardEnd w (Presheaf.Pushforward.id F).inv = 𝟙 _ := by
  ext U
  -- the components of `Pushforward.id` are identities, and so is the restriction from an open to
  -- itself
  exact (pushforwardEnd_app w _ U).trans ((Category.id_comp _).trans (F.map_eq_id _))

/-- The endomorphism of `q_* F` given by the composite `F ⟶ ψ_* F ⟶ ψ_* φ_* F = (φ ≫ ψ)_* F` of
`Ψ : F ⟶ ψ_* F` and the direct image of `Φ : F ⟶ φ_* F` is the one given by `Ψ` followed by the one
given by `Φ`. -/
theorem Presheaf.pushforwardEnd_comp {ψ : X ⟶ X} (w' : 𝟙 X ≫ q = ψ ≫ q)
    (w'' : 𝟙 X ≫ q = (φ ≫ ψ) ≫ q) {F : X.Presheaf C} (Φ : F ⟶ (Presheaf.pushforward C φ).obj F)
    (Ψ : F ⟶ (Presheaf.pushforward C ψ).obj F) :
    pushforwardEnd w'' (Ψ ≫ (Presheaf.pushforward C ψ).map Φ ≫
        (Presheaf.Pushforward.comp φ ψ F).inv) =
      pushforwardEnd w' Ψ ≫ pushforwardEnd w Φ := by
  ext U
  simp only [NatTrans.comp_app, pushforwardEnd_app, Presheaf.pushforward_map_app',
    Presheaf.Pushforward.comp_inv_app, Category.assoc]
  rw [Φ.naturality_assoc]
  -- morphisms of opens are unique, so the remaining restrictions agree
  exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) (Category.comp_id _)).trans
    (congrArg (_ ≫ ·) (F.map_comp_map_eq _ _ _).symm))

/-- `pushforwardEnd` is natural: a morphism `f : F ⟶ G` that intertwines `Φ` with `Ψ` induces a
morphism of direct images that intertwines the induced endomorphisms. -/
@[reassoc]
theorem Presheaf.pushforward_map_comp_pushforwardEnd {F G : X.Presheaf C}
    {Φ : F ⟶ (Presheaf.pushforward C φ).obj F} {Ψ : G ⟶ (Presheaf.pushforward C φ).obj G}
    (f : F ⟶ G) (hf : Φ ≫ (Presheaf.pushforward C φ).map f = f ≫ Ψ) :
    (Presheaf.pushforward C q).map f ≫ pushforwardEnd w Ψ =
      pushforwardEnd w Φ ≫ (Presheaf.pushforward C q).map f := by
  ext U
  have h := NatTrans.congr_app hf (op ((Opens.map q).obj U.unop))
  simp only [NatTrans.comp_app, Presheaf.pushforward_map_app', pushforwardEnd_app,
    Category.assoc] at h ⊢
  simp only [f.naturality, Functor.op_obj, unop_op, reassoc_of% h]

/-- Applying a functor `G` to the sections turns the endomorphism of `q_* F` given by `Φ` into the
one of `q_* (G F)` given by `G Φ`. -/
theorem Presheaf.whiskerRight_pushforwardEnd {D : Type*} [Category* D] (G : C ⥤ D)
    {F : X.Presheaf C} (Φ : F ⟶ (Presheaf.pushforward C φ).obj F) :
    Functor.whiskerRight (pushforwardEnd w Φ) G =
      -- direct images commute with applying `G` to the sections, by definition
      pushforwardEnd (F := F ⋙ G) w (Functor.whiskerRight Φ G) :=
  NatTrans.ext <| funext fun U ↦ (congrArg G.map (pushforwardEnd_app w Φ U)).trans
    ((G.map_comp _ _).trans (pushforwardEnd_app (F := F ⋙ G) w (Functor.whiskerRight Φ G) U).symm)

variable {F G : X.Sheaf C}

/-- The endomorphism of the direct image `q_* F` of a sheaf given by a morphism `Φ : F ⟶ φ_* F`,
where `q ∘ φ = q`. It is `TopCat.Presheaf.pushforwardEnd` on the underlying presheaves. For the
structure sheaf of a sheafed space this is `AlgebraicGeometry.SheafedSpace.pushforwardSheafEnd`. -/
def Sheaf.pushforwardEnd (Φ : F ⟶ (Sheaf.pushforward C φ).obj F) :
    (Sheaf.pushforward C q).obj F ⟶ (Sheaf.pushforward C q).obj F :=
  ⟨Presheaf.pushforwardEnd w Φ.hom⟩

/-- The morphism of presheaves underlying `TopCat.Sheaf.pushforwardEnd` is
`TopCat.Presheaf.pushforwardEnd`. -/
-- Not `@[simp]`: the normal form on sections is `pushforwardEnd_hom_app`.
theorem Sheaf.pushforwardEnd_hom (Φ : F ⟶ (Sheaf.pushforward C φ).obj F) :
    (pushforwardEnd w Φ).hom = Presheaf.pushforwardEnd w Φ.hom :=
  (rfl)

/-- On sections over `U`, `pushforwardEnd` is `Φ` followed by the restriction from `φ⁻¹ (q⁻¹ U)` to
`q⁻¹ U`. -/
@[simp]
theorem Sheaf.pushforwardEnd_hom_app (Φ : F ⟶ (Sheaf.pushforward C φ).obj F) (U : (Opens Z)ᵒᵖ) :
    (pushforwardEnd w Φ).hom.app U = Φ.hom.app (op ((Opens.map q).obj U.unop)) ≫
        F.obj.map (homOfLE (Opens.map_obj_le_of_comp_eq w U.unop)).op :=
  Presheaf.pushforwardEnd_app w Φ.hom U

/-- The canonical morphism `F ⟶ (𝟙 X)_* F` gives the identity of `q_* F`. -/
@[simp]
theorem Sheaf.pushforwardEnd_id (w : 𝟙 X ≫ q = 𝟙 X ≫ q) (F : X.Sheaf C) :
    pushforwardEnd (F := F) w ⟨(Presheaf.Pushforward.id F.obj).inv⟩ = 𝟙 _ :=
  -- the identity of a sheaf is that of the underlying presheaf, by definition
  ObjectProperty.hom_ext _ (Presheaf.pushforwardEnd_id w F.obj)

/-- The endomorphism of `q_* F` given by the composite `F ⟶ ψ_* F ⟶ ψ_* φ_* F = (φ ≫ ψ)_* F` of
`Ψ : F ⟶ ψ_* F` and the direct image of `Φ : F ⟶ φ_* F` is the one given by `Ψ` followed by the one
given by `Φ`. -/
theorem Sheaf.pushforwardEnd_comp {ψ : X ⟶ X} (w' : 𝟙 X ≫ q = ψ ≫ q)
    (w'' : 𝟙 X ≫ q = (φ ≫ ψ) ≫ q) (Φ : F ⟶ (Sheaf.pushforward C φ).obj F)
    (Ψ : F ⟶ (Sheaf.pushforward C ψ).obj F) :
    pushforwardEnd w'' (Ψ ≫ (Sheaf.pushforward C ψ).map Φ ≫
        ⟨(Presheaf.Pushforward.comp φ ψ F.obj).inv⟩) =
      pushforwardEnd w' Ψ ≫ pushforwardEnd w Φ :=
  -- composites and direct images of morphisms of sheaves are those of the underlying morphisms of
  -- presheaves, by definition
  ObjectProperty.hom_ext _ (Presheaf.pushforwardEnd_comp w w' w'' Φ.hom Ψ.hom)

/-- `pushforwardEnd` is natural: a morphism `f : F ⟶ G` that intertwines `Φ` with `Ψ` induces a
morphism of direct images that intertwines the induced endomorphisms. -/
@[reassoc]
theorem Sheaf.pushforward_map_comp_pushforwardEnd {Φ : F ⟶ (Sheaf.pushforward C φ).obj F}
    {Ψ : G ⟶ (Sheaf.pushforward C φ).obj G} (f : F ⟶ G)
    (hf : Φ ≫ (Sheaf.pushforward C φ).map f = f ≫ Ψ) :
    (Sheaf.pushforward C q).map f ≫ pushforwardEnd w Ψ =
      pushforwardEnd w Φ ≫ (Sheaf.pushforward C q).map f :=
  -- composites and direct images of morphisms of sheaves are those of the underlying morphisms of
  -- presheaves, by definition
  ObjectProperty.hom_ext _
    (Presheaf.pushforward_map_comp_pushforwardEnd w f.hom congr(($hf).hom))

/-- Applying a functor `G` to the sections turns the endomorphism of `q_* F` given by `Φ` into the
one of `q_* (G F)` given by `G Φ`. -/
theorem Sheaf.sheafCompose_map_pushforwardEnd {D : Type*} [Category* D] (G : C ⥤ D)
    [(Opens.grothendieckTopology X).HasSheafCompose G]
    [(Opens.grothendieckTopology Z).HasSheafCompose G] (Φ : F ⟶ (Sheaf.pushforward C φ).obj F) :
    (sheafCompose (Opens.grothendieckTopology Z) G).map (pushforwardEnd w Φ) =
      -- direct images commute with applying `G` to the sections, by definition
      pushforwardEnd (F := (sheafCompose (Opens.grothendieckTopology X) G).obj F) w
        ((sheafCompose (Opens.grothendieckTopology X) G).map Φ) :=
  ObjectProperty.hom_ext _ (Presheaf.whiskerRight_pushforwardEnd w G Φ.hom)

end TopCat
