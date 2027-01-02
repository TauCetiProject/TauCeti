/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.Topology.Category.TopCat.Opens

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

* `TopCat.Sheaf.pushforward_map_comp_pushforwardEnd`: it is natural in `(F, Φ)`.
* `TopCat.Sheaf.sheafCompose_map_pushforwardEnd`: it is compatible with applying a functor to the
  sections.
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

/-- On sections over `U`, `pushforwardEnd` is `Φ` followed by the restriction from `φ⁻¹ (q⁻¹ U)` to
`q⁻¹ U`. -/
@[simp]
theorem Presheaf.pushforwardEnd_app {F : X.Presheaf C} (Φ : F ⟶ (Presheaf.pushforward C φ).obj F)
    (U : (Opens Z)ᵒᵖ) :
    (pushforwardEnd w Φ).app U = Φ.app (op ((Opens.map q).obj U.unop)) ≫
        F.map (homOfLE (Opens.map_obj_le_of_comp_eq w U.unop)).op :=
  (Presheaf.pushforward_map_comp_pushforwardEq_hom_app _ Φ U).trans
    (congrArg (_ ≫ F.map ·) (Subsingleton.elim _ _))

variable {F G : X.Sheaf C}

/-- The endomorphism of the direct image `q_* F` of a sheaf given by a morphism `Φ : F ⟶ φ_* F`,
where `q ∘ φ = q`. It is `TopCat.Presheaf.pushforwardEnd` on the underlying presheaves. For the
structure sheaf of a sheafed space this is `AlgebraicGeometry.SheafedSpace.pushforwardSheafEnd`. -/
def Sheaf.pushforwardEnd (Φ : F ⟶ (Sheaf.pushforward C φ).obj F) :
    (Sheaf.pushforward C q).obj F ⟶ (Sheaf.pushforward C q).obj F :=
  ⟨Presheaf.pushforwardEnd w Φ.hom⟩

/-- On sections over `U`, `pushforwardEnd` is `Φ` followed by the restriction from `φ⁻¹ (q⁻¹ U)` to
`q⁻¹ U`. -/
@[simp]
theorem Sheaf.pushforwardEnd_hom_app (Φ : F ⟶ (Sheaf.pushforward C φ).obj F) (U : (Opens Z)ᵒᵖ) :
    (pushforwardEnd w Φ).hom.app U = Φ.hom.app (op ((Opens.map q).obj U.unop)) ≫
        F.obj.map (homOfLE (Opens.map_obj_le_of_comp_eq w U.unop)).op :=
  Presheaf.pushforwardEnd_app w Φ.hom U

/-- `pushforwardEnd` is natural: a morphism `f : F ⟶ G` that intertwines `Φ` with `Ψ` induces a
morphism of direct images that intertwines the induced endomorphisms. -/
@[reassoc]
theorem Sheaf.pushforward_map_comp_pushforwardEnd {Φ : F ⟶ (Sheaf.pushforward C φ).obj F}
    {Ψ : G ⟶ (Sheaf.pushforward C φ).obj G} (f : F ⟶ G)
    (hf : Φ ≫ (Sheaf.pushforward C φ).map f = f ≫ Ψ) :
    (Sheaf.pushforward C q).map f ≫ pushforwardEnd w Ψ =
      pushforwardEnd w Φ ≫ (Sheaf.pushforward C q).map f := by
  ext U : 3
  let V := (Opens.map q).obj U.unop
  let r := (homOfLE (Opens.map_obj_le_of_comp_eq w U.unop)).op
  -- the sections of a direct image over `U` are sections over the preimage of `U`, and composites
  -- of morphisms of sheaves are evaluated on them one at a time, both by definition
  let α : F.obj.obj (op V) ⟶ F.obj.obj (op ((Opens.map φ).obj V)) := Φ.hom.app (op V)
  let β : G.obj.obj (op V) ⟶ G.obj.obj (op ((Opens.map φ).obj V)) := Ψ.hom.app (op V)
  have h : α ≫ f.hom.app (op ((Opens.map φ).obj V)) = f.hom.app (op V) ≫ β :=
    congr(($hf).hom.app (op V))
  have key : f.hom.app (op V) ≫ β ≫ G.obj.map r = (α ≫ F.obj.map r) ≫ f.hom.app (op V) := by
    rw [← reassoc_of% h, Category.assoc, f.hom.naturality]
  exact (congrArg (f.hom.app (op V) ≫ ·) (pushforwardEnd_hom_app w Ψ U)).trans
    (key.trans (congrArg (· ≫ f.hom.app (op V)) (pushforwardEnd_hom_app w Φ U)).symm)

/-- Applying a functor `G` to the sections turns the endomorphism of `q_* F` given by `Φ` into the
one of `q_* (G F)` given by `G Φ`. -/
theorem Sheaf.sheafCompose_map_pushforwardEnd {D : Type*} [Category* D] (G : C ⥤ D)
    [(Opens.grothendieckTopology X).HasSheafCompose G]
    [(Opens.grothendieckTopology Z).HasSheafCompose G] (Φ : F ⟶ (Sheaf.pushforward C φ).obj F) :
    (sheafCompose (Opens.grothendieckTopology Z) G).map (pushforwardEnd w Φ) =
      -- direct images commute with applying `G` to the sections, by definition
      pushforwardEnd (F := (sheafCompose (Opens.grothendieckTopology X) G).obj F) w
        ((sheafCompose (Opens.grothendieckTopology X) G).map Φ) :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun U ↦
    (congrArg G.map (pushforwardEnd_hom_app w Φ U)).trans
      ((G.map_comp _ _).trans (pushforwardEnd_hom_app w
        ((sheafCompose (Opens.grothendieckTopology X) G).map Φ) U).symm)

end TopCat
