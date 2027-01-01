/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors

import TauCeti.CategoryTheory.Thin

/-!
# The endomorphism of a direct image

Let `φ` be an endomorphism of a topological space `X` and let `q : X ⟶ Z` be a continuous map with
`q ∘ φ = q`. The preimage under `q` of an open is stable under `φ`, so a morphism of sheaves
`Φ : F ⟶ φ_* F` acts on the sections of `F` over such preimages. This gives an endomorphism of the
direct image `q_* F`.

## Main definitions

* `TopCat.Sheaf.pushforwardEnd`: the endomorphism of `q_* F` given by `Φ : F ⟶ φ_* F`.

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

variable {C : Type*} [Category* C] (w : 𝟙 X ≫ q = φ ≫ q) {F G : X.Sheaf C}

include w in
/-- The preimage under `q` of an open is stable under `φ`. -/
theorem opensMap_obj_le_of_comp_eq (U : Opens Z) :
    (Opens.map q).obj U ≤ (Opens.map φ).obj ((Opens.map q).obj U) :=
  (congrArg (fun f ↦ (Opens.map f).obj U) w).le

/-- The endomorphism of the direct image `q_* F` given by a morphism `Φ : F ⟶ φ_* F`, where
`q ∘ φ = q`: on the sections over `U`, which are those of `F` over the `φ`-stable open `q⁻¹ U`, it
is `Φ`. For the structure sheaf of a sheafed space this is
`AlgebraicGeometry.SheafedSpace.pushforwardSheafEnd`. -/
def Sheaf.pushforwardEnd (Φ : F ⟶ (Sheaf.pushforward C φ).obj F) :
    (Sheaf.pushforward C q).obj F ⟶ (Sheaf.pushforward C q).obj F :=
  ⟨{  app U := Φ.hom.app (op ((Opens.map q).obj U.unop)) ≫
        F.obj.map (homOfLE (opensMap_obj_le_of_comp_eq w U.unop)).op
      naturality U V i := by
        -- the restriction maps of a direct image are restriction maps of `F`, by definition
        refine (Φ.hom.naturality_assoc ((Opens.map q).map i.unop).op _).trans ?_
        refine .trans ?_ (Category.assoc _ _ _).symm
        exact congrArg (_ ≫ ·) (F.obj.map_comp_map_eq_map_comp_map _ _ _ _) }⟩

/-- On sections over `U`, `pushforwardEnd` is `Φ` followed by the restriction from `φ⁻¹ (q⁻¹ U)` to
`q⁻¹ U`. -/
@[simp]
theorem Sheaf.pushforwardEnd_hom_app (Φ : F ⟶ (Sheaf.pushforward C φ).obj F) (U : (Opens Z)ᵒᵖ) :
    (pushforwardEnd w Φ).hom.app U = Φ.hom.app (op ((Opens.map q).obj U.unop)) ≫
        F.obj.map (homOfLE (opensMap_obj_le_of_comp_eq w U.unop)).op :=
  (rfl)

/-- `pushforwardEnd` is natural: a morphism `f : F ⟶ G` that intertwines `Φ` with `Ψ` induces a
morphism of direct images that intertwines the induced endomorphisms. -/
@[reassoc]
theorem Sheaf.pushforward_map_comp_pushforwardEnd {Φ : F ⟶ (Sheaf.pushforward C φ).obj F}
    {Ψ : G ⟶ (Sheaf.pushforward C φ).obj G} (f : F ⟶ G)
    (hf : Φ ≫ (Sheaf.pushforward C φ).map f = f ≫ Ψ) :
    (Sheaf.pushforward C q).map f ≫ pushforwardEnd w Ψ =
      pushforwardEnd w Φ ≫ (Sheaf.pushforward C q).map f := by
  ext U : 3
  have h : Φ.hom.app (op ((Opens.map q).obj U.unop)) ≫
      f.hom.app (op ((Opens.map φ).obj ((Opens.map q).obj U.unop))) =
        f.hom.app (op ((Opens.map q).obj U.unop)) ≫ Ψ.hom.app (op ((Opens.map q).obj U.unop)) :=
    congr(($hf).hom.app (op ((Opens.map q).obj U.unop)))
  -- on sections over `U` both composites are evaluated by definition, by `pushforwardEnd_hom_app`
  refine (Category.assoc _ _ _).symm.trans (.trans ?_ (Category.assoc _ _ _).symm)
  refine (congrArg (· ≫ _) h.symm).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (f.hom.naturality _).symm)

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
