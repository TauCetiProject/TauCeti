/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.Pullback
public import TauCeti.Topology.Category.TopCat.Opens

/-!
# Pushforward, pullback, and transport of sheaves on topological spaces

Mathlib's `TopCat.Sheaf.pushforward_sheaf_of_sheaf` says that the pushforward of a sheaf along a
continuous map is a sheaf. Along a homeomorphism the converse holds as well, since pushing forward
along the inverse undoes the pushforward. This file records the resulting criterion: a presheaf
isomorphic to the pushforward of another along a homeomorphism is a sheaf exactly when the other
is.

For `TopCat.Sheaf.pushforward`, an equality of a continuous map with an identity or a composite
gives an equality on pushforward objects, and the resulting `eqToHom` transports commute with
pushforward morphisms, evaluate componentwise as `eqToHom` on sections, and agree on underlying
presheaves with right whiskering along `Opens.map`.

It also records that the restriction maps of Mathlib's restriction of a sheaf along an open
embedding, `Topology.IsOpenEmbedding.sheafPullback`, are restriction maps of the original sheaf
between the image opens, and supplies general open-subspace restriction helpers for sheaves and
sheaf morphisms (`TopologicalSpace.Opens.sheafInclusionHom` and
`TopologicalSpace.Opens.sheafHomResLE`).

Finally, it records that the inverse image functor `f⁻¹` of sheaves along a continuous map `f` is
left exact whenever both spaces have sheafification and left Kan extension of presheaves along
`Opens.map f` exists and preserves finite limits (for instance for sheaves of abelian groups); this
specializes Mathlib's `CategoryTheory.Functor.sheafPullbackConstruction.preservesFiniteLimits`.
Since `Opens.map f` is final, `f⁻¹` carries constant sheaves to constant sheaves
(`CategoryTheory.Functor.sheafPullbackConstantSheafIso`), and on global sections this
identification is the unit of `f⁻¹ ⊣ f_*`. Its right exactness and additivity hold for the
pullback along any continuous functor of sites (`TauCeti/CategoryTheory/Sites/Pullback.lean`).

## Main results

* `TopCat.Presheaf.isSheaf_iff_of_iso_pushforward`: the sheaf condition transfers along an
  isomorphism with a pushforward along a homeomorphism, in both directions.
* `TopCat.Sheaf.pushforward_obj_of_eq_id`, `TopCat.Sheaf.pushforward_obj_of_eq_comp`:
  pushforward of a sheaf along a map equal to an identity or a composite.
* `TopCat.Sheaf.eqToHom_hom_app`: sections of `eqToHom` between equal sheaves.
* `TopCat.Sheaf.eqToHom_symm_comp_pushforward_map_of_eq_id`,
  `TopCat.Sheaf.eqToHom_symm_comp_pushforward_map_of_eq_comp`: naturality of pushforward object
  transport with respect to sheaf morphisms.
* `TopCat.Sheaf.eqToHom_hom_comp_whiskerRight_of_eq_id`,
  `TopCat.Sheaf.eqToHom_hom_eq_whiskerRight_of_eq_comp`: comparison of `eqToHom` on pushforward
  sheaves with right whiskering along `Opens.map`.
* `Topology.IsOpenEmbedding.sheafPullback_obj_obj_map`: the restriction maps of the restriction of
  a sheaf along an open embedding.
* `TopologicalSpace.Opens.sheafInclusionHom` and `TopologicalSpace.Opens.sheafHomResLE`: the
  canonical sheaf morphism `F ⟶ (U.inclusion')_* (F|_U)` and the restriction of `φ : S ⟶ f_* R`
  to opens `V ⊆ Y` and `U ⊆ f⁻¹(V)`.
* `TopCat.Hom.preservesFiniteLimits_sheafPullback`: the inverse image of sheaves along a
  continuous map is left exact.
* `TopCat.Hom.final_opensMap`: `Opens.map f` is final, so that the inverse image of a constant
  sheaf is constant (`CategoryTheory.Functor.sheafPullbackConstantSheafIso`).
* `TopCat.Hom.toSheafify_app_top_comp_sheafPullbackConstantSheafIso_inv_hom_app`,
  `TopCat.Hom.constantSheafAdj_homEquiv_sheafPullbackConstantSheafIso_inv`: this identification
  on global sections is the unit of the adjunction `f⁻¹ ⊣ f_*`.
-/

public section

universe w v u

open CategoryTheory TopologicalSpace

namespace TopCat.Presheaf

variable {C : Type u} [Category.{v} C] {X Y : TopCat.{w}}

/-- **The sheaf condition transfers along a homeomorphism.** If `F` is isomorphic to the pushforward
of `G` along a homeomorphism `h`, then `F` is a sheaf exactly when `G` is. -/
theorem isSheaf_iff_of_iso_pushforward (h : Y ≅ X) {F : X.Presheaf C} {G : Y.Presheaf C}
    (α : F ≅ (pushforward C h.hom).obj G) : F.IsSheaf ↔ G.IsSheaf := by
  refine ⟨fun hF ↦ ?_, fun hG ↦ isSheaf_of_iso α.symm (Sheaf.pushforward_sheaf_of_sheaf _ hG)⟩
  -- `G` is the pushforward of `F` along the inverse homeomorphism
  exact isSheaf_of_iso ((pushforward C h.inv).mapIso α ≪≫ (Pushforward.comp h.hom h.inv G).symm ≪≫
      pushforwardEq h.hom_inv_id G ≪≫ Pushforward.id G)
    (Sheaf.pushforward_sheaf_of_sheaf h.inv hF)

end TopCat.Presheaf

namespace TopCat.Sheaf

open Opposite

variable {C : Type u} [Category.{v} C] {X Y Z : TopCat.{w}}

/-- Pushing a sheaf forward along a continuous map equal to the identity returns the sheaf
itself. -/
theorem pushforward_obj_of_eq_id {f : X ⟶ X} (hf : f = 𝟙 X) (F : X.Sheaf C) :
    (pushforward C f).obj F = F := by
  rw [hf]
  rfl

/-- Pushing a sheaf forward along a continuous map equal to a composite agrees with the iterated
pushforward. -/
theorem pushforward_obj_of_eq_comp {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (hfg : h = f ≫ g)
    (F : X.Sheaf C) :
    (pushforward C h).obj F = (pushforward C g).obj ((pushforward C f).obj F) := by
  rw [hfg]
  rfl

/-- On sections over `U`, `eqToHom` between equal sheaves is `eqToHom` of the induced equality of
section objects. -/
theorem eqToHom_hom_app {F G : X.Sheaf C} (h : F = G) (U : (Opens X)ᵒᵖ) :
    (eqToHom h).hom.app U = eqToHom (congrArg (fun S ↦ S.obj.obj U) h) := by
  subst h
  rfl

/-- Transporting along `pushforward_obj_of_eq_id` commutes with pushforward of a sheaf
morphism. -/
@[reassoc]
theorem eqToHom_symm_comp_pushforward_map_of_eq_id {f : X ⟶ X} (hf : f = 𝟙 X)
    {F G : X.Sheaf C} (α : F ⟶ G) :
    eqToHom (pushforward_obj_of_eq_id hf F).symm ≫ (pushforward C f).map α =
      α ≫ eqToHom (pushforward_obj_of_eq_id hf G).symm := by
  subst hf
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Transporting along `pushforward_obj_of_eq_comp` intertwines pushforward of a sheaf morphism
along the composite with iterated pushforward. -/
@[reassoc]
theorem eqToHom_symm_comp_pushforward_map_of_eq_comp {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (hfg : h = f ≫ g) {F G : X.Sheaf C} (α : F ⟶ G) :
    eqToHom (pushforward_obj_of_eq_comp hfg F).symm ≫ (pushforward C h).map α =
      (pushforward C g).map ((pushforward C f).map α) ≫
        eqToHom (pushforward_obj_of_eq_comp hfg G).symm := by
  subst hfg
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- For a continuous map equal to the identity, the underlying presheaf morphism of `eqToHom` into
the pushforward cancels right whiskering along `Opens.map`. -/
@[reassoc]
theorem eqToHom_hom_comp_whiskerRight_of_eq_id {f : X ⟶ X} (hf : f = 𝟙 X) {F : X.Sheaf C}
    (hobj : F = (pushforward C f).obj F) (hop : (Opens.map f).op = 𝟭 (Opens X)ᵒᵖ) :
    (eqToHom hobj).hom ≫ Functor.whiskerRight (eqToHom hop) F.obj = 𝟙 F.obj := by
  subst hf
  ext U : 2
  exact (Category.id_comp _).trans (F.obj.map_id U)

/-- For a continuous map equal to a composite, the underlying presheaf morphism of `eqToHom`
between the composite and iterated pushforwards is right whiskering along `Opens.map`. -/
theorem eqToHom_hom_eq_whiskerRight_of_eq_comp {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (hfg : h = f ≫ g) {F : X.Sheaf C}
    (hobj : (pushforward C h).obj F = (pushforward C g).obj ((pushforward C f).obj F))
    (hop : (Opens.map h).op = (Opens.map g).op ⋙ (Opens.map f).op) :
    (eqToHom hobj).hom = Functor.whiskerRight (eqToHom hop) F.obj := by
  subst hfg
  ext U : 2
  exact (F.obj.map_id _).symm

end TopCat.Sheaf

namespace Topology.IsOpenEmbedding

open TopCat

/-- The restriction maps of the restriction of a sheaf along an open embedding are restriction maps
of the original sheaf between the image opens. -/
theorem sheafPullback_obj_obj_map {C : Type u} [Category.{w} C] {X Y : TopCat.{w}} {f : Y ⟶ X}
    (hf : IsOpenEmbedding f) (F : Sheaf C X) {U V : (Opens Y)ᵒᵖ} (i : U ⟶ V) :
    ((hf.sheafPullback C).obj F).obj.map i = F.obj.map (hf.functor.map i.unop).op :=
  rfl

end Topology.IsOpenEmbedding

namespace TopCat.Hom

open Limits Opposite

noncomputable section

variable {C : Type u} [Category.{v} C] {X Y : TopCat.{w}} (f : X ⟶ Y)

/-- The inverse image of sheaves along a continuous map is left exact, whenever `C`-valued
sheafification exists on both spaces and left Kan extension of presheaves along `Opens.map f`
exists and preserves finite limits (for instance for sheaves of abelian groups). This is Mathlib's
`Functor.sheafPullbackConstruction.preservesFiniteLimits` for `Opens.map f`, which instance search
does not find on its own. -/
instance preservesFiniteLimits_sheafPullback [HasSheafify (Opens.grothendieckTopology X) C]
    [HasSheafify (Opens.grothendieckTopology Y) C]
    [∀ F : (Opens Y)ᵒᵖ ⥤ C, (Opens.map f).op.HasLeftKanExtension F]
    [PreservesFiniteLimits ((Opens.map f).op.lan : ((Opens Y)ᵒᵖ ⥤ C) ⥤ _)] :
    PreservesFiniteLimits ((Opens.map f).sheafPullback C (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology X)) :=
  Functor.sheafPullbackConstruction.preservesFiniteLimits (Opens.map f) C _ _

/-- `Opens.map f` is final, being representably flat. This is Mathlib's
`final_of_representablyFlat` applied to Mathlib's instance `RepresentablyFlat (Opens.map f)`
(in `Mathlib/Topology/Sheaves/SheafCondition/Sites.lean`). -/
instance final_opensMap : (Opens.map f).Final :=
  final_of_representablyFlat _

variable [HasWeakSheafify (Opens.grothendieckTopology X) C]
  [HasWeakSheafify (Opens.grothendieckTopology Y) C]
  [((Opens.map f).sheafPushforwardContinuous C (Opens.grothendieckTopology Y)
    (Opens.grothendieckTopology X)).IsRightAdjoint]

/-- On global sections, the inverse of the identification `f⁻¹ A_Y ≅ A_X` of
`Functor.sheafPullbackConstantSheafIso` sends the constant section to the image under the unit
`A_Y ⟶ f_* f⁻¹ A_Y` of the constant section. This is
`Functor.whiskerLeft_toSheafify_comp_sheafPullbackConstantSheafIso_inv` at the top open; it is
stated over `⊤ : Opens X`, which is `(Opens.map f).obj ⊤` by definition, so that `simp` applies it
to global sections. -/
@[reassoc (attr := simp)]
lemma toSheafify_app_top_comp_sheafPullbackConstantSheafIso_inv_hom_app (A : C) :
    (toSheafify (Opens.grothendieckTopology X) ((Functor.const (Opens X)ᵒᵖ).obj A)).app (op ⊤) ≫
      ((Opens.map f).sheafPullbackConstantSheafIso C _ _ A).inv.hom.app (op ⊤) =
    (toSheafify (Opens.grothendieckTopology Y) ((Functor.const (Opens Y)ᵒᵖ).obj A)).app (op ⊤) ≫
      (((Opens.map f).sheafAdjunctionContinuous C (Opens.grothendieckTopology Y)
        (Opens.grothendieckTopology X)).unit.app
          ((constantSheaf (Opens.grothendieckTopology Y) C).obj A)).hom.app (op ⊤) :=
  congr_app (Functor.whiskerLeft_toSheafify_comp_sheafPullbackConstantSheafIso_inv
    (Opens.map f) C (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) A) (op ⊤)

/-- Under the adjunctions between constant sheaves and global sections, precomposing with the
inverse of the identification `f⁻¹ A_Y ≅ A_X` of `Functor.sheafPullbackConstantSheafIso`
corresponds to composing with the unit `F ⟶ f_* f⁻¹ F` on global sections. -/
lemma constantSheafAdj_homEquiv_sheafPullbackConstantSheafIso_inv
    {A : C} {F : CategoryTheory.Sheaf (Opens.grothendieckTopology Y) C}
    (a : (constantSheaf (Opens.grothendieckTopology Y) C).obj A ⟶ F) :
    (constantSheafAdj (Opens.grothendieckTopology X) C isTerminalTop).homEquiv _ _
        (((Opens.map f).sheafPullbackConstantSheafIso C _ _ A).inv ≫
          ((Opens.map f).sheafPullback C _ _).map a) =
      (constantSheafAdj (Opens.grothendieckTopology Y) C isTerminalTop).homEquiv _ _
        a ≫ (((Opens.map f).sheafAdjunctionContinuous C
          (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).unit.app F).hom.app
            (op ⊤) := by
  rw [constantSheafAdj_homEquiv_apply, constantSheafAdj_homEquiv_apply]
  simp only [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app]
  have hu := congr_app (congrArg (·.hom) (((Opens.map f).sheafAdjunctionContinuous C
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).unit.naturality a)) (op ⊤)
  simp only [NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom, Functor.id_map,
    Functor.comp_map, Functor.sheafPushforwardContinuous_map_hom_app] at hu
  simp only [NatTrans.comp_app, ObjectProperty.ι_map, sheafToPresheaf,
    ObjectProperty.FullSubcategory.comp_hom,
    toSheafify_app_top_comp_sheafPullbackConstantSheafIso_inv_hom_app_assoc]
  rw [Category.assoc, hu]
  -- The statement itself identifies `⊤ : Opens X` with `(Opens.map f).obj ⊤`, as the sections of
  -- `f_* f⁻¹ F` over `⊤`; `hu` is stated over the latter.
  exact Category.assoc _ _ _

end

end TopCat.Hom

namespace TopologicalSpace.Opens

open Opposite Topology

section SheafRestriction

noncomputable section

variable {X Y : TopCat.{u}}

/-- For an open subset `U` of `X` and a sheaf `F` on `X`, the canonical morphism
`F ⟶ (U.inclusion')_* (F|_U)` induced by the counit
`(U.inclusion') '' ((U.inclusion')⁻¹ W) ≤ W` of `U.isOpenEmbedding.isOpenMap.adjunction`. -/
def sheafInclusionHom (U : Opens X) (A : Type*) [Category.{u} A] (F : X.Sheaf A) :
    F ⟶ ((Opens.map U.inclusion').sheafPushforwardContinuous A
      (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology ((Opens.toTopCat X).obj U))).obj
        ((U.isOpenEmbedding.sheafPullback A).obj F) where
  hom :=
    Functor.whiskerRight (NatTrans.op U.isOpenEmbedding.isOpenMap.adjunction.counit) F.obj

/-- On sections over `W`, `sheafInclusionHom` restricts along `W ⊓ U ≤ W`. -/
@[simp]
theorem sheafInclusionHom_hom_app (U : Opens X) (A : Type*) [Category.{u} A]
    (F : X.Sheaf A) (W : (Opens X)ᵒᵖ) :
    (U.sheafInclusionHom A F).hom.app W =
      F.obj.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W.unop).op :=
  (rfl)

/-- Restriction of a sheaf morphism `φ : S ⟶ f_* R` to open subspaces `V ⊆ Y` and `U ⊆ f⁻¹(V)`
along `Opens.resLE f V U e`. -/
def sheafHomResLE {A : Type*} [Category.{u} A] {f : X ⟶ Y}
    {S : Y.Sheaf A} {R : X.Sheaf A}
    (φ : S ⟶ ((Opens.map f).sheafPushforwardContinuous A
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
    (V : Opens Y) (U : Opens X) (e : U ≤ (Opens.map f).obj V) :
    (V.isOpenEmbedding.sheafPullback A).obj S ⟶
      ((Opens.map (Opens.resLE f V U e)).sheafPushforwardContinuous A
        (Opens.grothendieckTopology ((Opens.toTopCat Y).obj V))
        (Opens.grothendieckTopology ((Opens.toTopCat X).obj U))).obj
          ((U.isOpenEmbedding.sheafPullback A).obj R) where
  hom :=
    { app W := φ.hom.app (op (V.isOpenEmbedding.functor.obj W.unop)) ≫
        R.obj.map (homOfLE (Opens.functor_map_resLE_le f V U e W.unop)).op
      naturality W₁ W₂ g := by
        have hnat := φ.hom.naturality (V.isOpenEmbedding.functor.map g.unop).op
        have hR :
            R.obj.map ((Opens.map f).map (V.isOpenEmbedding.functor.map g.unop)).op ≫
              R.obj.map (homOfLE (Opens.functor_map_resLE_le f V U e W₂.unop)).op =
            R.obj.map (homOfLE (Opens.functor_map_resLE_le f V U e W₁.unop)).op ≫
              R.obj.map (U.isOpenEmbedding.functor.map
                ((Opens.map (Opens.resLE f V U e)).map g.unop)).op := by
          simp only [← R.obj.map_comp, ← op_comp]
          exact congrArg (R.obj.map ∘ Quiver.Hom.op) (Subsingleton.elim _ _)
        dsimp [Topology.IsOpenEmbedding.sheafPullback, Functor.sheafPushforwardContinuous] at hnat ⊢
        simp only [Category.assoc]
        rw [← Category.assoc, hnat, Category.assoc, hR] }

/-- Component of `Opens.sheafHomResLE` on an open `W` of `(Opens.toTopCat Y).obj V`. -/
@[simp]
theorem sheafHomResLE_hom_app {A : Type*} [Category.{u} A] {f : X ⟶ Y}
    {S : Y.Sheaf A} {R : X.Sheaf A}
    (φ : S ⟶ ((Opens.map f).sheafPushforwardContinuous A
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
    (V : Opens Y) (U : Opens X) (e : U ≤ (Opens.map f).obj V)
    (W : (Opens ((Opens.toTopCat Y).obj V))ᵒᵖ) :
    (Opens.sheafHomResLE φ V U e).hom.app W =
      φ.hom.app (op (V.isOpenEmbedding.functor.obj W.unop)) ≫
        R.obj.map (homOfLE (Opens.functor_map_resLE_le f V U e W.unop)).op :=
  (rfl)

/-- The composite preimage functor `Opens.map f ⋙ Opens.map U.inclusion'` is continuous. -/
instance isContinuous_map_comp_map_inclusion' (f : X ⟶ Y) (U : Opens X) :
    (Opens.map f ⋙ Opens.map U.inclusion').IsContinuous
      (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology ((Opens.toTopCat X).obj U)) :=
  Functor.isContinuous_comp _ _ _ (Opens.grothendieckTopology X) _

/-- The composite preimage functor `Opens.map V.inclusion' ⋙ Opens.map (Opens.resLE f V U e)`
is continuous. -/
instance isContinuous_map_inclusion'_comp_map_resLE (f : X ⟶ Y) (V : Opens Y) (U : Opens X)
    (e : U ≤ (Opens.map f).obj V) :
    (Opens.map V.inclusion' ⋙ Opens.map (Opens.resLE f V U e)).IsContinuous
      (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology ((Opens.toTopCat X).obj U)) :=
  Functor.isContinuous_comp _ _ _ (Opens.grothendieckTopology ((Opens.toTopCat Y).obj V)) _

/-- Compatibility of `sheafHomResLE` with `sheafInclusionHom`: restricting `S` to `V` and applying
`sheafHomResLE` agrees with applying `φ` and restricting `R` to `U` along the commutative square
`resLE_comp_inclusion'`. -/
theorem sheafInclusionHom_comp_map_sheafHomResLE {A : Type*} [Category.{u} A] {f : X ⟶ Y}
    {S : Y.Sheaf A} {R : X.Sheaf A}
    (φ : S ⟶ ((Opens.map f).sheafPushforwardContinuous A
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
    (V : Opens Y) (U : Opens X) (e : U ≤ (Opens.map f).obj V) :
    (V.sheafInclusionHom A S ≫
          ((Opens.map V.inclusion').sheafPushforwardContinuous A
            (Opens.grothendieckTopology Y)
            (Opens.grothendieckTopology ((Opens.toTopCat Y).obj V))).map
              (Opens.sheafHomResLE φ V U e) :
        S ⟶ ((Opens.map V.inclusion' ⋙
            Opens.map (Opens.resLE f V U e)).sheafPushforwardContinuous
          A (Opens.grothendieckTopology Y)
          (Opens.grothendieckTopology ((Opens.toTopCat X).obj U))).obj
            ((U.isOpenEmbedding.sheafPullback A).obj R)) ≫
      (Functor.sheafPushforwardContinuousNatTrans
        (Opens.mapCompResLEIso f V U e).hom A
          (Opens.grothendieckTopology Y)
          (Opens.grothendieckTopology ((Opens.toTopCat X).obj U))).app
            ((U.isOpenEmbedding.sheafPullback A).obj R) =
      (φ ≫ ((Opens.map f).sheafPushforwardContinuous A
          (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).map
            (U.sheafInclusionHom A R) :
        S ⟶ ((Opens.map f ⋙ Opens.map U.inclusion').sheafPushforwardContinuous
          A (Opens.grothendieckTopology Y)
          (Opens.grothendieckTopology ((Opens.toTopCat X).obj U))).obj
            ((U.isOpenEmbedding.sheafPullback A).obj R)) := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun Z ↦ ?_))
  have hnat := φ.hom.naturality (V.isOpenEmbedding.isOpenMap.adjunction.counit.app Z.unop).op
  have hR :
      R.obj.map ((Opens.map f).map
          (V.isOpenEmbedding.isOpenMap.adjunction.counit.app Z.unop)).op ≫
        R.obj.map (homOfLE (Opens.functor_map_resLE_le f V U e
          ((Opens.map V.inclusion').obj Z.unop))).op ≫
        R.obj.map (U.isOpenEmbedding.functor.map
          ((Opens.mapCompResLEIso f V U e).hom.app Z.unop)).op =
      R.obj.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app
          ((Opens.map f).obj Z.unop)).op := by
    simp only [← R.obj.map_comp, ← op_comp]
    exact congrArg (R.obj.map ∘ Quiver.Hom.op) (Subsingleton.elim _ _)
  dsimp [sheafInclusionHom, sheafHomResLE, Topology.IsOpenEmbedding.sheafPullback,
    Functor.sheafPushforwardContinuous, Functor.sheafPushforwardContinuousNatTrans] at hnat ⊢
  simp only [Category.assoc]
  rw [← Category.assoc, hnat, Category.assoc, hR]
  rfl

end

end SheafRestriction

end TopologicalSpace.Opens
