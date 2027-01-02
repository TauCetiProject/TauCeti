/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Inseparable
public import TauCeti.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.Pullback
import TauCeti.CategoryTheory.Thin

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

The inverse image functor `TopCat.Sheaf.pullback` along the identity is the identity, and inverse
images compose: for `f ≫ g = h`, the inverse image along `g` followed by the inverse image along `f`
is the inverse image along `h`. These are `CategoryTheory.Functor.sheafPullbackId'` and
`CategoryTheory.Functor.sheafPullbackComp'` for the functors `Opens.map`.
Morphisms out of an inverse image `π^* F` are determined by their composites with the unit
`F ⟶ π_* π^* F`. For `h ≫ π = π`, the identification `h^* π^* F ≅ π^* F` is adjoint to a morphism
`π^* F ⟶ h_* π^* F`, which after the unit is a restriction along `π⁻¹ U = h⁻¹ (π⁻¹ U)`; these
morphisms are the identity for `h = 𝟙` and compose along composites of maps `h`.

It also records that the restriction maps of Mathlib's restriction of a sheaf along an open
embedding, `Topology.IsOpenEmbedding.sheafPullback`, are restriction maps of the original sheaf
between the image opens.

Finally, it records that the inverse image functor `f⁻¹` of sheaves along a continuous map `f` is
left exact whenever both spaces have sheafification and left Kan extension of presheaves along
`Opens.map f` exists and preserves finite limits (for instance for sheaves of abelian groups); this
specializes Mathlib's `CategoryTheory.Functor.sheafPullbackConstruction.preservesFiniteLimits`.
Since `Opens.map f` is final, `f⁻¹` carries constant sheaves to constant sheaves
(`CategoryTheory.Functor.sheafPullbackConstantSheafIso`), and on global sections this
identification is the unit of `f⁻¹ ⊣ f_*`. Its right exactness and additivity hold for the
pullback along any continuous functor of sites (`TauCeti/CategoryTheory/Sites/Pullback.lean`).
Since constant sheaves of zero objects are zero, the inverse image of a zero sheaf is the constant
sheaf with value a zero object.

## Main results

* `TopCat.Presheaf.isSheaf_iff_of_iso_pushforward`: the sheaf condition transfers along an
  isomorphism with a pushforward along a homeomorphism, in both directions.
* `TopCat.Presheaf.pushforward_map_comp_pushforwardEq_hom_app`: sections of a pushed-forward
  coefficient morphism transported along an equality `f ≫ g = h`.
* `TopCat.Sheaf.pushforward_obj_of_eq_id`, `TopCat.Sheaf.pushforward_obj_of_eq_comp`:
  pushforward of a sheaf along a map equal to an identity or a composite.
* `TopCat.Sheaf.eqToHom_hom_app`: sections of `eqToHom` between equal sheaves.
* `TopCat.Sheaf.eqToHom_symm_comp_pushforward_map_of_eq_id`,
  `TopCat.Sheaf.eqToHom_symm_comp_pushforward_map_of_eq_comp`: naturality of pushforward object
  transport with respect to sheaf morphisms.
* `TopCat.Sheaf.eqToHom_hom_comp_whiskerRight_of_eq_id`,
  `TopCat.Sheaf.eqToHom_hom_eq_whiskerRight_of_eq_comp`: comparison of `eqToHom` on pushforward
  sheaves with right whiskering along `Opens.map`.
* `TopCat.Sheaf.pullbackIdIso`, `TopCat.Sheaf.pullbackCompIsoOfEq`: the inverse image along the
  identity is the identity, and inverse images compose.
* `TopCat.Sheaf.pullbackIdIso_eq`, `TopCat.Sheaf.pullbackCompIsoOfEq_eq`: these are
  `CategoryTheory.Functor.sheafPullbackId'` and `CategoryTheory.Functor.sheafPullbackComp'`.
* `TopCat.Sheaf.pullbackIdIso_hom_app_eq_counit_app`,
  `TopCat.Sheaf.pullbackCompIsoOfEq_inv_app_comp_counit_app`: these identifications in terms of the
  counits of the adjunctions between inverse and direct image.
* `TopCat.Sheaf.preservesFiniteLimits_pullback`, `TopCat.Sheaf.pullback_additive`: the inverse image
  is left exact and additive.
* `TopCat.Sheaf.preservesFiniteLimits_pushforward`,
  `TopCat.Sheaf.preservesZeroMorphisms_pushforward`: the direct image preserves finite limits and
  zero morphisms.
* `TopCat.Sheaf.pullback_hom_ext`: morphisms out of an inverse image are determined after the unit.
* `TopCat.Sheaf.pullback_map_eq_of_forall_app_eq`: morphisms of sheaves which agree over an open set
  have equal inverse images along maps into this open set.
* `TopCat.Sheaf.pushforwardSpecializes`: for `f y ⤳ g (p y)` for every `y`, the restriction map
  `f_* G ⟶ g_* p_* G`.
* `TopCat.Sheaf.pullbackToPushforwardOfSpecializes`: its mate `g⁻¹ F ⟶ p_* f⁻¹ F`, natural in `F`,
  with the characterizing property
  `TopCat.Sheaf.unit_app_comp_pushforward_map_pullbackToPushforwardOfSpecializes_app` and the laws
  `TopCat.Sheaf.pullbackToPushforwardOfSpecializes_id_app` and
  `TopCat.Sheaf.pullbackToPushforwardOfSpecializes_comp_app`. For a commutative triangle it is
  `TopCat.Sheaf.pullbackToPushforwardOfCompEq`
  (`TopCat.Sheaf.pullbackToPushforwardOfSpecializes_app_of_comp_eq`).
* `TopCat.Sheaf.pullbackToPushforwardOfCompEq`: for `f ≫ g = h`, the morphism `g^* F ⟶ f_* h^* F`
  adjoint to `TopCat.Sheaf.pullbackCompIsoOfEq`, with its characterization
  `TopCat.Sheaf.unit_app_hom_app_comp_pullbackToPushforwardOfCompEq_hom_app`, the naturality
  `TopCat.Sheaf.pullbackToPushforwardOfCompEq_naturality` in `F`, and the laws
  `TopCat.Sheaf.pullbackToPushforwardOfCompEq_id` and
  `TopCat.Sheaf.pullbackToPushforwardOfCompEq_comp`.
* `Topology.IsOpenEmbedding.sheafPullback_obj_obj_map`: the restriction maps of the restriction of
  a sheaf along an open embedding.
* `Topology.IsOpenEmbedding.toPushforwardSheafPullback`: the morphism from a sheaf to the direct
  image of its restriction along an open embedding.
* `TopCat.Hom.preservesFiniteLimits_sheafPullback`: the inverse image of sheaves along a
  continuous map is left exact.
* `TopCat.Hom.final_opensMap`: `Opens.map f` is final, so that the inverse image of a constant
  sheaf is constant (`CategoryTheory.Functor.sheafPullbackConstantSheafIso`).
* `TopCat.Hom.toSheafify_app_top_comp_sheafPullbackConstantSheafIso_inv_hom_app`: this
  identification on global sections is the unit of the adjunction `f⁻¹ ⊣ f_*`.
* `TopCat.Sheaf.nonempty_pullback_iso_constantSheaf_of_isZero`: the inverse image of a zero sheaf
  is constant with value a zero object.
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

open Opposite in
/-- On sections over `V`, pushing a coefficient morphism `α : F ⟶ f_* G` forward along `g` and
transporting it along `f ≫ g = h` is `α` over `g⁻¹ V` followed by a restriction of `G`. -/
theorem pushforward_map_comp_pushforwardEq_hom_app {X' : TopCat.{w}} {f : X ⟶ X'}
    {g : X' ⟶ Y} {h : X ⟶ Y} (hfg : f ≫ g = h) {F : X'.Presheaf C} {G : X.Presheaf C}
    (α : F ⟶ (pushforward C f).obj G) (V : (Opens Y)ᵒᵖ) :
    ((pushforward C g).map α ≫ (Pushforward.comp f g G).inv ≫ (pushforwardEq hfg G).hom).app V =
      α.app (op ((Opens.map g).obj V.unop)) ≫
        G.map (eqToHom (congrArg (fun f ↦ (Opens.map f).op.obj V) hfg)) := by
  simp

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

/-- If `f y ⤳ g (p y)` for every `y`, then `p⁻¹ (g⁻¹ U)` is contained in `f⁻¹ U` for every open
`U`, and the restriction of sections is a map `f_* G ⟶ g_* p_* G`, natural in the sheaf `G`. -/
def pushforwardSpecializes (C : Type u) [Category.{v} C] (p : Y ⟶ Z) {f : Y ⟶ X} {g : Z ⟶ X}
    (h : ∀ y, f y ⤳ g (p y)) : pushforward C f ⟶ pushforward C p ⋙ pushforward C g :=
  letI τ : Opens.map g ⋙ Opens.map p ⟶ Opens.map f :=
    { app U := homOfLE fun y hy ↦ (h y).mem_open U.isOpen hy
      naturality _ _ _ := Subsingleton.elim _ _ }
  haveI := Functor.isContinuous_comp (Opens.map g) (Opens.map p) (Opens.grothendieckTopology X)
    (Opens.grothendieckTopology Z) (Opens.grothendieckTopology Y)
  Functor.sheafPushforwardContinuousNatTrans τ C (Opens.grothendieckTopology X)
    (Opens.grothendieckTopology Y)

/-- Over an open subset, `TopCat.Sheaf.pushforwardSpecializes` is a restriction map. -/
@[simp]
theorem pushforwardSpecializes_app_hom_app (p : Y ⟶ Z) {f : Y ⟶ X} {g : Z ⟶ X}
    (h : ∀ y, f y ⤳ g (p y)) (G : Y.Sheaf C) (U : Opens X) :
    ((pushforwardSpecializes C p h).app G).hom.app (op U) =
      G.presheaf.map (homOfLE fun y hy ↦ (h y).mem_open U.isOpen hy :
        (Opens.map p).obj ((Opens.map g).obj U) ⟶ (Opens.map f).obj U).op :=
  (rfl)

section Pullback

open Limits

variable (A : Type*) [Category.{w} A] {FA : A → A → Type*} {CA : A → Type w}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA] [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]

/-- The inverse image of sheaves along a continuous map is left exact. -/
instance preservesFiniteLimits_pullback (f : X ⟶ Y) : PreservesFiniteLimits (pullback A f) :=
  -- Mathlib's instance for `Functor.sheafPullback`, named because the search for it times out
  Functor.SmallCategories.instPreservesFiniteLimitsSheafSheafPullbackOfRepresentablyFlat
    (Opens.map f) A _ _

/-- Direct image along a bundled continuous map has a left adjoint. Instance search does not find
Mathlib's instance for a general morphism of `TopCat` here, since the carrier of `TopCat.of X` is
unfolded. -/
instance isRightAdjoint_pushforward_ofHom {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : (pushforward A (TopCat.ofHom f)).IsRightAdjoint :=
  (pullbackPushforwardAdjunction A _).isRightAdjoint

/-- The inverse image of sheaves with values in a preadditive category is additive. -/
instance pullback_additive [Preadditive A] (f : X ⟶ Y) : (pullback A f).Additive :=
  inferInstanceAs ((Opens.map f).sheafPullback A _ _).Additive

/-- Direct image of sheaves along a continuous map preserves finite limits. -/
instance preservesFiniteLimits_pushforward {B : Type*} [Category* B] [HasFiniteLimits B]
    (f : X ⟶ Y) : PreservesFiniteLimits (pushforward B f) :=
  inferInstanceAs (PreservesFiniteLimits ((Opens.map f).sheafPushforwardContinuous B _ _))

/-- Direct image of sheaves along a continuous map preserves zero morphisms. -/
instance preservesZeroMorphisms_pushforward {B : Type*} [Category* B] [HasZeroMorphisms B]
    (f : X ⟶ Y) : (pushforward B f).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- The case of a bundled continuous map of
`TopCat.Sheaf.preservesFiniteLimits_pushforward`. Instance search does not find it from the general
case, since the carrier of `TopCat.of X` is unfolded. -/
instance preservesFiniteLimits_pushforward_ofHom {B : Type*} [Category* B] [HasFiniteLimits B]
    {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    PreservesFiniteLimits (pushforward B (TopCat.ofHom f)) :=
  preservesFiniteLimits_pushforward _

/-- The case of a bundled continuous map of
`TopCat.Sheaf.preservesZeroMorphisms_pushforward`. -/
instance preservesZeroMorphisms_pushforward_ofHom {B : Type*} [Category* B] [HasZeroMorphisms B]
    {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    (pushforward B (TopCat.ofHom f)).PreservesZeroMorphisms :=
  preservesZeroMorphisms_pushforward _

/-- The inverse image of sheaves along the identity is the identity functor. -/
noncomputable def pullbackIdIso (X : TopCat.{w}) : pullback A (𝟙 X) ≅ 𝟭 (X.Sheaf A) :=
  Functor.sheafPullbackId' (Opens.mapId X) A _

/-- `pullbackIdIso` is `CategoryTheory.Functor.sheafPullbackId'` for `Opens.mapId`, so the
site-level API for the latter applies to it. -/
theorem pullbackIdIso_eq (X : TopCat.{w}) :
    pullbackIdIso A X = Functor.sheafPullbackId' (Opens.mapId X) A _ := (rfl)

/-- Inverse images of sheaves compose: for `f ≫ g = h`, the inverse image along `g` followed by
the inverse image along `f` is the inverse image along `h`. -/
noncomputable def pullbackCompIsoOfEq {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (hfg : f ≫ g = h) :
    pullback A g ⋙ pullback A f ≅ pullback A h :=
  Functor.sheafPullbackComp' ((Opens.mapComp f g).symm ≪≫ Opens.mapIso _ _ hfg) A _ _ _

/-- `pullbackCompIsoOfEq` is `CategoryTheory.Functor.sheafPullbackComp'` for the comparison
`Opens.map h ≅ Opens.map g ⋙ Opens.map f`, so the site-level API for the latter applies to it. -/
theorem pullbackCompIsoOfEq_eq {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (hfg : f ≫ g = h) :
    pullbackCompIsoOfEq A hfg =
      Functor.sheafPullbackComp' ((Opens.mapComp f g).symm ≪≫ Opens.mapIso _ _ hfg) A _ _ _ :=
  (rfl)

/-- The identification `(𝟙 X)⁻¹ ≅ 𝟭` of `TopCat.Sheaf.pullbackIdIso` is the counit of
`(𝟙 X)⁻¹ ⊣ (𝟙 X)_*`. The direct image `(𝟙 X)_* F` is `F` by definition
(`TopCat.Sheaf.pushforward_obj_of_eq_id`). -/
theorem pullbackIdIso_hom_app_eq_counit_app (F : X.Sheaf A) :
    (pullbackIdIso A X).hom.app F = (pullbackPushforwardAdjunction A (𝟙 X)).counit.app F := by
  let adj := pullbackPushforwardAdjunction A (𝟙 X)
  -- `(𝟙 X)⁻¹ ≅ 𝟭` is conjugate to `(𝟙 X)_* ≅ 𝟭`, the identity on sections.
  have h : (conjugateEquiv .id adj (pullbackIdIso A X).hom).app F = 𝟙 F := by
    rw [pullbackIdIso_eq]
    refine (congrArg (·.app F)
      (Functor.conjugateEquiv_sheafPullbackId'_hom (Opens.mapId X) A _)).trans ?_
    ext U : 3
    exact (Functor.sheafPushforwardContinuousId'_inv_app_hom_app _ _ _ F U).trans (F.obj.map_id U)
  refine ((conjugateEquiv_counit .id adj _ F).trans (Category.comp_id _)).symm.trans ?_
  refine (congrArg (fun a ↦ (pullback A (𝟙 X)).map a ≫ adj.counit.app F) h).trans ?_
  exact (congrArg (· ≫ adj.counit.app F) (CategoryTheory.Functor.map_id _ _)).trans
    (Category.id_comp _)

/-- The counit of `(f ≫ g)⁻¹ ⊣ (f ≫ g)_*` is, after the identification `f⁻¹ g⁻¹ ≅ (f ≫ g)⁻¹` of
`TopCat.Sheaf.pullbackCompIsoOfEq`, the counit of the composite of `g⁻¹ ⊣ g_*` and `f⁻¹ ⊣ f_*`. The
direct image `(f ≫ g)_* F` is `g_* f_* F` by definition
(`TopCat.Sheaf.pushforward_obj_of_eq_comp`). -/
theorem pullbackCompIsoOfEq_inv_app_comp_counit_app (f : X ⟶ Y) (g : Y ⟶ Z) (F : X.Sheaf A) :
    (pullbackCompIsoOfEq A (Eq.refl (f ≫ g))).inv.app ((pushforward A (f ≫ g)).obj F) ≫
        ((pullbackPushforwardAdjunction A g).comp
          (pullbackPushforwardAdjunction A f)).counit.app F =
      (pullbackPushforwardAdjunction A (f ≫ g)).counit.app F := by
  let adjf := pullbackPushforwardAdjunction A f
  let adjg := pullbackPushforwardAdjunction A g
  let adj := pullbackPushforwardAdjunction A (f ≫ g)
  -- `f⁻¹ g⁻¹ ≅ (f ≫ g)⁻¹` is conjugate to `(f ≫ g)_* ≅ g_* f_*`, the identity on sections.
  have h : (conjugateEquiv (adjg.comp adjf) adj
      (pullbackCompIsoOfEq A (Eq.refl (f ≫ g))).inv).app F =
      𝟙 ((pushforward A (f ≫ g)).obj F) := by
    rw [pullbackCompIsoOfEq_eq]
    refine (congrArg (·.app F) (Functor.conjugateEquiv_sheafPullbackComp'_inv
      ((Opens.mapComp f g).symm ≪≫ Opens.mapIso _ _ rfl) A (Opens.grothendieckTopology Z)
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X))).trans ?_
    ext U : 3
    exact (Functor.sheafPushforwardContinuousComp'_hom_app_hom_app ..).trans (F.obj.map_id _)
  refine (conjugateEquiv_counit (adjg.comp adjf) adj _ F).symm.trans ?_
  refine (congrArg (fun a ↦ (pullback A (f ≫ g)).map a ≫ adj.counit.app F) h).trans ?_
  exact (congrArg (· ≫ adj.counit.app F) (CategoryTheory.Functor.map_id _ _)).trans
    (Category.id_comp _)

variable {A} (π : X ⟶ Y) (F : Y.Sheaf A)

/-- Morphisms out of an inverse image `π^* F` are determined by their composites with the unit
`F ⟶ π_* π^* F`. -/
theorem pullback_hom_ext {G : X.Sheaf A} {φ₁ φ₂ : (pullback A π).obj F ⟶ G}
    (h : ((pullbackPushforwardAdjunction A π).unit.app F).hom ≫
        (Presheaf.pushforward A π).map φ₁.hom =
      ((pullbackPushforwardAdjunction A π).unit.app F).hom ≫
        (Presheaf.pushforward A π).map φ₂.hom) :
    φ₁ = φ₂ :=
  ((pullbackPushforwardAdjunction A π).homEquiv _ _).injective <| by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    exact ObjectProperty.hom_ext _ h

open Opposite in
/-- Two morphisms of sheaves which agree over an open set `W` have equal inverse images along any
map with values in `W`. -/
theorem pullback_map_eq_of_forall_app_eq {F G : Y.Sheaf A} {f g : F ⟶ G} (W : Opens Y)
    (hW : ∀ x, π x ∈ W) (h : ∀ V ≤ W, f.hom.app (op V) = g.hom.app (op V)) :
    (pullback A π).map f = (pullback A π).map g := by
  let adj := pullbackPushforwardAdjunction A π
  suffices H : f ≫ adj.unit.app G = g ≫ adj.unit.app G by
    apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, adj.unit_naturality,
      adj.unit_naturality]
    exact H
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ?_))
  let i : U.unop ⊓ W ⟶ U.unop := homOfLE inf_le_left
  -- `U ⊓ W` and `U` have the same preimage, so the restriction between them is invertible
  have : IsIso ((Opens.map π).map i) :=
    ⟨homOfLE fun x hx ↦ ⟨hx, hW x⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  -- Restriction in the direct image is by definition restriction along (Opens.map π).map i.
  have : IsIso (((pushforward A π).obj ((pullback A π).obj G)).obj.map i.op) :=
    inferInstanceAs (IsIso (((pullback A π).obj G).obj.map ((Opens.map π).map i).op))
  have key (c : F ⟶ G) : (c ≫ adj.unit.app G).hom.app U ≫
        ((pushforward A π).obj ((pullback A π).obj G)).obj.map i.op =
      F.obj.map i.op ≫ c.hom.app (op (U.unop ⊓ W)) ≫ (adj.unit.app G).hom.app _ :=
    ((c ≫ adj.unit.app G).hom.naturality i.op).symm
  rw [← cancel_mono (((pushforward A π).obj ((pullback A π).obj G)).obj.map i.op)]
  exact (key f).trans ((congr(F.obj.map i.op ≫ $(h _ inf_le_right) ≫ _)).trans (key g).symm)

variable {W : TopCat.{w}}

section Specializes

variable (A) in
/-- If `f y ⤳ g (p y)` for every `y`, the specialization map `g⁻¹ F ⟶ p_* f⁻¹ F`, natural in the
sheaf `F`. It is the mate, under the adjunctions between inverse and direct images along `f` and
`g`, of the restriction `TopCat.Sheaf.pushforwardSpecializes`. -/
noncomputable def pullbackToPushforwardOfSpecializes (p : X ⟶ Y) {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : ∀ x, f x ⤳ g (p x)) : pullback A g ⟶ pullback A f ⋙ pushforward A p :=
  (mateEquiv (G := 𝟭 _) (H := pushforward A p) (pullbackPushforwardAdjunction A f)
    (pullbackPushforwardAdjunction A g)).symm
      (TwoSquare.mk _ _ _ _ (pushforwardSpecializes A p h))

/-- The adjoint of `TopCat.Sheaf.pullbackToPushforwardOfSpecializes` is the unit for `f` followed by
restriction. -/
@[reassoc (attr := simp)]
theorem unit_app_comp_pushforward_map_pullbackToPushforwardOfSpecializes_app (p : X ⟶ Y)
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : ∀ x, f x ⤳ g (p x)) (F : Z.Sheaf A) :
    (pullbackPushforwardAdjunction A g).unit.app F ≫
        (pushforward A g).map ((pullbackToPushforwardOfSpecializes A p h).app F) =
      (pullbackPushforwardAdjunction A f).unit.app F ≫
        (pushforwardSpecializes A p h).app ((pullback A f).obj F) :=
  (unit_mateEquiv_symm (G := 𝟭 _) (H := pushforward A p) (pullbackPushforwardAdjunction A f)
    (pullbackPushforwardAdjunction A g) (TwoSquare.mk _ _ _ _ (pushforwardSpecializes A p h))
    F).symm

/-- The specialization map sends the section of `g⁻¹ F` that comes from a section of `F` over `U`
to the restriction of the section of `f⁻¹ F` that comes from the same section. -/
@[reassoc]
theorem unit_app_hom_app_comp_pullbackToPushforwardOfSpecializes_app_hom_app (p : X ⟶ Y)
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : ∀ x, f x ⤳ g (p x)) (F : Z.Sheaf A) (U : Opens Z) :
    ((pullbackPushforwardAdjunction A g).unit.app F).hom.app (op U) ≫
        ((pullbackToPushforwardOfSpecializes A p h).app F).hom.app (op ((Opens.map g).obj U)) =
      ((pullbackPushforwardAdjunction A f).unit.app F).hom.app (op U) ≫
        ((pullback A f).obj F).presheaf.map (homOfLE fun x hx ↦ (h x).mem_open U.isOpen hx :
          (Opens.map p).obj ((Opens.map g).obj U) ⟶ (Opens.map f).obj U).op :=
  congr(($(unit_app_comp_pushforward_map_pullbackToPushforwardOfSpecializes_app p h F)).hom.app
    (op U))

/-- The specialization map of a composite triangle is the composite of the specialization maps. -/
theorem pullbackToPushforwardOfSpecializes_comp_app (p : X ⟶ Y) (q : W ⟶ X) {f : X ⟶ Z}
    {g : Y ⟶ Z} {k : W ⟶ Z} (hq : ∀ w, k w ⤳ f (q w)) (hp : ∀ x, f x ⤳ g (p x)) (F : Z.Sheaf A) :
    (pullbackToPushforwardOfSpecializes A (q ≫ p) fun w ↦ (hq w).trans (hp (q w))).app F =
      (pullbackToPushforwardOfSpecializes A p hp).app F ≫
        (pushforward A p).map ((pullbackToPushforwardOfSpecializes A q hq).app F) := by
  refine pullback_hom_ext g F (NatTrans.ext (funext fun U ↦ ?_))
  refine (unit_app_hom_app_comp_pullbackToPushforwardOfSpecializes_app_hom_app (q ≫ p) _ F
    U.unop).trans ?_
  -- The objects agree only after unfolding the direct images, so `rw` cannot match: move the
  -- components of the maps for `p` and `q` past the units in turn, then merge the restrictions.
  have h₁ := ((pullbackToPushforwardOfSpecializes A q hq).app F).hom.naturality
    (homOfLE fun x hx ↦ (hp x).mem_open U.unop.isOpen hx :
      (Opens.map p).obj ((Opens.map g).obj U.unop) ⟶ (Opens.map f).obj U.unop).op
  refine Eq.trans ?_ ((congrArg (· ≫ _)
    (unit_app_hom_app_comp_pullbackToPushforwardOfSpecializes_app_hom_app p hp F
      U.unop)).symm.trans (Category.assoc _ _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) h₁.symm)
  refine Eq.trans ?_ ((congrArg (· ≫ _)
    (unit_app_hom_app_comp_pullbackToPushforwardOfSpecializes_app_hom_app q hq F
      U.unop)).symm.trans (Category.assoc _ _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (_ ≫ ·) (Functor.map_comp_map_eq _ _ _ _).symm

end Specializes

/-- For `f ≫ g = h`, the canonical morphism `g^* F ⟶ f_* h^* F`: it is adjoint, under
`f^* ⊣ f_*`, to the identification `f^* g^* F ≅ h^* F` of `TopCat.Sheaf.pullbackCompIsoOfEq`. -/
noncomputable def pullbackToPushforwardOfCompEq {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (hfg : f ≫ g = h) (F : Z.Sheaf A) :
    (pullback A g).obj F ⟶ (pushforward A f).obj ((pullback A h).obj F) :=
  (pullbackPushforwardAdjunction A f).homEquiv _ _ ((pullbackCompIsoOfEq A hfg).hom.app F)

/-- The characterizing property of `TopCat.Sheaf.pullbackToPushforwardOfCompEq`: after the unit
`F ⟶ g_* g^* F`, its component over `g⁻¹ U` is the unit `F ⟶ h_* h^* F` followed by the
restriction along `h⁻¹ U = f⁻¹ (g⁻¹ U)`. -/
@[reassoc]
theorem unit_app_hom_app_comp_pullbackToPushforwardOfCompEq_hom_app {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} (hfg : f ≫ g = h) (F : Z.Sheaf A) (U : Opens Z) :
    ((pullbackPushforwardAdjunction A g).unit.app F).hom.app (op U) ≫
        (pullbackToPushforwardOfCompEq hfg F).hom.app (op ((Opens.map g).obj U)) =
      ((pullbackPushforwardAdjunction A h).unit.app F).hom.app (op U) ≫
        ((pullback A h).obj F).presheaf.map
          (eqToHom (congrArg (fun k ↦ op ((Opens.map k).obj U)) hfg.symm)) := by
  -- the unit of `h^* ⊣ h_*` is that of `f^* g^* ⊣ g_* f_*` followed by `pullbackCompIsoOfEq`, up to
  -- the identification `h_* ≅ g_* f_*` of `Functor.sheafPushforwardContinuousComp'`
  have hc := unit_conjugateEquiv ((Opens.map g).sheafAdjunctionContinuous A _ _ |>.comp
    ((Opens.map f).sheafAdjunctionContinuous A _ _)) ((Opens.map h).sheafAdjunctionContinuous A _ _)
    (pullbackCompIsoOfEq A hfg).inv F
  rw [pullbackCompIsoOfEq_eq, Functor.conjugateEquiv_sheafPullbackComp'_inv] at hc
  have hu := (Iso.eq_comp_inv ((Functor.sheafPushforwardContinuousComp'
    ((Opens.mapComp f g).symm ≪≫ Opens.mapIso _ _ hfg) A _ _ _).app _)).2 hc
  rw [Adjunction.comp_unit_app] at hu
  have hφ : (pullbackPushforwardAdjunction A g).unit.app F ≫
      (pushforward A g).map (pullbackToPushforwardOfCompEq hfg F) =
      (pullbackPushforwardAdjunction A h).unit.app F ≫
        (Functor.sheafPushforwardContinuousComp'
          ((Opens.mapComp f g).symm ≪≫ Opens.mapIso _ _ hfg) A _ _ _).inv.app _ := by
    rw [pullbackToPushforwardOfCompEq, Adjunction.homEquiv_unit, pullbackCompIsoOfEq_eq]
    simp only [pullbackPushforwardAdjunction, pushforward, pullback, Functor.map_comp]
    rw [← Category.assoc, hu]
    simp
  -- on sections over `U`, that identification is a restriction, unique as opens form a thin
  -- category
  refine (congrArg (fun φ ↦ φ.hom.app (op U)) hφ).trans (congrArg (_ ≫ ·) ?_)
  simp only [Functor.sheafPushforwardContinuousComp'_inv_app_hom_app]
  exact congrArg _ (Subsingleton.elim _ _)

/-- If `p ≫ g = f`, the specialization map is the canonical map
`TopCat.Sheaf.pullbackToPushforwardOfCompEq` of the commutative triangle. -/
theorem pullbackToPushforwardOfSpecializes_app_of_comp_eq {p : X ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : p ≫ g = f) (F : Z.Sheaf A) :
    (pullbackToPushforwardOfSpecializes A p fun x ↦ specializes_of_eq congr($h.symm x)).app F =
      pullbackToPushforwardOfCompEq h F :=
  pullback_hom_ext g F <| NatTrans.ext <| funext fun U ↦
    (unit_app_hom_app_comp_pullbackToPushforwardOfSpecializes_app_hom_app p _ F U.unop).trans
      (unit_app_hom_app_comp_pullbackToPushforwardOfCompEq_hom_app h F U.unop).symm

/-- `TopCat.Sheaf.pullbackToPushforwardOfCompEq` is natural in the sheaf. -/
@[reassoc]
theorem pullbackToPushforwardOfCompEq_naturality {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (hfg : f ≫ g = h) {F G : Z.Sheaf A} (α : F ⟶ G) :
    (pullback A g).map α ≫ pullbackToPushforwardOfCompEq hfg G =
      pullbackToPushforwardOfCompEq hfg F ≫ (pushforward A f).map ((pullback A h).map α) := by
  rw [← pullbackToPushforwardOfSpecializes_app_of_comp_eq,
    ← pullbackToPushforwardOfSpecializes_app_of_comp_eq]
  exact (pullbackToPushforwardOfSpecializes A f _).naturality α

/-- `TopCat.Sheaf.pullbackToPushforwardOfCompEq` for the identity is the identity. -/
@[simp]
theorem pullbackToPushforwardOfCompEq_id :
    pullbackToPushforwardOfCompEq (Category.id_comp π) F = 𝟙 _ := by
  refine pullback_hom_ext π F (NatTrans.ext (funext fun U ↦ ?_))
  refine (unit_app_hom_app_comp_pullbackToPushforwardOfCompEq_hom_app (Category.id_comp π) F
    U.unop).trans ?_
  -- the restriction along `π⁻¹ U = π⁻¹ U` is the identity, as morphisms of opens are unique
  exact congrArg (_ ≫ ·) (Functor.map_eq_id _ _)

/-- The specialization map of the identity triangle is the identity. -/
@[simp]
theorem pullbackToPushforwardOfSpecializes_id_app {f : X ⟶ Y}
    (h : ∀ x, f x ⤳ f ((𝟙 X : X ⟶ X) x)) (F : Y.Sheaf A) :
    (pullbackToPushforwardOfSpecializes A (𝟙 X) h).app F = 𝟙 _ :=
  (pullbackToPushforwardOfSpecializes_app_of_comp_eq (Category.id_comp f) F).trans
    (pullbackToPushforwardOfCompEq_id f F)

/-- `TopCat.Sheaf.pullbackToPushforwardOfCompEq` is compatible with composition: for
`f₂ ≫ g = h₂` and `f₁ ≫ h₂ = h`, the morphism for `(f₁ ≫ f₂) ≫ g = h` is that for `f₂`, followed
by the direct image along `f₂` of that for `f₁`. -/
theorem pullbackToPushforwardOfCompEq_comp {f₁ : W ⟶ X} {f₂ : X ⟶ Y} {g : Y ⟶ Z} {h₂ : X ⟶ Z}
    {h : W ⟶ Z} (hf₁ : f₁ ≫ h₂ = h) (hf₂ : f₂ ≫ g = h₂) (F : Z.Sheaf A) :
    pullbackToPushforwardOfCompEq (f := f₁ ≫ f₂) (by rw [Category.assoc, hf₂, hf₁]) F =
      pullbackToPushforwardOfCompEq hf₂ F ≫
        (pushforward A f₂).map (pullbackToPushforwardOfCompEq hf₁ F) := by
  rw [← pullbackToPushforwardOfSpecializes_app_of_comp_eq,
    ← pullbackToPushforwardOfSpecializes_app_of_comp_eq,
    ← pullbackToPushforwardOfSpecializes_app_of_comp_eq]
  exact pullbackToPushforwardOfSpecializes_comp_app f₂ f₁ _ _ F

end Pullback

end TopCat.Sheaf

namespace Topology.IsOpenEmbedding

open TopCat

/-- The restriction maps of the restriction of a sheaf along an open embedding are restriction maps
of the original sheaf between the image opens. -/
theorem sheafPullback_obj_obj_map {C : Type u} [Category.{w} C] {X Y : TopCat.{w}} {f : Y ⟶ X}
    (hf : IsOpenEmbedding f) (F : Sheaf C X) {U V : (Opens Y)ᵒᵖ} (i : U ⟶ V) :
    ((hf.sheafPullback C).obj F).obj.map i = F.obj.map (hf.functor.map i.unop).op :=
  rfl

section ToPushforward

variable {C : Type u} [Category.{w} C] {X Y : TopCat.{w}} {f : Y ⟶ X} (hf : IsOpenEmbedding f)

/-- The morphism from a sheaf `F` to the direct image of its restriction along the open embedding
`f`, given over `V` by the restriction map `F(V) ⟶ F(f(f⁻¹ V))`. -/
def toPushforwardSheafPullback (F : Sheaf C X) :
    F ⟶ ((Opens.map f).sheafPushforwardContinuous C (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology Y)).obj ((hf.sheafPullback C).obj F) where
  hom := Functor.whiskerRight (NatTrans.op hf.isOpenMap.adjunction.counit) F.obj

@[simp]
theorem toPushforwardSheafPullback_hom_app (F : Sheaf C X) (V : (Opens X)ᵒᵖ) :
    (hf.toPushforwardSheafPullback F).hom.app V =
      F.obj.map (hf.isOpenMap.adjunction.counit.app V.unop).op :=
  (rfl)

/-- The morphism `toPushforwardSheafPullback` is natural in the sheaf. -/
@[reassoc]
theorem toPushforwardSheafPullback_naturality {F G : Sheaf C X} (α : F ⟶ G) :
    α ≫ hf.toPushforwardSheafPullback G = hf.toPushforwardSheafPullback F ≫
      ((Opens.map f).sheafPushforwardContinuous C _ _).map ((hf.sheafPullback C).map α) := by
  ext V : 3
  exact (α.hom.naturality _).symm

end ToPushforward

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

end

end TopCat.Hom

namespace TopCat.Sheaf

open Limits

variable {A : Type*} [Category.{w} A] {FA : A → A → Type*} {CA : A → Type w}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA] [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]

/-- The inverse image of a zero sheaf, for instance its restriction to any subset including the
empty one, is the constant sheaf with value a zero object. -/
theorem nonempty_pullback_iso_constantSheaf_of_isZero {X Y : TopCat.{w}}
    {F : X.Sheaf A} (hF : IsZero F) (f : Y ⟶ X) {Z : A} (hZ : IsZero Z) :
    Nonempty ((pullback A f).obj F ≅ (constantSheaf (Opens.grothendieckTopology Y) A).obj Z) :=
  ⟨(pullback A f).mapIso (hF.iso (Sheaf.isZero_constantSheaf_obj _ hZ)) ≪≫
    (Opens.map f).sheafPullbackConstantSheafIso A _ _ _⟩

end TopCat.Sheaf
