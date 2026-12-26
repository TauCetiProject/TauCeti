/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import TauCeti.Topology.Sheaves.Functors
public import TauCeti.Topology.Sheaves.Stalks.Pullback

/-!
# Pullback of sections of inverse image sheaves

Let `F` be a sheaf on `Z` and let `g : Y ⟶ X` be a map of spaces over `Z`, with structure maps
`h : Y ⟶ Z` and `f : X ⟶ Z`. A section of `f⁻¹ F` pulls back along `g` to a section of `h⁻¹ F`.
This is the map of sheaves `f⁻¹ F ⟶ g_* h⁻¹ F` of `TopCat.Sheaf.pullbackToPushforwardOfCompEq`. On
germs it is the identity of the stalks of `F`
(`TopCat.Sheaf.germ_pullbackToPushforwardOfCompEq_hom_app`).

The direct images to `Z` of these maps (`TopCat.Sheaf.pushforwardPullbackMap`) make `f ↦ f_* f⁻¹ F`
a contravariant functor on the spaces over `Z` (`TopCat.Sheaf.pushforwardPullback`). They are
compatible with the units `F ⟶ f_* f⁻¹ F` (`TopCat.Sheaf.unit_app_comp_pushforwardPullbackMap`) and
natural in `F` (`TopCat.Sheaf.pushforwardPullbackMap_naturality`).

## References

* The Stacks Project, Tag 008C.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace TopCat.Presheaf

universe u

noncomputable section

namespace TopCat.Sheaf

variable {A : Type*} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]
variable {X Y Z : TopCat.{u}}

/-- `TopCat.Sheaf.unit_app_hom_app_comp_pullbackToPushforwardOfCompEq_hom_app` for the structure map
`g ≫ f`, where the restriction in that statement is an identity. -/
private theorem unit_app_hom_app_comp_pullbackToPushforwardOfCompEq_rfl_hom_app (g : Y ⟶ X)
    (f : X ⟶ Z) (F : Z.Sheaf A) (U : Opens Z) :
    ((pullbackPushforwardAdjunction A f).unit.app F).hom.app (op U) ≫
        (pullbackToPushforwardOfCompEq (f := g) (g := f) rfl F).hom.app
          (op ((Opens.map f).obj U)) =
      ((pullbackPushforwardAdjunction A (g ≫ f)).unit.app F).hom.app (op U) :=
  (unit_app_hom_app_comp_pullbackToPushforwardOfCompEq_hom_app (f := g) (g := f) rfl F U).trans
    ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))

/-- If a section `s` of `f⁻¹ F` has the germ at `g y` that a section `σ` of `F` defines, then the
pullback of `s` along `g` has the germ at `y` that `σ` defines. -/
theorem germ_pullbackToPushforwardOfCompEq_hom_app {g : Y ⟶ X} {f : X ⟶ Z} {h : Y ⟶ Z}
    (w : g ≫ f = h) (F : Z.Sheaf A) {M : Opens X}
    (s : ToType (((pullback A f).obj F).presheaf.obj (op M))) {y : Y}
    (hy : g y ∈ M) {W : Opens Z} (σ : ToType (F.presheaf.obj (op W))) (hf : f (g y) ∈ W)
    (hh : h y ∈ W)
    (hs : ((pullback A f).obj F).presheaf.germ M (g y) hy s =
      (stalkPullbackIso A f F (g y)).hom (F.presheaf.germ W (f (g y)) hf σ)) :
    ((pullback A h).obj F).presheaf.germ ((Opens.map g).obj M) y hy
        ((pullbackToPushforwardOfCompEq w F).hom.app (op M) s) =
      (stalkPullbackIso A h F y).hom (F.presheaf.germ W (h y) hh σ) := by
  subst w
  -- the map that pullback of sections induces on stalks
  have key (N : Opens X) (hN : g y ∈ N) (t : ToType (((pullback A f).obj F).presheaf.obj (op N))) :
      ((pullback A (g ≫ f)).obj F).presheaf.germ ((Opens.map g).obj N) y hN
          ((pullbackToPushforwardOfCompEq rfl F).hom.app (op N) t) =
        (((pullback A (g ≫ f)).obj F).presheaf.stalkPushforward A g y)
          ((stalkFunctor A (g y)).map (pullbackToPushforwardOfCompEq rfl F).hom
            (((pullback A f).obj F).presheaf.germ N (g y) hN t)) := by
    rw [stalkFunctor_map_germ_apply]
    -- sections of `g_* h⁻¹ F` over `N` are sections of `h⁻¹ F` over `g⁻¹ N` by definition
    exact ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom
      (stalkPushforward_germ A g ((pullback A (g ≫ f)).obj F).presheaf N y hN) _)).symm
  have hu := ConcreteCategory.congr_hom
    (unit_app_hom_app_comp_pullbackToPushforwardOfCompEq_rfl_hom_app g f F W) σ
  rw [key M hy, hs, ← pullbackPushforwardAdjunction_unit_app_hom_app_germ_apply,
    ← pullbackPushforwardAdjunction_unit_app_hom_app_germ_apply]
  -- `(g ≫ f)⁻¹ W` is `g⁻¹ (f⁻¹ W)` by definition of `Opens.map`
  exact (key _ hf _).symm.trans (congrArg _ ((ConcreteCategory.comp_apply _ _ _).symm.trans hu))

/-- Two sections of `f⁻¹ F` have the same germ at `g y` if and only if their pullbacks along `g`
have the same germ at `y`. -/
theorem germ_pullbackToPushforwardOfCompEq_hom_app_eq_iff {g : Y ⟶ X} {f : X ⟶ Z} {h : Y ⟶ Z}
    (w : g ≫ f = h) (F : Z.Sheaf A) {M N : Opens X}
    (s : ToType (((pullback A f).obj F).presheaf.obj (op M)))
    (t : ToType (((pullback A f).obj F).presheaf.obj (op N))) {y : Y} (hM : g y ∈ M)
    (hN : g y ∈ N) :
    ((pullback A h).obj F).presheaf.germ ((Opens.map g).obj M) y hM
          ((pullbackToPushforwardOfCompEq w F).hom.app (op M) s) =
        ((pullback A h).obj F).presheaf.germ ((Opens.map g).obj N) y hN
          ((pullbackToPushforwardOfCompEq w F).hom.app (op N) t) ↔
      ((pullback A f).obj F).presheaf.germ M (g y) hM s =
        ((pullback A f).obj F).presheaf.germ N (g y) hN t := by
  obtain ⟨V, hV, σ, hσ⟩ := exists_germ_pullback_eq A f F s hM
  obtain ⟨W, hW, τ, hτ⟩ := exists_germ_pullback_eq A f F t hN
  subst w
  rw [germ_pullbackToPushforwardOfCompEq_hom_app rfl F s hM σ hV hV hσ,
    germ_pullbackToPushforwardOfCompEq_hom_app rfl F t hN τ hW hW hτ, hσ, hτ,
    (ConcreteCategory.injective_of_mono_of_preservesPullback
      (stalkPullbackIso A (g ≫ f) F y).hom).eq_iff,
    (ConcreteCategory.injective_of_mono_of_preservesPullback
      (stalkPullbackIso A f F (g y)).hom).eq_iff]
  -- `(g ≫ f) y` is `f (g y)` by definition of the composite in `TopCat`, so both sides are the same
  -- equation in the stalk of `F` at this point
  rfl

/-- Pullback of sections along a composite `k = g' ≫ g`: first along `g`, then along `g'`. This is
`TopCat.Sheaf.pullbackToPushforwardOfCompEq_comp` on germs, which compare sections over opens that
are only propositionally equal. -/
theorem germ_pullbackToPushforwardOfCompEq_hom_app_comp {Y' : TopCat.{u}} {g' : Y' ⟶ Y} {g : Y ⟶ X}
    {k : Y' ⟶ X} (hk : g' ≫ g = k) {f : X ⟶ Z} {h : Y ⟶ Z} {h' : Y' ⟶ Z} (w : g ≫ f = h)
    (w' : g' ≫ h = h') (F : Z.Sheaf A) {M : Opens X}
    (s : ToType (((pullback A f).obj F).presheaf.obj (op M))) {y : Y'} (hy : g (g' y) ∈ M)
    (hy' : k y ∈ M) :
    ((pullback A h').obj F).presheaf.germ ((Opens.map g').obj ((Opens.map g).obj M)) y hy
        ((pullbackToPushforwardOfCompEq w' F).hom.app (op ((Opens.map g).obj M))
          ((pullbackToPushforwardOfCompEq w F).hom.app (op M) s)) =
      ((pullback A h').obj F).presheaf.germ ((Opens.map k).obj M) y hy'
        ((pullbackToPushforwardOfCompEq (f := k) (g := f)
          (by rw [← hk, Category.assoc, w, w']) F).hom.app (op M) s) := by
  subst hk
  -- the components of a composite of sheaf morphisms and of a direct image are, by definition, the
  -- composites of the components, so `comp_apply` applies to the component over `M` of
  -- `pullbackToPushforwardOfCompEq_comp`
  have hs := (ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.app (op M))
    (pullbackToPushforwardOfCompEq_comp w' w F)) s).trans (ConcreteCategory.comp_apply
      ((pullbackToPushforwardOfCompEq w F).hom.app (op M))
      ((pullbackToPushforwardOfCompEq w' F).hom.app (op ((Opens.map g).obj M))) s)
  exact (congrArg (((pullback A h').obj F).presheaf.germ _ y hy) hs).symm

/-- For a map `g : Y ⟶ X` of spaces over `Z`, with structure maps `h` and `f`, the map of sheaves
`f_* f⁻¹ F ⟶ h_* h⁻¹ F` on `Z` that pulls sections back along `g`. -/
def pushforwardPullbackMap {g : Y ⟶ X} {f : X ⟶ Z} {h : Y ⟶ Z} (w : g ≫ f = h) (F : Z.Sheaf A) :
    (pushforward A f).obj ((pullback A f).obj F) ⟶ (pushforward A h).obj ((pullback A h).obj F) :=
  (pushforward A f).map (pullbackToPushforwardOfCompEq w F) ≫
    eqToHom (pushforward_obj_of_eq_comp w.symm _).symm

/-- For the structure map `g ≫ f`, the `eqToHom` in `TopCat.Sheaf.pushforwardPullbackMap` is an
identity, because the direct image along `g ≫ f` is the composite of the direct images by
definition. -/
private theorem pushforwardPullbackMap_rfl (g : Y ⟶ X) (f : X ⟶ Z) (F : Z.Sheaf A) :
    pushforwardPullbackMap (g := g) (f := f) rfl F =
      (pushforward A f).map (pullbackToPushforwardOfCompEq (f := g) (g := f) rfl F) :=
  Category.comp_id _

/-- The characterizing property of `TopCat.Sheaf.pushforwardPullbackMap`: it is compatible with the
units `F ⟶ f_* f⁻¹ F` and `F ⟶ h_* h⁻¹ F`. -/
@[reassoc (attr := simp)]
theorem unit_app_comp_pushforwardPullbackMap {g : Y ⟶ X} {f : X ⟶ Z} {h : Y ⟶ Z} (w : g ≫ f = h)
    (F : Z.Sheaf A) :
    (pullbackPushforwardAdjunction A f).unit.app F ≫ pushforwardPullbackMap w F =
      (pullbackPushforwardAdjunction A h).unit.app F := by
  subst w
  rw [pushforwardPullbackMap_rfl]
  -- the components of a composite of sheaf morphisms and of a direct image are, by definition, the
  -- composites of the components
  exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦
    unit_app_hom_app_comp_pullbackToPushforwardOfCompEq_rfl_hom_app g f F U.unop))

/-- `TopCat.Sheaf.pushforwardPullbackMap` is natural in the sheaf. -/
@[reassoc]
theorem pushforwardPullbackMap_naturality {g : Y ⟶ X} {f : X ⟶ Z} {h : Y ⟶ Z} (w : g ≫ f = h)
    {F G : Z.Sheaf A} (α : F ⟶ G) :
    (pushforward A f).map ((pullback A f).map α) ≫ pushforwardPullbackMap w G =
      pushforwardPullbackMap w F ≫ (pushforward A h).map ((pullback A h).map α) := by
  subst w
  rw [pushforwardPullbackMap_rfl, pushforwardPullbackMap_rfl]
  -- the direct image along `g ≫ f` is the composite of the direct images only after unfolding, so
  -- `rw` cannot match the composites
  exact ((pushforward A f).map_comp _ _).symm.trans
    ((congrArg (fun φ ↦ (pushforward A f).map φ)
      (pullbackToPushforwardOfCompEq_naturality rfl α)).trans ((pushforward A f).map_comp _ _))

/-- The germs of a section that `TopCat.Sheaf.pushforwardPullbackMap` pulls back are those of
`TopCat.Sheaf.pullbackToPushforwardOfCompEq`. -/
theorem germ_pushforwardPullbackMap_hom_app {g : Y ⟶ X} {f : X ⟶ Z} {h : Y ⟶ Z} (w : g ≫ f = h)
    (F : Z.Sheaf A) (V : Opens Z)
    (s : ToType (((pullback A f).obj F).presheaf.obj (op ((Opens.map f).obj V)))) {y : Y}
    (hy : h y ∈ V) (hy' : f (g y) ∈ V) :
    ((pullback A h).obj F).presheaf.germ ((Opens.map h).obj V) y hy
        ((pushforwardPullbackMap w F).hom.app (op V) s) =
      ((pullback A h).obj F).presheaf.germ ((Opens.map g).obj ((Opens.map f).obj V)) y hy'
        ((pullbackToPushforwardOfCompEq w F).hom.app (op ((Opens.map f).obj V)) s) := by
  subst w
  rw [pushforwardPullbackMap_rfl]
  -- the components over `V` of the direct image of a map are its components over `f⁻¹ V`, and
  -- `(g ≫ f)⁻¹ V` is `g⁻¹ (f⁻¹ V)`, both by definition of `Opens.map`
  rfl

/-- `TopCat.Sheaf.pushforwardPullbackMap` for the identity is the identity. -/
@[simp]
theorem pushforwardPullbackMap_id (f : X ⟶ Z) (F : Z.Sheaf A) :
    pushforwardPullbackMap (Category.id_comp f) F = 𝟙 _ := by
  rw [pushforwardPullbackMap, pullbackToPushforwardOfCompEq_id]
  -- the direct image along the identity is the identity functor by definition, so that the
  -- `eqToHom` is an identity
  exact (Category.comp_id _).trans ((pushforward A f).map_id _)

/-- `TopCat.Sheaf.pushforwardPullbackMap` is compatible with composition: pullback of sections along
`g' ≫ g` is pullback along `g`, followed by pullback along `g'`. -/
theorem pushforwardPullbackMap_comp {Y' : TopCat.{u}} {g' : Y' ⟶ Y} {g : Y ⟶ X} {f : X ⟶ Z}
    {h : Y ⟶ Z} {h' : Y' ⟶ Z} (w : g ≫ f = h) (w' : g' ≫ h = h') (F : Z.Sheaf A) :
    pushforwardPullbackMap (g := g' ≫ g) (by rw [Category.assoc, w, w']) F =
      pushforwardPullbackMap w F ≫ pushforwardPullbackMap w' F := by
  subst w w'
  -- as in `pushforwardPullbackMap_rfl`, the `eqToHom` for `g' ≫ g` is an identity by definition
  have h : pushforwardPullbackMap (g := g' ≫ g) (f := f) (h := g' ≫ g ≫ f)
      (Category.assoc _ _ _) F = (pushforward A f).map (pullbackToPushforwardOfCompEq
        (f := g' ≫ g) (g := f) (h := g' ≫ g ≫ f) (Category.assoc _ _ _) F) := Category.comp_id _
  rw [h, pushforwardPullbackMap_rfl, pushforwardPullbackMap_rfl]
  -- the direct image along `g ≫ f` is the composite of the direct images by definition
  exact (congrArg (fun φ ↦ (pushforward A f).map φ) (pullbackToPushforwardOfCompEq_comp
    (f₁ := g') (f₂ := g) (g := f) rfl rfl F)).trans ((pushforward A f).map_comp _ _)

/-- The contravariant functor `f ↦ f_* f⁻¹ F` from spaces over `Z` to sheaves on `Z`. A map over
`Z` acts by pullback of sections. -/
-- exposed: sections of a value are sections of `f⁻¹ F` only after unfolding
@[expose, simps]
def pushforwardPullback (F : Z.Sheaf A) : (Over Z)ᵒᵖ ⥤ Z.Sheaf A where
  obj T := (pushforward A T.unop.hom).obj ((pullback A T.unop.hom).obj F)
  map φ := pushforwardPullbackMap (Over.w φ.unop) F
  map_id S := pushforwardPullbackMap_id S.unop.hom F
  map_comp φ ψ := pushforwardPullbackMap_comp (Over.w φ.unop) (Over.w ψ.unop) F

end TopCat.Sheaf
