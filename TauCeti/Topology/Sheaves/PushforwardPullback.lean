/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import TauCeti.Topology.Sheaves.Stalks.Pullback

/-!
# Pullback of sections of inverse image sheaves

Let `F` be a sheaf on `Z` and let `g : Y ⟶ X` be a map of spaces over `Z`, with structure maps
`h : Y ⟶ Z` and `f : X ⟶ Z`. A section of `f⁻¹ F` pulls back along `g` to a section of `h⁻¹ F`.
This is the map of sheaves `f⁻¹ F ⟶ g_* h⁻¹ F` (`TopCat.Sheaf.pullbackToPushforward`). On germs it
is the identity of the stalks of `F` (`TopCat.Sheaf.germ_pullbackToPushforward`).

The direct images to `Z` of these maps make `f ↦ f_* f⁻¹ F` a contravariant functor on the spaces
over `Z` (`TopCat.Sheaf.pushforwardPullback`).

## References

* The Stacks Project, Tag 008C.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace TopCat.Presheaf

universe u

noncomputable section

namespace TopCat.Sheaf

variable (A : Type*) [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]
variable {X Y Z : TopCat.{u}}

/-- For a map `g : Y ⟶ X` of spaces over `Z`, with structure maps `h` and `f`, the map of sheaves
`f⁻¹ F ⟶ g_* h⁻¹ F` that pulls sections back along `g`. It corresponds to the unit
`F ⟶ h_* h⁻¹ F = f_* g_* h⁻¹ F`. -/
def pullbackToPushforward (g : Y ⟶ X) (f : X ⟶ Z) (h : Y ⟶ Z) (w : g ≫ f = h) (F : Z.Sheaf A) :
    (pullback A f).obj F ⟶ (pushforward A g).obj ((pullback A h).obj F) :=
  ((pullbackPushforwardAdjunction A f).homEquiv _ _).symm
    ((pullbackPushforwardAdjunction A h).unit.app F ≫ eqToHom (by subst w; rfl))

/-- The map `f⁻¹ F ⟶ g_* h⁻¹ F` corresponds to the unit of `h` under the adjunction between inverse
and direct images along `f`. -/
theorem unit_app_comp_pushforward_map_pullbackToPushforward (g : Y ⟶ X) (f : X ⟶ Z) (h : Y ⟶ Z)
    (w : g ≫ f = h) (F : Z.Sheaf A) :
    (pullbackPushforwardAdjunction A f).unit.app F ≫
        (pushforward A f).map (pullbackToPushforward A g f h w F) =
      (pullbackPushforwardAdjunction A h).unit.app F ≫ eqToHom (by subst w; rfl) :=
  ((pullbackPushforwardAdjunction A f).homEquiv_unit _ _ _).symm.trans
    (Equiv.apply_symm_apply _ _)

/-- If a section `s` of `f⁻¹ F` has the germ at `g y` that a section `σ` of `F` defines, then the
pullback of `s` along `g` has the germ at `y` that `σ` defines. -/
theorem germ_pullbackToPushforward (g : Y ⟶ X) (f : X ⟶ Z) (h : Y ⟶ Z) (w : g ≫ f = h)
    (F : Z.Sheaf A) {M : Opens X} (s : ToType (((pullback A f).obj F).presheaf.obj (op M))) {y : Y}
    (hy : g y ∈ M) {W : Opens Z} (σ : ToType (F.presheaf.obj (op W))) (hf : f (g y) ∈ W)
    (hh : h y ∈ W)
    (hs : ((pullback A f).obj F).presheaf.germ M (g y) hy s =
      (stalkPullbackIso A f F (g y)).hom (F.presheaf.germ W (f (g y)) hf σ)) :
    ((pullback A h).obj F).presheaf.germ ((Opens.map g).obj M) y hy
        ((pullbackToPushforward A g f h w F).hom.app (op M) s) =
      (stalkPullbackIso A h F y).hom (F.presheaf.germ W (h y) hh σ) := by
  subst w
  -- the map that pullback of sections induces on stalks
  have key (N : Opens X) (hN : g y ∈ N) (t : ToType (((pullback A f).obj F).presheaf.obj (op N))) :
      ((pullback A (g ≫ f)).obj F).presheaf.germ ((Opens.map g).obj N) y hN
          ((pullbackToPushforward A g f (g ≫ f) rfl F).hom.app (op N) t) =
        (((pullback A (g ≫ f)).obj F).presheaf.stalkPushforward A g y)
          ((stalkFunctor A (g y)).map (pullbackToPushforward A g f (g ≫ f) rfl F).hom
            (((pullback A f).obj F).presheaf.germ N (g y) hN t)) := by
    rw [stalkFunctor_map_germ_apply]
    exact ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom
      (stalkPushforward_germ A g ((pullback A (g ≫ f)).obj F).presheaf N y hN) _)).symm
  have hu := ConcreteCategory.congr_hom (congrArg (fun a ↦ a.hom.app (op W))
    ((unit_app_comp_pushforward_map_pullbackToPushforward A g f _ rfl F).trans
      (Category.comp_id _))) σ
  rw [key M hy, hs, ← pullbackPushforwardAdjunction_unit_app_hom_app_germ_apply,
    ← pullbackPushforwardAdjunction_unit_app_hom_app_germ_apply]
  exact (key _ hf _).symm.trans (congrArg _ ((ConcreteCategory.comp_apply _ _ _).symm.trans hu))

/-- Two sections of `f⁻¹ F` have the same germ at `g y` if and only if their pullbacks along `g`
have the same germ at `y`. -/
theorem germ_pullbackToPushforward_eq_iff (g : Y ⟶ X) (f : X ⟶ Z) (h : Y ⟶ Z) (w : g ≫ f = h)
    (F : Z.Sheaf A) {M N : Opens X} (s : ToType (((pullback A f).obj F).presheaf.obj (op M)))
    (t : ToType (((pullback A f).obj F).presheaf.obj (op N))) {y : Y} (hM : g y ∈ M)
    (hN : g y ∈ N) :
    ((pullback A h).obj F).presheaf.germ ((Opens.map g).obj M) y hM
          ((pullbackToPushforward A g f h w F).hom.app (op M) s) =
        ((pullback A h).obj F).presheaf.germ ((Opens.map g).obj N) y hN
          ((pullbackToPushforward A g f h w F).hom.app (op N) t) ↔
      ((pullback A f).obj F).presheaf.germ M (g y) hM s =
        ((pullback A f).obj F).presheaf.germ N (g y) hN t := by
  obtain ⟨V, hV, σ, hσ⟩ := exists_germ_pullback_eq A f F s hM
  obtain ⟨W, hW, τ, hτ⟩ := exists_germ_pullback_eq A f F t hN
  subst w
  rw [germ_pullbackToPushforward A g f _ rfl F s hM σ hV hV hσ,
    germ_pullbackToPushforward A g f _ rfl F t hN τ hW hW hτ, hσ, hτ,
    (ConcreteCategory.injective_of_mono_of_preservesPullback
      (stalkPullbackIso A (g ≫ f) F y).hom).eq_iff,
    (ConcreteCategory.injective_of_mono_of_preservesPullback
      (stalkPullbackIso A f F (g y)).hom).eq_iff]
  rfl

/-- Pullback of sections along a composite: first along `g`, then along `g'`. The statement
compares germs, because the two sections live over opens that are only propositionally equal. -/
theorem germ_pullbackToPushforward_comp {Y' : TopCat.{u}} (g' : Y' ⟶ Y) (g : Y ⟶ X) (k : Y' ⟶ X)
    (hk : g' ≫ g = k) (f : X ⟶ Z) (h : Y ⟶ Z) (h' : Y' ⟶ Z) (w : g ≫ f = h) (w' : g' ≫ h = h')
    (w'' : k ≫ f = h') (F : Z.Sheaf A) {M : Opens X}
    (s : ToType (((pullback A f).obj F).presheaf.obj (op M))) {y : Y'} (hy : g (g' y) ∈ M)
    (hy' : k y ∈ M) :
    ((pullback A h').obj F).presheaf.germ ((Opens.map g').obj ((Opens.map g).obj M)) y hy
        ((pullbackToPushforward A g' h h' w' F).hom.app (op ((Opens.map g).obj M))
          ((pullbackToPushforward A g f h w F).hom.app (op M) s)) =
      ((pullback A h').obj F).presheaf.germ ((Opens.map k).obj M) y hy'
        ((pullbackToPushforward A k f h' w'' F).hom.app (op M) s) := by
  subst hk w w'
  obtain ⟨W, hW, σ, hσ⟩ := exists_germ_pullback_eq A f F s hy
  rw [germ_pullbackToPushforward A (g' ≫ g) f _ w'' F s hy' σ hW hW hσ]
  exact germ_pullbackToPushforward A g' _ _ rfl F _ hy σ hW hW
    (germ_pullbackToPushforward A g f _ rfl F s hy σ hW hW hσ)

/-- For a map `g : Y ⟶ X` of spaces over `Z`, with structure maps `h` and `f`, the map of sheaves
`f_* f⁻¹ F ⟶ h_* h⁻¹ F` on `Z` that pulls sections back along `g`. -/
def pushforwardPullbackMap (g : Y ⟶ X) (f : X ⟶ Z) (h : Y ⟶ Z) (w : g ≫ f = h) (F : Z.Sheaf A) :
    (pushforward A f).obj ((pullback A f).obj F) ⟶ (pushforward A h).obj ((pullback A h).obj F) :=
  (pushforward A f).map (pullbackToPushforward A g f h w F) ≫ eqToHom (by subst w; rfl)

/-- The germs of a section that `TopCat.Sheaf.pushforwardPullbackMap` pulls back are those of
`TopCat.Sheaf.pullbackToPushforward`. -/
theorem germ_pushforwardPullbackMap_app (g : Y ⟶ X) (f : X ⟶ Z) (h : Y ⟶ Z) (w : g ≫ f = h)
    (F : Z.Sheaf A) (V : Opens Z)
    (s : ToType (((pullback A f).obj F).presheaf.obj (op ((Opens.map f).obj V)))) {y : Y}
    (hy : h y ∈ V) (hy' : f (g y) ∈ V) :
    ((pullback A h).obj F).presheaf.germ ((Opens.map h).obj V) y hy
        ((pushforwardPullbackMap A g f h w F).hom.app (op V) s) =
      ((pullback A h).obj F).presheaf.germ ((Opens.map g).obj ((Opens.map f).obj V)) y hy'
        ((pullbackToPushforward A g f h w F).hom.app (op ((Opens.map f).obj V)) s) := by
  subst w
  have h : pushforwardPullbackMap A g f (g ≫ f) rfl F =
      (pushforward A f).map (pullbackToPushforward A g f (g ≫ f) rfl F) := Category.comp_id _
  rw [h]
  -- the components over `V` of the direct image of a map are its components over `f⁻¹ V`, and
  -- `(g ≫ f)⁻¹ V` is `g⁻¹ (f⁻¹ V)`, both by definition of `Opens.map`
  rfl

/-- The contravariant functor `f ↦ f_* f⁻¹ F` from spaces over `Z` to sheaves on `Z`. A map over
`Z` acts by pullback of sections. -/
-- exposed: sections of a value are sections of `f⁻¹ F` only after unfolding
@[expose, simps]
def pushforwardPullback (F : Z.Sheaf A) : (Over Z)ᵒᵖ ⥤ Z.Sheaf A where
  obj T := (pushforward A T.unop.hom).obj ((pullback A T.unop.hom).obj F)
  map {S T} φ := pushforwardPullbackMap A φ.unop.left S.unop.hom T.unop.hom (Over.w φ.unop) F
  map_id S := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun V ↦ ConcreteCategory.hom_ext _ _
      fun s ↦ section_ext ((pullback A S.unop.hom).obj F) _ _ _ fun y hy ↦ ?_))
    obtain ⟨W, hW, σ, hσ⟩ := exists_germ_pullback_eq A S.unop.hom F s hy
    refine (germ_pushforwardPullbackMap_app A (𝟙 S.unop.left) _ _ _ F V.unop s hy hy).trans
      ((germ_pullbackToPushforward A (𝟙 S.unop.left) _ _ _ F s hy σ hW hW hσ).trans
        (hσ.symm.trans ?_))
    exact congrArg _ (ConcreteCategory.id_apply _).symm
  map_comp {S T R} φ ψ := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun V ↦ ConcreteCategory.hom_ext _ _
      fun s ↦ section_ext ((pullback A R.unop.hom).obj F) _ _ _ fun y hy ↦ ?_))
    have hT : T.unop.hom (ψ.unop.left y) ∈ V.unop := by
      rw [← ConcreteCategory.comp_apply, Over.w]; exact hy
    have hS : S.unop.hom (φ.unop.left (ψ.unop.left y)) ∈ V.unop := by
      rw [← ConcreteCategory.comp_apply, Over.w]; exact hT
    obtain ⟨W, hW, σ, hσ⟩ := exists_germ_pullback_eq A S.unop.hom F s hS
    have hWT : T.unop.hom (ψ.unop.left y) ∈ W := by
      rw [← Over.w φ.unop]; exact hW
    have hWR : R.unop.hom y ∈ W := by
      rw [← Over.w ψ.unop]; exact hWT
    refine (germ_pushforwardPullbackMap_app A (ψ.unop.left ≫ φ.unop.left) _ _ _ F V.unop s hy
      hS).trans ((germ_pullbackToPushforward A (ψ.unop.left ≫ φ.unop.left) _ _ _ F s hS σ hW hWR
        hσ).trans ?_)
    refine Eq.trans ?_ (congrArg _ (ConcreteCategory.comp_apply _ _ _).symm)
    refine ((germ_pushforwardPullbackMap_app A ψ.unop.left _ _ _ F V.unop _ hy hT).trans
      (germ_pullbackToPushforward A ψ.unop.left _ _ _ F _ hT σ hWT hWR ?_)).symm
    exact (germ_pushforwardPullbackMap_app A φ.unop.left _ _ _ F V.unop s hT hS).trans
      (germ_pullbackToPushforward A φ.unop.left _ _ _ F s hS σ hW hWT hσ)

end TopCat.Sheaf
