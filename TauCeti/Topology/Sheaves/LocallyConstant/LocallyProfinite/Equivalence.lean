/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.Topology.Sheaves.Cohomology.Instances
public import TauCeti.Topology.Sheaves.LocallyConstant.LocallyProfinite.SheafOfModule
public import TauCeti.Topology.Sheaves.LocallyConstant.Stalks

import TauCeti.Topology.Sheaves.Stalks
import TauCeti.Topology.Spectral.Prespectral

/-!
# Equivalence between sheaves on a locally profinite set and smooth/complete modules

Let `X` be a locally profinite space (i.e., Hausdorff, locally compact, and totally disconnected)
and `Λ` a commutative ring, and write `C(X, Λ) = LocallyConstant X Λ`. This file establishes the
equivalence between sheaves of `Λ`-modules on `X`, complete `C(X, Λ)`-modules, and smooth
`C(X, Λ)`-modules:

* `TopCat.sheafEquivCompleteModules X Λ`: the equivalence `F ↦ Γ(X, F)` and `M ↦ F_M` between
  `X.Sheaf (ModuleCat Λ)` and `TauCeti.completeModules X Λ`.
* `TopCat.sheafEquivSmoothModules X Λ`: the equivalence `F ↦ Γ(X, F)^s` and `M ↦ F_M` between
  `X.Sheaf (ModuleCat Λ)` and `TauCeti.smoothModules (TauCeti.compactOpenIdeal X Λ)`.
* `TopCat.Sheaf.compactOpenColimitIsoSmoothPart F`: `colim_U F(U)` identifies with `Γ(X, F)^s`,
  the smooth module attached to `F`.
* `SheafOfModules.sheafEquivCompleteModules X Λ`,
  `SheafOfModules.sheafEquivSmoothModules X Λ`: the corresponding equivalences for
  `SheafOfModules (TopCat.locallyConstantRingCatSheaf X Λ)`.
* **Constant sheaf and compact case:** `TopCat.locallyConstantRingCatSheaf X Λ` and
  `TopCat.locallyConstantModuleSheaf X Λ` identify with the constant sheaves `Λ_X`
  (`TopCat.locallyConstantRingCatSheafIsoConstantSheaf`,
  `TopCat.constantSheafModuleCatIsoLocallyConstant`). Under `TopCat.sheafEquivSmoothModules`,
  `Λ_X` corresponds to the ideal `LocallyConstant.compactlySupportedIdeal X Λ` of compactly
  supported locally constant functions (`TopCat.smoothPartLocallyConstantEquiv`). When `X` is
  compact, `Γ(X, -)` and `F_(-)` give an equivalence
  `X.Sheaf (ModuleCat Λ) ≌ ModuleCat C(X, Λ)` (`TopCat.sheafEquivModuleCatOfCompactSpace`).

## References

* David Hansen, Tasho Kaletha and Jared Weinstein, *On the Kottwitz conjecture for local shtuka
  spaces*, Forum of Mathematics, Pi 10 (2022), Appendix B.2, Lemmas B.2.4–B.2.5.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

noncomputable section

namespace TopCat

section Equivalences

variable {X : TopCat.{u}} {Λ : Type u} [CommRing Λ] [T2Space X] [TotallyDisconnectedSpace X]

omit [TotallyDisconnectedSpace X] in
private def sheafToSheafOfModuleGlobalSectionsApp (F : X.Sheaf (ModuleCat.{u} Λ))
    (W : Opens X) :
    F.presheaf.obj (op W) →ₗ[Λ]
      (sheafOfModulePresheaf X Λ ((globalSectionsFunctor X Λ).obj F)).obj (op W) where
  toFun x := (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ)
      (M := (globalSectionsFunctor X Λ).obj F) (W := W)).symm
    ⟨fun ⟨U, hU⟩ ↦ (Sheaf.globalSectionsAddEquiv F).symm
        (Sheaf.extendByZeroToTop F U
          (F.presheaf.map (homOfLE (SetLike.coe_subset_coe.mp hU)).op x)),
      fun ⟨U, hU⟩ V hV ↦ by
        dsimp only
        rw [Sheaf.charFn_smul_extendByZeroToTop_of_le F hV,
          ← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
        rfl⟩
  map_add' _ _ := by
    refine (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ)
      (M := (globalSectionsFunctor X Λ).obj F) (W := W)).injective ?_
    ext U hU
    simp only [map_add, AddEquiv.apply_symm_apply]
    rfl
  map_smul' r x := by
    refine (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ)
      (M := (globalSectionsFunctor X Λ).obj F) (W := W)).injective ?_
    ext U hU
    rw [RingHom.id_apply, sheafOfModulePresheafAddEquiv_smul]
    simp only [AddEquiv.apply_symm_apply, Submodule.coe_smul, Pi.smul_apply, map_smul,
      Sheaf.globalSectionsAddEquiv_symm_const_smul]
    rfl

omit [TotallyDisconnectedSpace X] in
private theorem sheafToSheafOfModuleGlobalSectionsApp_apply (F : X.Sheaf (ModuleCat.{u} Λ))
    (W : Opens X) (x : F.presheaf.obj (op W)) (U : CompactOpens X) (hU : (U : Set X) ⊆ W) :
    (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := (globalSectionsFunctor X Λ).obj F)
        (sheafToSheafOfModuleGlobalSectionsApp F W x)).val ⟨U, hU⟩ =
      (Sheaf.globalSectionsAddEquiv F).symm
        (Sheaf.extendByZeroToTop F U
          (F.presheaf.map (homOfLE (SetLike.coe_subset_coe.mp hU)).op x)) :=
  rfl

omit [TotallyDisconnectedSpace X] in
private def sheafToSheafOfModuleGlobalSectionsPreApp (F : X.Sheaf (ModuleCat.{u} Λ))
    (W : (Opens X)ᵒᵖ) :
    F.presheaf.obj W ⟶
      (sheafOfModulePresheaf X Λ ((globalSectionsFunctor X Λ).obj F)).obj W :=
  match W with
  | op W => ModuleCat.ofHom (X := F.presheaf.obj (op W))
      (Y := (sheafOfModulePresheaf X Λ ((globalSectionsFunctor X Λ).obj F)).obj (op W))
      (sheafToSheafOfModuleGlobalSectionsApp F W)

omit [TotallyDisconnectedSpace X] in
private def sheafToSheafOfModuleGlobalSectionsPreHom (F : X.Sheaf (ModuleCat.{u} Λ)) :
    F.presheaf ⟶ sheafOfModulePresheaf X Λ ((globalSectionsFunctor X Λ).obj F) where
  app := sheafToSheafOfModuleGlobalSectionsPreApp F
  naturality {W₁ W₂} i := ConcreteCategory.hom_ext _ _ fun x ↦ by
    cases W₁ with | op W₁ => cases W₂ with | op W₂ =>
    refine (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ)
      (M := (globalSectionsFunctor X Λ).obj F) (W := W₂)).injective ?_
    ext U hU
    have hi : i = i.unop.op := rfl
    have happ : ∀ (W : Opens X) (y : F.presheaf.obj (op W)),
        sheafToSheafOfModuleGlobalSectionsPreApp F (op W) y =
          sheafToSheafOfModuleGlobalSectionsApp F W y :=
      fun _ _ ↦ rfl
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, happ, hi,
      sheafOfModulePresheafAddEquiv_map, happ, sheafToSheafOfModuleGlobalSectionsApp_apply,
      sheafToSheafOfModuleGlobalSectionsApp_apply]
    congr 2
    rw [← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
    rfl

/-- Canonical morphism `F ⟶ F_{Γ(X, F)}` from a sheaf of `Λ`-modules to the sheaf associated to
its global sections. -/
def sheafToSheafOfModuleGlobalSectionsHom (F : X.Sheaf (ModuleCat.{u} Λ)) :
    F ⟶ sheafOfModule X Λ ((globalSectionsFunctor X Λ).obj F) :=
  ⟨sheafToSheafOfModuleGlobalSectionsPreHom F⟩

@[simp]
private theorem sheafToSheafOfModuleGlobalSectionsHom_apply
    (F : X.Sheaf (ModuleCat.{u} Λ)) (W : Opens X) (x : F.presheaf.obj (op W))
    (U : CompactOpens X) (hU : (U : Set X) ⊆ W) :
    (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := (globalSectionsFunctor X Λ).obj F)
        ((sheafToSheafOfModuleGlobalSectionsHom F).hom.app (op W) x)).val ⟨U, hU⟩ =
      (Sheaf.globalSectionsAddEquiv F).symm
        (Sheaf.extendByZeroToTop F U
          (F.presheaf.map (homOfLE (SetLike.coe_subset_coe.mp hU)).op x)) := by
  dsimp only [sheafToSheafOfModuleGlobalSectionsHom, sheafToSheafOfModuleGlobalSectionsPreHom]
  exact sheafToSheafOfModuleGlobalSectionsApp_apply F W x U hU

/-- Natural transformation `id ⟶ Γ(X, -) ⋙ F_{(-)}` giving the unit of
`TopCat.sheafEquivCompleteModules`. -/
def sheafToSheafOfModuleGlobalSectionsNatTrans :
    𝟭 (X.Sheaf (ModuleCat.{u} Λ)) ⟶
      globalSectionsFunctor X Λ ⋙ sheafOfModuleFunctor X Λ where
  app := sheafToSheafOfModuleGlobalSectionsHom
  naturality {F G} φ := by
    dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
      sheafOfModuleFunctor]
    refine ObjectProperty.hom_ext _
      (NatTrans.ext (funext fun W ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_))
    cases W with | op W =>
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply]
    refine (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ)
      (M := (globalSectionsFunctor X Λ).obj G) (W := W)).injective ?_
    ext U hU
    rw [sheafOfModuleMap_app_apply, sheafToSheafOfModuleGlobalSectionsHom_apply,
      sheafToSheafOfModuleGlobalSectionsHom_apply]
    have hnat : G.presheaf.map (homOfLE (SetLike.coe_subset_coe.mp hU)).op (φ.hom.app (op W) x) =
        φ.hom.app (op U.toOpens)
          (F.presheaf.map (homOfLE (SetLike.coe_subset_coe.mp hU)).op x) :=
      (ConcreteCategory.congr_hom
        (φ.hom.naturality (homOfLE (SetLike.coe_subset_coe.mp hU)).op) x).symm
    rw [hnat, Sheaf.extendByZeroToTop_naturality]
    apply (Sheaf.globalSectionsAddEquiv G).injective
    rw [AddEquiv.apply_symm_apply, Sheaf.globalSectionsAddEquiv_map, AddEquiv.apply_symm_apply]

private theorem isIso_sheafToSheafOfModuleGlobalSectionsHom [LocallyCompactSpace X]
    (F : X.Sheaf (ModuleCat.{u} Λ)) :
    IsIso (sheafToSheafOfModuleGlobalSectionsHom F) := by
  refine TopCat.Sheaf.isIso_iff_isIso_basis (B := CompactOpens.toOpens (α := X))
    CompactOpens.isBasis_range_toOpens_of_locallyCompactSpace fun U ↦ ?_
  let e₁ := Sheaf.charFnRangeEquivSections F U
  let e₂ := sheafOfModuleCompactOpenEquiv ((globalSectionsFunctor X Λ).obj F) U
  have hcomp : ∀ x : F.presheaf.obj (op U.toOpens),
      e₂ ((sheafToSheafOfModuleGlobalSectionsHom F).hom.app (op U.toOpens) x) = e₁.symm x := by
    intro x
    apply (RestrictScalars.addEquiv _ _ _).injective
    ext1
    refine (sheafOfModuleCompactOpenEquiv_apply_coe ((globalSectionsFunctor X Λ).obj F) U
      _).trans ?_
    have hid : F.presheaf.map (homOfLE (le_refl U.toOpens)).op x = x := by
      have h : homOfLE (le_refl U.toOpens) = 𝟙 U.toOpens := rfl
      rw [h, op_id, F.presheaf.map_id]
      rfl
    have hval := sheafToSheafOfModuleGlobalSectionsHom_apply F U.toOpens x U Set.Subset.rfl
    rw [hid] at hval
    exact hval.trans (Sheaf.charFnRangeEquivSections_symm_apply_coe F U x).symm
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
  · apply e₁.symm.injective
    rw [← hcomp x, ← hcomp y, h]
  · refine ⟨e₁ (e₂ y), e₂.injective ?_⟩
    rw [hcomp, e₁.symm_apply_apply]

/-- Natural isomorphism `id ≅ Γ(X, -) ⋙ F_{(-)}` giving the unit of
`TopCat.sheafEquivCompleteModules`. -/
def sheafToSheafOfModuleGlobalSectionsNatIso [LocallyCompactSpace X] :
    𝟭 (X.Sheaf (ModuleCat.{u} Λ)) ≅
      globalSectionsFunctor X Λ ⋙ sheafOfModuleFunctor X Λ :=
  NatIso.ofComponents
    (fun F ↦ @asIso _ _ _ _ (sheafToSheafOfModuleGlobalSectionsHom F)
      (isIso_sheafToSheafOfModuleGlobalSectionsHom F))
    (fun φ ↦ sheafToSheafOfModuleGlobalSectionsNatTrans.naturality φ)

@[simp]
private theorem sheafToSheafOfModuleGlobalSectionsNatIso_hom_app [LocallyCompactSpace X]
    (F : X.Sheaf (ModuleCat.{u} Λ)) :
    (sheafToSheafOfModuleGlobalSectionsNatIso (X := X) (Λ := Λ)).hom.app F =
      sheafToSheafOfModuleGlobalSectionsHom F :=
  (rfl)

/-- Naturality of the counit `Γ(X, F_M) ≅ M` for modules whose canonical map `M → M^c` is
bijective. -/
theorem counit_globalSectionsSheafOfModule_naturality
    {M N : ModuleCat.{u} (LocallyConstant X Λ)}
    (hM : Function.Bijective (TauCeti.toCompletePart X Λ M))
    (hN : Function.Bijective (TauCeti.toCompletePart X Λ N)) (f : M ⟶ N) :
    (globalSectionsFunctor X Λ).map (sheafOfModuleMap X Λ f) ≫
      ((globalSectionsSheafOfModuleEquiv N).trans
        (LinearEquiv.ofBijective _ hN).symm).toModuleIso.hom =
      ((globalSectionsSheafOfModuleEquiv M).trans
        (LinearEquiv.ofBijective _ hM).symm).toModuleIso.hom ≫ f := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun s ↦ ?_
  apply (LinearEquiv.ofBijective _ hN).injective
  have hnat : globalSectionsSheafOfModuleEquiv N
        (((globalSectionsFunctor X Λ).map (sheafOfModuleMap X Λ f)).hom s) =
      TauCeti.completePartMap X Λ f.hom (globalSectionsSheafOfModuleEquiv M s) :=
    TauCeti.completePart.ext fun U ↦ by
      have hhom : ((globalSectionsFunctor X Λ).map (sheafOfModuleMap X Λ f)).hom s =
          (globalSectionsFunctor X Λ).map (sheafOfModuleMap X Λ f) s := rfl
      rw [hhom, globalSectionsSheafOfModuleEquiv_apply_coe, TauCeti.completePartMap_apply_coe,
        globalSectionsSheafOfModuleEquiv_apply_coe,
        Sheaf.globalSectionsAddEquiv_map _ _ (sheafOfModuleMap X Λ f) s,
        sheafOfModuleMap_app_apply]
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply]
  rw [LinearEquiv.apply_symm_apply, hnat, LinearEquiv.ofBijective_apply]
  have hcompat := LinearMap.congr_fun
    (TauCeti.completePartMap_comp_toCompletePart f.hom)
    ((LinearEquiv.ofBijective _ hM).symm (globalSectionsSheafOfModuleEquiv M s))
  dsimp only [LinearMap.comp_apply] at hcompat
  have happly : TauCeti.toCompletePart X Λ M
      ((LinearEquiv.ofBijective _ hM).symm (globalSectionsSheafOfModuleEquiv M s)) =
      globalSectionsSheafOfModuleEquiv M s :=
    (LinearEquiv.ofBijective _ hM).apply_symm_apply _
  rw [happly] at hcompat
  exact hcompat

/-- Triangle identity between `sheafToSheafOfModuleGlobalSectionsHom` and the counit
`Γ(X, F_N) ≅ N`. -/
theorem unit_counit_globalSectionsSheafOfModule
    (F : X.Sheaf (ModuleCat.{u} Λ))
    (hF : Function.Bijective
      (TauCeti.toCompletePart X Λ ((globalSectionsFunctor X Λ).obj F))) :
    (globalSectionsFunctor X Λ).map (sheafToSheafOfModuleGlobalSectionsHom F) ≫
      ((globalSectionsSheafOfModuleEquiv ((globalSectionsFunctor X Λ).obj F)).trans
        (LinearEquiv.ofBijective _ hF).symm).toModuleIso.hom =
      𝟙 ((globalSectionsFunctor X Λ).obj F) := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun s ↦ ?_
  apply (LinearEquiv.ofBijective _ hF).injective
  simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.coe_comp, LinearMap.id_coe,
    Function.comp_apply, id_eq, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
    LinearEquiv.coe_coe, LinearEquiv.trans_apply]
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.ofBijective_apply]
  refine TauCeti.completePart.ext fun U ↦ ?_
  rw [globalSectionsSheafOfModuleEquiv_apply_coe, Sheaf.globalSectionsAddEquiv_map]
  rw [sheafToSheafOfModuleGlobalSectionsHom_apply, Sheaf.extendByZeroToTop_map_toOpens,
    AddEquiv.symm_apply_apply, TauCeti.toCompletePart_apply_coe]

variable (X Λ)

/-- On a locally profinite space `X`, global sections `Γ(X, -)` and the sheaf construction
`M ↦ F_M` form an equivalence between sheaves of `Λ`-modules on `X` and complete
`C(X, Λ)`-modules. -/
@[expose]
def sheafEquivCompleteModules [LocallyCompactSpace X] :
    X.Sheaf (ModuleCat.{u} Λ) ≌ (TauCeti.completeModules.{u, u} X Λ).FullSubcategory :=
  CategoryTheory.Equivalence.mk'
    ((TauCeti.completeModules X Λ).lift (globalSectionsFunctor X Λ)
      (Sheaf.completeModules_globalSections (X := X) (Λ := Λ)))
    ((TauCeti.completeModules X Λ).ι ⋙ sheafOfModuleFunctor X Λ)
    (sheafToSheafOfModuleGlobalSectionsNatIso (X := X) (Λ := Λ))
    (NatIso.ofComponents (fun N ↦ ObjectProperty.isoMk _
      ((globalSectionsSheafOfModuleEquiv N.obj).trans
        (LinearEquiv.ofBijective _ N.property).symm).toModuleIso) fun {N N'} f ↦
      ObjectProperty.hom_ext _
        (counit_globalSectionsSheafOfModule_naturality N.property N'.property f.hom))
    fun F ↦ ObjectProperty.hom_ext _ <| by
      dsimp only [Functor.comp_obj, ObjectProperty.lift, ObjectProperty.isoMk,
        NatIso.ofComponents, asIso, sheafToSheafOfModuleGlobalSectionsNatIso,
        sheafToSheafOfModuleGlobalSectionsNatTrans]
      exact unit_counit_globalSectionsSheafOfModule F (Sheaf.completeModules_globalSections F)

/-- On objects, `(sheafEquivCompleteModules X Λ).functor` has underlying `C(X, Λ)`-module
`(globalSectionsFunctor X Λ).obj F`. -/
@[simp]
theorem sheafEquivCompleteModules_functor_obj_obj
    [LocallyCompactSpace X] (F : X.Sheaf (ModuleCat.{u} Λ)) :
    ((sheafEquivCompleteModules X Λ).functor.obj F).obj =
      (globalSectionsFunctor X Λ).obj F :=
  (rfl)

/-- On morphisms, `(sheafEquivCompleteModules X Λ).functor` acts as `globalSectionsFunctor X Λ`. -/
@[simp]
theorem sheafEquivCompleteModules_functor_map_hom [LocallyCompactSpace X]
    {F G : X.Sheaf (ModuleCat.{u} Λ)} (φ : F ⟶ G) :
    ((sheafEquivCompleteModules X Λ).functor.map φ).hom = (globalSectionsFunctor X Λ).map φ :=
  (rfl)

/-- On objects, `(sheafEquivCompleteModules X Λ).inverse` sends a complete module `N` to
`sheafOfModule X Λ N.obj`. -/
@[simp]
theorem sheafEquivCompleteModules_inverse_obj
    [LocallyCompactSpace X]
    (N : (TauCeti.completeModules.{u, u} X Λ).FullSubcategory) :
    (sheafEquivCompleteModules X Λ).inverse.obj N = sheafOfModule X Λ N.obj :=
  (rfl)

/-- On morphisms, `(sheafEquivCompleteModules X Λ).inverse` sends `f` to
`sheafOfModuleMap X Λ f.hom`. -/
@[simp]
theorem sheafEquivCompleteModules_inverse_map [LocallyCompactSpace X]
    {M N : (TauCeti.completeModules.{u, u} X Λ).FullSubcategory} (f : M ⟶ N) :
    (sheafEquivCompleteModules X Λ).inverse.map f = sheafOfModuleMap X Λ f.hom :=
  (rfl)

/-- Evaluating the unit of `sheafEquivCompleteModules` on a section `x` over `W` at a compact open
`U ⊆ W` restricts `x` to `U` and extends by zero to `X`. -/
theorem sheafEquivCompleteModules_unitIso_hom_app_app_apply_coe [LocallyCompactSpace X]
    (F : X.Sheaf (ModuleCat.{u} Λ)) (W : Opens X) (x : F.presheaf.obj (op W))
    (U : CompactOpens X) (hU : (U : Set X) ⊆ W) :
    (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ)
        (M := (globalSectionsFunctor X Λ).obj F)
        (((sheafEquivCompleteModules X Λ).unitIso.hom.app F).hom.app (op W) x)).val ⟨U, hU⟩ =
      (Sheaf.globalSectionsAddEquiv F).symm
        (Sheaf.extendByZeroToTop F U
          (F.presheaf.map (homOfLE (SetLike.coe_subset_coe.mp hU)).op x)) := by
  dsimp only [sheafEquivCompleteModules, sheafToSheafOfModuleGlobalSectionsNatIso,
    sheafToSheafOfModuleGlobalSectionsNatTrans]
  exact sheafToSheafOfModuleGlobalSectionsHom_apply F W x U hU

/-- The counit of `sheafEquivCompleteModules` identifies `Γ(X, F_N)` with `N` via
`globalSectionsSheafOfModuleEquiv` composed with `(TauCeti.toCompletePart)^{-1}`. -/
theorem sheafEquivCompleteModules_counitIso_hom_app_hom [LocallyCompactSpace X]
    (N : (TauCeti.completeModules.{u, u} X Λ).FullSubcategory) :
    ((sheafEquivCompleteModules X Λ).counitIso.hom.app N).hom =
      ((globalSectionsSheafOfModuleEquiv N.obj).trans
        (LinearEquiv.ofBijective _ N.property).symm).toModuleIso.hom :=
  (rfl)

/-- Natural isomorphism `sheafOfModuleFunctor ≅ completePartFunctor ⋙ sheafOfModuleFunctor`. -/
def sheafOfModuleToCompletePartNatIso [LocallyCompactSpace X] :
    sheafOfModuleFunctor X Λ ≅
      TauCeti.completePartFunctor.{u, u} X Λ ⋙ sheafOfModuleFunctor X Λ :=
  NatIso.ofComponents (sheafOfModuleToCompletePartIso X Λ) fun {M N} f ↦ by
    have hL : (sheafOfModuleFunctor X Λ).map f ≫
        (sheafOfModuleToCompletePartIso X Λ N).hom =
        sheafOfModuleMap X Λ (f ≫ ModuleCat.ofHom (TauCeti.toCompletePart X Λ N)) := by
      rw [sheafOfModuleToCompletePartIso_hom]
      exact ((sheafOfModuleFunctor X Λ).map_comp _ _).symm
    have hR : (sheafOfModuleToCompletePartIso X Λ M).hom ≫
        (TauCeti.completePartFunctor.{u, u} X Λ ⋙ sheafOfModuleFunctor X Λ).map f =
        sheafOfModuleMap X Λ (ModuleCat.ofHom (TauCeti.toCompletePart X Λ M) ≫
          (TauCeti.completePartFunctor.{u, u} X Λ).map f) := by
      rw [sheafOfModuleToCompletePartIso_hom]
      exact ((sheafOfModuleFunctor X Λ).map_comp _ _).symm
    refine hL.trans (Eq.trans ?_ hR.symm)
    congr 1
    exact ModuleCat.hom_ext (TauCeti.completePartMap_comp_toCompletePart f.hom).symm

/-- On a locally profinite space `X`, sheaves of `Λ`-modules on `X` are equivalent to smooth
`C(X, Λ)`-modules (`TauCeti.smoothModules (TauCeti.compactOpenIdeal X Λ)`). The forward functor
sends `F` to the smooth part `Γ(X, F)^s` of global sections, and the inverse functor sends a
smooth module `M` to `F_M`. -/
@[expose]
def sheafEquivSmoothModules [LocallyCompactSpace X] :
    X.Sheaf (ModuleCat.{u} Λ) ≌
      (TauCeti.smoothModules.{u} (TauCeti.compactOpenIdeal X Λ)).FullSubcategory :=
  ((sheafEquivCompleteModules X Λ).trans
      (TauCeti.smoothCompleteEquivalence.{u, u} X Λ).symm).changeInverse
    (Functor.isoWhiskerLeft (TauCeti.smoothModules.{u} (TauCeti.compactOpenIdeal X Λ)).ι
      (sheafOfModuleToCompletePartNatIso X Λ).symm)

/-- On objects, `(sheafEquivSmoothModules X Λ).functor` has underlying `C(X, Λ)`-module
`TauCeti.smoothPart (TauCeti.compactOpenIdeal X Λ) ((globalSectionsFunctor X Λ).obj F)`. -/
@[simp]
theorem sheafEquivSmoothModules_functor_obj_obj
    [LocallyCompactSpace X] (F : X.Sheaf (ModuleCat.{u} Λ)) :
    ((sheafEquivSmoothModules X Λ).functor.obj F).obj =
      ModuleCat.of (LocallyConstant X Λ)
        (TauCeti.smoothPart (TauCeti.compactOpenIdeal X Λ) ((globalSectionsFunctor X Λ).obj F)) :=
  (rfl)

/-- On morphisms, `(sheafEquivSmoothModules X Λ).functor` restricts
`(globalSectionsFunctor X Λ).map φ` to the smooth part. -/
@[simp]
theorem sheafEquivSmoothModules_functor_map_hom_hom [LocallyCompactSpace X]
    {F G : X.Sheaf (ModuleCat.{u} Λ)} (φ : F ⟶ G) :
    ((sheafEquivSmoothModules X Λ).functor.map φ).hom.hom =
      ((globalSectionsFunctor X Λ).map φ).hom.restrict fun _ hm ↦
        TauCeti.map_smoothPart_le _ (Submodule.mem_map_of_mem hm) :=
  (rfl)

/-- On objects, `(sheafEquivSmoothModules X Λ).inverse` sends a smooth module `M` to
`sheafOfModule X Λ M.obj`. -/
@[simp]
theorem sheafEquivSmoothModules_inverse_obj
    [LocallyCompactSpace X]
    (M : (TauCeti.smoothModules.{u} (TauCeti.compactOpenIdeal X Λ)).FullSubcategory) :
    (sheafEquivSmoothModules X Λ).inverse.obj M = sheafOfModule X Λ M.obj :=
  (rfl)

/-- On morphisms, `(sheafEquivSmoothModules X Λ).inverse` sends `f` to
`sheafOfModuleMap X Λ f.hom`. -/
@[simp]
theorem sheafEquivSmoothModules_inverse_map [LocallyCompactSpace X]
    {M N : (TauCeti.smoothModules.{u} (TauCeti.compactOpenIdeal X Λ)).FullSubcategory}
    (f : M ⟶ N) :
    (sheafEquivSmoothModules X Λ).inverse.map f = sheafOfModuleMap X Λ f.hom :=
  (rfl)

namespace Sheaf

variable {X Λ}

/-- On a locally profinite space, `colim_U F(U)` (with extension-by-zero transition maps)
identifies `Λ`-linearly with `(TopCat.sheafEquivSmoothModules X Λ).functor.obj F`. -/
def compactOpenColimitIsoSmoothPart [LocallyCompactSpace X] (F : X.Sheaf (ModuleCat.{u} Λ)) :
    colimit (compactOpenExtensionFunctor F) ≅
      (ModuleCat.restrictScalars (algebraMap Λ (LocallyConstant X Λ))).obj
        ((sheafEquivSmoothModules X Λ).functor.obj F).obj :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit (compactOpenExtensionFunctor F))
    (isColimitCompactOpenExtensionCocone F) ≪≫
    eqToIso ((compactOpenExtensionCocone_pt F).trans
      (congrArg (ModuleCat.restrictScalars (algebraMap Λ (LocallyConstant X Λ))).obj
        (sheafEquivSmoothModules_functor_obj_obj X Λ F).symm))

/-- Composing `colimit.ι` with `(compactOpenColimitIsoSmoothPart F).hom` gives the cocone injection
of `compactOpenExtensionCocone F` up to type-equality adjustment. -/
@[simp]
theorem ι_compactOpenColimitIsoSmoothPart_hom [LocallyCompactSpace X]
    (F : X.Sheaf (ModuleCat.{u} Λ)) (U : CompactOpens X) :
    colimit.ι (compactOpenExtensionFunctor F) U ≫ (compactOpenColimitIsoSmoothPart F).hom =
      (compactOpenExtensionCocone F).ι.app U ≫
        (eqToIso ((compactOpenExtensionCocone_pt F).trans
          (congrArg (ModuleCat.restrictScalars (algebraMap Λ (LocallyConstant X Λ))).obj
            (sheafEquivSmoothModules_functor_obj_obj X Λ F).symm))).hom := by
  dsimp only [compactOpenColimitIsoSmoothPart, Iso.trans_hom]
  rw [← Category.assoc]
  exact congrArg (· ≫ _) (IsColimit.comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit (compactOpenExtensionFunctor F))
    (isColimitCompactOpenExtensionCocone F) U)

end Sheaf

end Equivalences

end TopCat

namespace SheafOfModules

open TopCat

variable (X : TopCat.{u}) (Λ : Type u) [CommRing Λ]
  [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]

/-- Sheaves of modules over the locally constant ring sheaf `Λ_X` on a locally profinite space
`X` are equivalent to complete `C(X, Λ)`-modules. -/
@[expose]
def sheafEquivCompleteModules :
    SheafOfModules.{u} (locallyConstantRingCatSheaf X Λ) ≌
      (TauCeti.completeModules.{u, u} X Λ).FullSubcategory :=
  (TopCat.sheafModuleCatEquivLocallyConstant X Λ).symm.trans
    (TopCat.sheafEquivCompleteModules X Λ)

/-- On objects, `(SheafOfModules.sheafEquivCompleteModules X Λ).functor` sends `M` to the
global sections of `M.restrictToConstants`. -/
@[simp]
theorem sheafEquivCompleteModules_functor_obj_obj
    (M : SheafOfModules.{u} (locallyConstantRingCatSheaf X Λ)) :
    ((sheafEquivCompleteModules X Λ).functor.obj M).obj =
      (TopCat.globalSectionsFunctor X Λ).obj
        ((TopCat.sheafModuleCatEquivLocallyConstant X Λ).inverse.obj M) :=
  (rfl)

/-- On morphisms, `(SheafOfModules.sheafEquivCompleteModules X Λ).functor` acts as
`globalSectionsFunctor` composed with `restrictToConstants`. -/
@[simp]
theorem sheafEquivCompleteModules_functor_map_hom
    {M N : SheafOfModules.{u} (locallyConstantRingCatSheaf X Λ)} (f : M ⟶ N) :
    ((sheafEquivCompleteModules X Λ).functor.map f).hom =
      (TopCat.globalSectionsFunctor X Λ).map
        ((TopCat.sheafModuleCatEquivLocallyConstant X Λ).inverse.map f) :=
  (rfl)

/-- On objects, `(SheafOfModules.sheafEquivCompleteModules X Λ).inverse` sends a complete module
`N` to `(TopCat.sheafOfModule X Λ N.obj).toLocallyConstantModule`. -/
@[simp]
theorem sheafEquivCompleteModules_inverse_obj
    (N : (TauCeti.completeModules.{u, u} X Λ).FullSubcategory) :
    (sheafEquivCompleteModules X Λ).inverse.obj N =
      (TopCat.sheafModuleCatEquivLocallyConstant X Λ).functor.obj
        (TopCat.sheafOfModule X Λ N.obj) :=
  (rfl)

/-- On morphisms, `(SheafOfModules.sheafEquivCompleteModules X Λ).inverse` applies
`toLocallyConstantModule` to `sheafOfModuleMap`. -/
@[simp]
theorem sheafEquivCompleteModules_inverse_map
    {M N : (TauCeti.completeModules.{u, u} X Λ).FullSubcategory} (f : M ⟶ N) :
    (sheafEquivCompleteModules X Λ).inverse.map f =
      (TopCat.sheafModuleCatEquivLocallyConstant X Λ).functor.map
        (TopCat.sheafOfModuleMap X Λ f.hom) :=
  (rfl)

/-- Sheaves of modules over the locally constant ring sheaf `Λ_X` on a locally profinite space
`X` are equivalent to smooth `C(X, Λ)`-modules. -/
@[expose]
def sheafEquivSmoothModules :
    SheafOfModules.{u} (locallyConstantRingCatSheaf X Λ) ≌
      (TauCeti.smoothModules.{u} (TauCeti.compactOpenIdeal X Λ)).FullSubcategory :=
  (TopCat.sheafModuleCatEquivLocallyConstant X Λ).symm.trans
    (TopCat.sheafEquivSmoothModules X Λ)

/-- On objects, `(SheafOfModules.sheafEquivSmoothModules X Λ).functor` sends `M` to the smooth
part of global sections of `M.restrictToConstants`. -/
@[simp]
theorem sheafEquivSmoothModules_functor_obj_obj
    (M : SheafOfModules.{u} (locallyConstantRingCatSheaf X Λ)) :
    ((sheafEquivSmoothModules X Λ).functor.obj M).obj =
      ModuleCat.of (LocallyConstant X Λ)
        (TauCeti.smoothPart (TauCeti.compactOpenIdeal X Λ)
          ((TopCat.globalSectionsFunctor X Λ).obj
            ((TopCat.sheafModuleCatEquivLocallyConstant X Λ).inverse.obj M))) :=
  (rfl)

/-- On morphisms, `(SheafOfModules.sheafEquivSmoothModules X Λ).functor` restricts the global
sections map of `restrictToConstants` to the smooth part. -/
@[simp]
theorem sheafEquivSmoothModules_functor_map_hom_hom
    {M N : SheafOfModules.{u} (locallyConstantRingCatSheaf X Λ)} (f : M ⟶ N) :
    ((sheafEquivSmoothModules X Λ).functor.map f).hom.hom =
      ((TopCat.globalSectionsFunctor X Λ).map
        ((TopCat.sheafModuleCatEquivLocallyConstant X Λ).inverse.map f)).hom.restrict fun _ hm ↦
          TauCeti.map_smoothPart_le _ (Submodule.mem_map_of_mem hm) :=
  (rfl)

/-- On objects, `(SheafOfModules.sheafEquivSmoothModules X Λ).inverse` sends a smooth module `M`
to `(TopCat.sheafOfModule X Λ M.obj).toLocallyConstantModule`. -/
@[simp]
theorem sheafEquivSmoothModules_inverse_obj
    (M : (TauCeti.smoothModules.{u} (TauCeti.compactOpenIdeal X Λ)).FullSubcategory) :
    (sheafEquivSmoothModules X Λ).inverse.obj M =
      (TopCat.sheafModuleCatEquivLocallyConstant X Λ).functor.obj
        (TopCat.sheafOfModule X Λ M.obj) :=
  (rfl)

/-- On morphisms, `(SheafOfModules.sheafEquivSmoothModules X Λ).inverse` applies
`toLocallyConstantModule` to `sheafOfModuleMap`. -/
@[simp]
theorem sheafEquivSmoothModules_inverse_map
    {M N : (TauCeti.smoothModules.{u} (TauCeti.compactOpenIdeal X Λ)).FullSubcategory}
    (f : M ⟶ N) :
    (sheafEquivSmoothModules X Λ).inverse.map f =
      (TopCat.sheafModuleCatEquivLocallyConstant X Λ).functor.map
        (TopCat.sheafOfModuleMap X Λ f.hom) :=
  (rfl)

end SheafOfModules

namespace TopCat

section LocallyProfiniteConstantAndCompact

variable (X : TopCat.{u}) (Λ : Type u) [CommRing Λ]

private lemma globalSectionsLocallyConstantEquiv_smul (f : LocallyConstant X Λ)
    (s : (globalSectionsFunctor X Λ).obj (locallyConstantModuleSheaf X Λ)) :
    (locallyConstantTopRingEquiv X Λ).symm
        (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X Λ) (f • s)) =
      f * (locallyConstantTopRingEquiv X Λ).symm
        (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X Λ) s) := by
  let s₀ : LocallyConstant (⊤ : Opens X) Λ :=
    Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X Λ) s
  have hsmul :
      letI := Sheaf.instModuleLocallyConstant (locallyConstantModuleSheaf X Λ) ⊤
      locallyConstantTopRingEquiv X Λ f •
          Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X Λ) s =
        locallyConstantTopRingEquiv X Λ f * s₀ := by
    refine ((Sheaf.eq_smul_iff (locallyConstantModuleSheaf X Λ)
      (locallyConstantTopRingEquiv X Λ f)
      (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X Λ) s)
      (locallyConstantTopRingEquiv X Λ f * s₀)).mpr
      fun V i r hr ↦ LocallyConstant.ext fun y ↦ ?_).symm
    let gL : LocallyConstant V Λ := (locallyConstantModulePresheaf X Λ).map i.op
      (locallyConstantTopRingEquiv X Λ f * s₀)
    let gR : LocallyConstant V Λ := r • (locallyConstantModulePresheaf X Λ).map i.op
      (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X Λ) s)
    have hL : gL y =
        locallyConstantTopRingEquiv X Λ f ⟨y.val, i.le y.property⟩ *
          s₀ ⟨y.val, i.le y.property⟩ :=
      rfl
    have hR : gR y = r * s₀ ⟨y.val, i.le y.property⟩ :=
      smul_eq_mul r _
    exact hL.trans ((congrArg (· * _) (hr y)).trans hR.symm)
  ext x
  rw [Sheaf.globalSectionsAddEquiv_smul, hsmul, map_mul, RingEquiv.symm_apply_apply]

/-- The global sections of `locallyConstantModuleSheaf X Λ` identify `C(X, Λ)`-linearly with
`C(X, Λ)` itself. -/
def globalSectionsLocallyConstantEquiv :
    (globalSectionsFunctor X Λ).obj (locallyConstantModuleSheaf X Λ) ≃ₗ[LocallyConstant X Λ]
      LocallyConstant X Λ where
  toFun s := (locallyConstantTopRingEquiv X Λ).symm
    (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X Λ) s)
  map_add' _ _ := map_add _ _ _
  map_smul' f s := by
    rw [RingHom.id_apply, smul_eq_mul]
    exact globalSectionsLocallyConstantEquiv_smul X Λ f s
  invFun f := (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X Λ)).symm
    (locallyConstantTopRingEquiv X Λ f)
  left_inv s := by
    apply (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X Λ)).injective
    exact (AddEquiv.apply_symm_apply
      (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X Λ)) _).trans
      (RingEquiv.apply_symm_apply (locallyConstantTopRingEquiv X Λ) _)
  right_inv f :=
    (congrArg (locallyConstantTopRingEquiv X Λ).symm
      (AddEquiv.apply_symm_apply
        (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X Λ)) _)).trans
      (RingEquiv.symm_apply_apply (locallyConstantTopRingEquiv X Λ) f)

/-- Evaluating `globalSectionsLocallyConstantEquiv` restricts a global section along
`(locallyConstantTopRingEquiv X Λ).symm`. -/
@[simp]
theorem globalSectionsLocallyConstantEquiv_apply
    (s : (globalSectionsFunctor X Λ).obj (locallyConstantModuleSheaf X Λ)) :
    globalSectionsLocallyConstantEquiv X Λ s =
      (locallyConstantTopRingEquiv X Λ).symm
        (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X Λ) s) :=
  (rfl)

/-- The inverse of `globalSectionsLocallyConstantEquiv` views `f : C(X, Λ)` as a global section
of `locallyConstantModuleSheaf X Λ`. -/
@[simp]
theorem globalSectionsLocallyConstantEquiv_symm_apply (f : LocallyConstant X Λ) :
    (globalSectionsLocallyConstantEquiv X Λ).symm f =
      (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X Λ)).symm
        (locallyConstantTopRingEquiv X Λ f) :=
  (rfl)

/-- Under the equivalence between sheaves on a locally profinite space `X` and smooth
`C(X, Λ)`-modules, the constant sheaf `Λ_X` corresponds to the ideal `C_c(X, Λ)` of compactly
supported locally constant functions. -/
def smoothPartLocallyConstantEquiv [T2Space X] :
    TauCeti.smoothPart (TauCeti.compactOpenIdeal X Λ)
          ((globalSectionsFunctor X Λ).obj (locallyConstantModuleSheaf X Λ)) ≃ₗ[
        LocallyConstant X Λ]
      LocallyConstant.compactlySupportedIdeal X Λ :=
  (Submodule.equivMapOfInjective (globalSectionsLocallyConstantEquiv X Λ).toLinearMap
    (globalSectionsLocallyConstantEquiv X Λ).injective
    (TauCeti.smoothPart (TauCeti.compactOpenIdeal X Λ)
      ((globalSectionsFunctor X Λ).obj (locallyConstantModuleSheaf X Λ)))).trans
    (LinearEquiv.ofEq _ _ (by
      have hmap : (TauCeti.smoothPart (TauCeti.compactOpenIdeal X Λ)
            ((globalSectionsFunctor X Λ).obj (locallyConstantModuleSheaf X Λ))).map
            (globalSectionsLocallyConstantEquiv X Λ).toLinearMap =
          TauCeti.smoothPart (TauCeti.compactOpenIdeal X Λ) (LocallyConstant X Λ) := by
        refine le_antisymm (TauCeti.map_smoothPart_le _) fun m hm ↦ ?_
        refine ⟨(globalSectionsLocallyConstantEquiv X Λ).symm m, ?_,
          (globalSectionsLocallyConstantEquiv X Λ).apply_symm_apply m⟩
        obtain ⟨U, hU⟩ := TauCeti.mem_smoothPart_compactOpenIdeal_iff.1 hm
        refine TauCeti.mem_smoothPart_compactOpenIdeal_iff.2 ⟨U, ?_⟩
        rw [← map_smul, hU]
      rw [hmap, TauCeti.smoothPart_compactOpenIdeal_eq_smul_top, smul_eq_mul, Ideal.mul_top]))

/-- Evaluating `smoothPartLocallyConstantEquiv` applies `globalSectionsLocallyConstantEquiv` to
the underlying global section. -/
@[simp]
theorem smoothPartLocallyConstantEquiv_apply_coe [T2Space X]
    (s : TauCeti.smoothPart (TauCeti.compactOpenIdeal X Λ)
      ((globalSectionsFunctor X Λ).obj (locallyConstantModuleSheaf X Λ))) :
    (smoothPartLocallyConstantEquiv X Λ s : LocallyConstant X Λ) =
      globalSectionsLocallyConstantEquiv X Λ s.val :=
  (rfl)

/-- The inverse of `smoothPartLocallyConstantEquiv` applies
`(globalSectionsLocallyConstantEquiv X Λ).symm` to the underlying compactly supported function. -/
@[simp]
theorem smoothPartLocallyConstantEquiv_symm_apply_coe [T2Space X]
    (f : LocallyConstant.compactlySupportedIdeal X Λ) :
    ((smoothPartLocallyConstantEquiv X Λ).symm f :
        (globalSectionsFunctor X Λ).obj (locallyConstantModuleSheaf X Λ)) =
      (globalSectionsLocallyConstantEquiv X Λ).symm f.val :=
  (globalSectionsLocallyConstantEquiv X Λ).injective (by
    rw [← smoothPartLocallyConstantEquiv_apply_coe, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply])

section CompactSpace

variable [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [CompactSpace X]

/-- On a profinite space `X`, global sections `Γ(X, -)` and `M ↦ F_M` form an equivalence
between sheaves of `Λ`-modules on `X` and all `C(X, Λ)`-modules. -/
@[expose]
def sheafEquivModuleCatOfCompactSpace :
    X.Sheaf (ModuleCat.{u} Λ) ≌ ModuleCat.{u} (LocallyConstant X Λ) :=
  CategoryTheory.Equivalence.mk'
    (globalSectionsFunctor X Λ)
    (sheafOfModuleFunctor X Λ)
    (sheafToSheafOfModuleGlobalSectionsNatIso (X := X) (Λ := Λ))
    (NatIso.ofComponents (fun M ↦ ((globalSectionsSheafOfModuleEquiv M).trans
      (LinearEquiv.ofBijective _ (TauCeti.completeModules_of_compactSpace M)).symm).toModuleIso)
      fun {M N} f ↦ counit_globalSectionsSheafOfModule_naturality
        (TauCeti.completeModules_of_compactSpace M)
        (TauCeti.completeModules_of_compactSpace N) f)
    fun F ↦ by
      dsimp only [sheafToSheafOfModuleGlobalSectionsNatIso,
        sheafToSheafOfModuleGlobalSectionsNatTrans, asIso, NatIso.ofComponents]
      exact unit_counit_globalSectionsSheafOfModule F (TauCeti.completeModules_of_compactSpace _)

/-- On objects, `(sheafEquivModuleCatOfCompactSpace X Λ).functor` is
`globalSectionsFunctor X Λ`. -/
@[simp]
theorem sheafEquivModuleCatOfCompactSpace_functor_obj (F : X.Sheaf (ModuleCat.{u} Λ)) :
    (sheafEquivModuleCatOfCompactSpace X Λ).functor.obj F =
      (globalSectionsFunctor X Λ).obj F :=
  (rfl)

/-- On morphisms, `(sheafEquivModuleCatOfCompactSpace X Λ).functor` is
`globalSectionsFunctor X Λ`. -/
@[simp]
theorem sheafEquivModuleCatOfCompactSpace_functor_map
    {F G : X.Sheaf (ModuleCat.{u} Λ)} (φ : F ⟶ G) :
    (sheafEquivModuleCatOfCompactSpace X Λ).functor.map φ =
      (globalSectionsFunctor X Λ).map φ :=
  (rfl)

/-- On objects, `(sheafEquivModuleCatOfCompactSpace X Λ).inverse` is `sheafOfModule X Λ`. -/
@[simp]
theorem sheafEquivModuleCatOfCompactSpace_inverse_obj
    (M : ModuleCat.{u} (LocallyConstant X Λ)) :
    (sheafEquivModuleCatOfCompactSpace X Λ).inverse.obj M = sheafOfModule X Λ M :=
  (rfl)

/-- On morphisms, `(sheafEquivModuleCatOfCompactSpace X Λ).inverse` is `sheafOfModuleMap X Λ`. -/
@[simp]
theorem sheafEquivModuleCatOfCompactSpace_inverse_map
    {M N : ModuleCat.{u} (LocallyConstant X Λ)} (f : M ⟶ N) :
    (sheafEquivModuleCatOfCompactSpace X Λ).inverse.map f = sheafOfModuleMap X Λ f :=
  (rfl)

end CompactSpace

end LocallyProfiniteConstantAndCompact

end TopCat

namespace SheafOfModules

open TopCat

/-- On a profinite space `X`, sheaves of modules over `Λ_X` are equivalent to
`C(X, Λ)`-modules. -/
@[expose]
def sheafEquivModuleCatOfCompactSpace (X : TopCat.{u}) (Λ : Type u) [CommRing Λ]
    [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [CompactSpace X] :
    SheafOfModules.{u} (locallyConstantRingCatSheaf X Λ) ≌
      ModuleCat.{u} (LocallyConstant X Λ) :=
  (TopCat.sheafModuleCatEquivLocallyConstant X Λ).symm.trans
    (TopCat.sheafEquivModuleCatOfCompactSpace X Λ)

/-- On objects, `(SheafOfModules.sheafEquivModuleCatOfCompactSpace X Λ).functor` takes global
sections of `M.restrictToConstants`. -/
@[simp]
theorem sheafEquivModuleCatOfCompactSpace_functor_obj (X : TopCat.{u}) (Λ : Type u) [CommRing Λ]
    [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [CompactSpace X]
    (M : SheafOfModules.{u} (locallyConstantRingCatSheaf X Λ)) :
    (sheafEquivModuleCatOfCompactSpace X Λ).functor.obj M =
      (TopCat.globalSectionsFunctor X Λ).obj
        ((TopCat.sheafModuleCatEquivLocallyConstant X Λ).inverse.obj M) :=
  (rfl)

/-- On morphisms, `(SheafOfModules.sheafEquivModuleCatOfCompactSpace X Λ).functor` acts via
`globalSectionsFunctor` composed with `restrictToConstants`. -/
@[simp]
theorem sheafEquivModuleCatOfCompactSpace_functor_map (X : TopCat.{u}) (Λ : Type u) [CommRing Λ]
    [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [CompactSpace X]
    {M N : SheafOfModules.{u} (locallyConstantRingCatSheaf X Λ)} (f : M ⟶ N) :
    (sheafEquivModuleCatOfCompactSpace X Λ).functor.map f =
      (TopCat.globalSectionsFunctor X Λ).map
        ((TopCat.sheafModuleCatEquivLocallyConstant X Λ).inverse.map f) :=
  (rfl)

/-- On objects, `(SheafOfModules.sheafEquivModuleCatOfCompactSpace X Λ).inverse` sends `M` to
`(TopCat.sheafOfModule X Λ M).toLocallyConstantModule`. -/
@[simp]
theorem sheafEquivModuleCatOfCompactSpace_inverse_obj (X : TopCat.{u}) (Λ : Type u) [CommRing Λ]
    [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [CompactSpace X]
    (M : ModuleCat.{u} (LocallyConstant X Λ)) :
    (sheafEquivModuleCatOfCompactSpace X Λ).inverse.obj M =
      (TopCat.sheafModuleCatEquivLocallyConstant X Λ).functor.obj
        (TopCat.sheafOfModule X Λ M) :=
  (rfl)

/-- On morphisms, `(SheafOfModules.sheafEquivModuleCatOfCompactSpace X Λ).inverse` applies
`toLocallyConstantModule` to `sheafOfModuleMap`. -/
@[simp]
theorem sheafEquivModuleCatOfCompactSpace_inverse_map (X : TopCat.{u}) (Λ : Type u) [CommRing Λ]
    [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [CompactSpace X]
    {M N : ModuleCat.{u} (LocallyConstant X Λ)} (f : M ⟶ N) :
    (sheafEquivModuleCatOfCompactSpace X Λ).inverse.map f =
      (TopCat.sheafModuleCatEquivLocallyConstant X Λ).functor.map
        (TopCat.sheafOfModuleMap X Λ f) :=
  (rfl)

end SheafOfModules
