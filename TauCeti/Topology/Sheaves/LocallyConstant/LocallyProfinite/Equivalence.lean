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

private def sheafToSheafOfModuleGlobalSectionsHom (F : X.Sheaf (ModuleCat.{u} Λ)) :
    F ⟶ sheafOfModule X Λ ((globalSectionsFunctor X Λ).obj F) :=
  let M := (globalSectionsFunctor X Λ).obj F
  let app (W : Opens X) :
      F.presheaf.obj (op W) →ₗ[Λ] (sheafOfModulePresheaf X Λ M).obj (op W) :=
    { toFun := fun x ↦ (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M) (W := W)).symm
        ⟨fun ⟨U, hU⟩ ↦ (Sheaf.globalSectionsAddEquiv F).symm
            (Sheaf.extendByZeroToTop F U
              (F.presheaf.map (homOfLE (show U.toOpens ≤ W from hU)).op x)),
          fun ⟨U, hU⟩ V hV ↦ by
            dsimp only
            rw [Sheaf.charFn_smul_extendByZeroToTop_of_le F hV,
              ← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
            rfl⟩
      map_add' := fun _ _ ↦ by
        refine (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M) (W := W)).injective ?_
        ext U hU
        simp only [map_add, AddEquiv.apply_symm_apply]
        rfl
      map_smul' := fun r x ↦ by
        refine (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M) (W := W)).injective ?_
        ext U hU
        rw [RingHom.id_apply, sheafOfModulePresheafAddEquiv_smul]
        simp only [AddEquiv.apply_symm_apply, Submodule.coe_smul, Pi.smul_apply, map_smul,
          Sheaf.globalSectionsAddEquiv_symm_const_smul]
        rfl }
  ⟨{ app := fun W ↦ ModuleCat.ofHom (X := F.presheaf.obj W)
        (Y := (sheafOfModule X Λ M).presheaf.obj W) (app W.unop)
     naturality := fun {W₁ W₂} i ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
       cases W₁ with | op W₁ => cases W₂ with | op W₂ =>
       change ((F.presheaf.map i ≫ ModuleCat.ofHom (X := F.presheaf.obj (op W₂))
           (Y := (sheafOfModule X Λ M).presheaf.obj (op W₂)) (app W₂)) x :
           (sheafOfModulePresheaf X Λ M).obj (op W₂)) =
         ((ModuleCat.ofHom (X := F.presheaf.obj (op W₁))
           (Y := (sheafOfModule X Λ M).presheaf.obj (op W₁)) (app W₁) ≫
           (sheafOfModule X Λ M).presheaf.map i) x :
           (sheafOfModulePresheaf X Λ M).obj (op W₂))
       refine (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M) (W := W₂)).injective ?_
       ext U hU
       have hL : (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M) (W := W₂)
           (((F.presheaf.map i ≫ ModuleCat.ofHom (X := F.presheaf.obj (op W₂))
             (Y := (sheafOfModule X Λ M).presheaf.obj (op W₂)) (app W₂)) x) :
             (sheafOfModulePresheaf X Λ M).obj (op W₂))).val ⟨U, hU⟩ =
           (Sheaf.globalSectionsAddEquiv F).symm (Sheaf.extendByZeroToTop F U
             (F.presheaf.map (homOfLE (SetLike.coe_subset_coe.mp hU)).op
               (F.presheaf.map i x))) :=
         rfl
       have hR : (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := M) (W := W₂)
           (((ModuleCat.ofHom (X := F.presheaf.obj (op W₁))
             (Y := (sheafOfModule X Λ M).presheaf.obj (op W₁)) (app W₁) ≫
             (sheafOfModule X Λ M).presheaf.map i) x) :
             (sheafOfModulePresheaf X Λ M).obj (op W₂))).val ⟨U, hU⟩ =
           (Sheaf.globalSectionsAddEquiv F).symm (Sheaf.extendByZeroToTop F U
             (F.presheaf.map (homOfLE ((SetLike.coe_subset_coe.mp hU).trans i.unop.le)).op
               x)) :=
         rfl
       refine hL.trans (Eq.trans ?_ hR.symm)
       congr 2
       rw [← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
       rfl }⟩

@[simp]
private theorem sheafToSheafOfModuleGlobalSectionsHom_apply
    (F : X.Sheaf (ModuleCat.{u} Λ)) (W : Opens X) (x : F.presheaf.obj (op W))
    (U : CompactOpens X) (hU : (U : Set X) ⊆ W) :
    (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ) (M := (globalSectionsFunctor X Λ).obj F)
        ((sheafToSheafOfModuleGlobalSectionsHom F).hom.app (op W) x)).val ⟨U, hU⟩ =
      (Sheaf.globalSectionsAddEquiv F).symm
        (Sheaf.extendByZeroToTop F U
          (F.presheaf.map (homOfLE (SetLike.coe_subset_coe.mp hU)).op x)) :=
  (rfl)

private def sheafToSheafOfModuleGlobalSectionsNatTrans :
    𝟭 (X.Sheaf (ModuleCat.{u} Λ)) ⟶
      globalSectionsFunctor X Λ ⋙ sheafOfModuleFunctor X Λ where
  app := sheafToSheafOfModuleGlobalSectionsHom
  naturality {F G} φ := by
    ext W x
    cases W with | op W =>
    refine (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ)
      (M := (globalSectionsFunctor X Λ).obj G) (W := W)).injective ?_
    ext U hU
    have hL : (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ)
        (M := (globalSectionsFunctor X Λ).obj G) (W := W)
        (((φ ≫ sheafToSheafOfModuleGlobalSectionsHom G).hom.app (op W)) x)).val ⟨U, hU⟩ =
        (Sheaf.globalSectionsAddEquiv G).symm (Sheaf.extendByZeroToTop G U
          (G.presheaf.map (homOfLE (SetLike.coe_subset_coe.mp hU)).op (φ.hom.app (op W) x))) :=
      rfl
    have hR : (sheafOfModulePresheafAddEquiv (X := X) (Λ := Λ)
        (M := (globalSectionsFunctor X Λ).obj G) (W := W)
        (((sheafToSheafOfModuleGlobalSectionsHom F ≫
          sheafOfModuleMap X Λ ((globalSectionsFunctor X Λ).map φ)).hom.app (op W)) x)).val
          ⟨U, hU⟩ =
        (globalSectionsFunctor X Λ).map φ ((Sheaf.globalSectionsAddEquiv F).symm
          (Sheaf.extendByZeroToTop F U
            (F.presheaf.map (homOfLE (SetLike.coe_subset_coe.mp hU)).op x))) := by
      change (sheafOfModulePresheafAddEquiv ((sheafOfModuleMap X Λ
        ((globalSectionsFunctor X Λ).map φ)).hom.app (op W)
          ((sheafToSheafOfModuleGlobalSectionsHom F).hom.app (op W) x))).val ⟨U, hU⟩ = _
      rw [sheafOfModuleMap_app_apply, sheafToSheafOfModuleGlobalSectionsHom_apply]
    refine hL.trans (Eq.trans ?_ hR.symm)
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
  let : PrespectralSpace X := PrespectralSpace.of_locallyCompactSpace_of_zeroDimensionalSpace
  have hbasis : Opens.IsBasis (Set.range (CompactOpens.toOpens (α := X))) := by
    have hset : {U : Opens X | IsCompact (U : Set X)} =
        Set.range (CompactOpens.toOpens (α := X)) :=
      Set.ext fun W ↦ ⟨fun hW ↦ ⟨⟨⟨W, hW⟩, W.isOpen⟩, rfl⟩,
        fun ⟨U, hU⟩ ↦ hU ▸ U.isCompact⟩
    exact hset ▸ PrespectralSpace.isBasis_opens X
  refine TopCat.Sheaf.isIso_iff_isIso_basis (B := CompactOpens.toOpens (α := X)) hbasis
    fun U ↦ ?_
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
      change F.presheaf.map (𝟙 (op U.toOpens)) x = x
      rw [F.presheaf.map_id]
      rfl
    have hval := sheafToSheafOfModuleGlobalSectionsHom_apply F U.toOpens x U Set.Subset.rfl
    rw [hid] at hval
    exact hval.trans (Sheaf.charFnRangeEquivSections_symm_apply_coe F U x).symm
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
  · apply e₁.symm.injective
    rw [← hcomp x, ← hcomp y, h]
  · refine ⟨e₁ (e₂ y), e₂.injective ?_⟩
    rw [hcomp, e₁.symm_apply_apply]

private def sheafToSheafOfModuleGlobalSectionsNatIso [LocallyCompactSpace X] :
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

private theorem counit_globalSectionsSheafOfModule_naturality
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
  have hnat := ConcreteCategory.congr_hom
    ((globalSectionsSheafOfModuleNatIso X Λ).hom.naturality f) s
  simp only [Functor.comp_obj, Functor.comp_map, globalSectionsSheafOfModuleNatIso_hom_app,
    LinearEquiv.toModuleIso_hom] at hnat
  change globalSectionsSheafOfModuleEquiv N
      ((globalSectionsFunctor X Λ).map (sheafOfModuleMap X Λ f) s) =
    TauCeti.completePartMap X Λ f.hom (globalSectionsSheafOfModuleEquiv M s) at hnat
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

private theorem unit_counit_globalSectionsSheafOfModule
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

@[simp]
theorem sheafEquivCompleteModules_functor_obj_obj
    [LocallyCompactSpace X] (F : X.Sheaf (ModuleCat.{u} Λ)) :
    ((sheafEquivCompleteModules X Λ).functor.obj F).obj =
      (globalSectionsFunctor X Λ).obj F :=
  (rfl)

@[simp]
theorem sheafEquivCompleteModules_inverse_obj
    [LocallyCompactSpace X]
    (N : (TauCeti.completeModules.{u, u} X Λ).FullSubcategory) :
    (sheafEquivCompleteModules X Λ).inverse.obj N = sheafOfModule X Λ N.obj :=
  (rfl)

private def sheafOfModuleToCompletePartNatIso [LocallyCompactSpace X] :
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
def sheafEquivSmoothModules [LocallyCompactSpace X] :
    X.Sheaf (ModuleCat.{u} Λ) ≌
      (TauCeti.smoothModules.{u} (TauCeti.compactOpenIdeal X Λ)).FullSubcategory :=
  ((sheafEquivCompleteModules X Λ).trans
      (TauCeti.smoothCompleteEquivalence.{u, u} X Λ).symm).changeInverse
    (Functor.isoWhiskerLeft (TauCeti.smoothModules.{u} (TauCeti.compactOpenIdeal X Λ)).ι
      (sheafOfModuleToCompletePartNatIso X Λ).symm)

@[simp]
theorem sheafEquivSmoothModules_functor_obj_obj
    [LocallyCompactSpace X] (F : X.Sheaf (ModuleCat.{u} Λ)) :
    ((sheafEquivSmoothModules X Λ).functor.obj F).obj =
      ModuleCat.of (LocallyConstant X Λ)
        (TauCeti.smoothPart (TauCeti.compactOpenIdeal X Λ) ((globalSectionsFunctor X Λ).obj F)) :=
  (rfl)

@[simp]
theorem sheafEquivSmoothModules_inverse_obj
    [LocallyCompactSpace X]
    (M : (TauCeti.smoothModules.{u} (TauCeti.compactOpenIdeal X Λ)).FullSubcategory) :
    (sheafEquivSmoothModules X Λ).inverse.obj M = sheafOfModule X Λ M.obj :=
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

@[simp]
theorem iota_compactOpenColimitIsoSmoothPart_hom [LocallyCompactSpace X]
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
def sheafEquivCompleteModules :
    SheafOfModules.{u} (locallyConstantRingCatSheaf X Λ) ≌
      (TauCeti.completeModules.{u, u} X Λ).FullSubcategory :=
  (TopCat.sheafModuleCatEquivLocallyConstant X Λ).symm.trans
    (TopCat.sheafEquivCompleteModules X Λ)

/-- Sheaves of modules over the locally constant ring sheaf `Λ_X` on a locally profinite space
`X` are equivalent to smooth `C(X, Λ)`-modules. -/
def sheafEquivSmoothModules :
    SheafOfModules.{u} (locallyConstantRingCatSheaf X Λ) ≌
      (TauCeti.smoothModules.{u} (TauCeti.compactOpenIdeal X Λ)).FullSubcategory :=
  (TopCat.sheafModuleCatEquivLocallyConstant X Λ).symm.trans
    (TopCat.sheafEquivSmoothModules X Λ)

end SheafOfModules

namespace TopCat

section ConstantSheaf

variable (X : TopCat.{u}) (Λ : Type u) [Ring Λ]

private theorem isIso_const_germ {C : Type*} [Category.{u} C] [HasColimits C] (A : C) (x : X) :
    IsIso (Presheaf.germ ((Functor.const (Opens X)ᵒᵖ).obj A : X.Presheaf C) ⊤ x
      (Opens.mem_top x)) := by
  let P₀ : X.Presheaf C := (Functor.const (Opens X)ᵒᵖ).obj A
  let c : Cocone ((OpenNhds.inclusion x).op ⋙ P₀) :=
    { pt := A
      ι := { app := fun _ ↦ 𝟙 A } }
  let inv : Presheaf.stalk P₀ x ⟶ A := colimit.desc ((OpenNhds.inclusion x).op ⋙ P₀) c
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · exact colimit.ι_desc c (op ⟨⊤, Opens.mem_top x⟩)
  · refine Presheaf.stalk_hom_ext P₀ fun U hxU ↦ ?_
    have h1 : Presheaf.germ P₀ U x hxU ≫ inv = 𝟙 A :=
      colimit.ι_desc c (op ⟨U, hxU⟩)
    have h2 : Presheaf.germ P₀ ⊤ x (Opens.mem_top x) = Presheaf.germ P₀ U x hxU := by
      have h := P₀.germ_res (homOfLE (le_top : U ≤ ⊤)) x hxU
      change 𝟙 A ≫ Presheaf.germ P₀ U x hxU = Presheaf.germ P₀ ⊤ x (Opens.mem_top x) at h
      rw [Category.id_comp] at h
      exact h.symm
    rw [← Category.assoc, h1]
    exact (Category.id_comp _).trans (h2.trans (Category.comp_id _).symm)

private def constToLocallyConstantRingCatPresheaf :
    (Functor.const (Opens X)ᵒᵖ).obj (RingCat.of Λ) ⟶
      locallyConstantRingCatPresheaf X Λ where
  app U := RingCat.ofHom (LocallyConstant.constRingHom : Λ →+* LocallyConstant U.unop Λ)
  naturality _ _ _ := by
    ext
    rfl

/-- The locally constant ring sheaf `locallyConstantRingCatSheaf X Λ` is isomorphic to the
constant sheaf of rings `Λ_X` on `X`. -/
def locallyConstantRingCatSheafIsoConstantSheaf
    [HasWeakSheafify (Opens.grothendieckTopology X) RingCat.{u}] :
    (constantSheaf (Opens.grothendieckTopology X) RingCat.{u}).obj (RingCat.of Λ) ≅
      locallyConstantRingCatSheaf X Λ :=
  let P₀ : X.Presheaf RingCat.{u} := (Functor.const (Opens X)ᵒᵖ).obj (RingCat.of Λ)
  let φ : (constantSheaf (Opens.grothendieckTopology X) RingCat.{u}).obj (RingCat.of Λ) ⟶
      locallyConstantRingCatSheaf X Λ :=
    ⟨sheafifyLift (Opens.grothendieckTopology X) (constToLocallyConstantRingCatPresheaf X Λ)
      (locallyConstantRingCatSheaf X Λ).property⟩
  have hstalk_iso : ∀ x : X, IsIso ((Presheaf.stalkFunctor RingCat.{u} x).map φ.hom) :=
    fun x ↦ by
      have hfac : toSheafify (Opens.grothendieckTopology X) P₀ ≫ φ.hom =
          constToLocallyConstantRingCatPresheaf X Λ :=
        toSheafify_sheafifyLift (Opens.grothendieckTopology X)
          (constToLocallyConstantRingCatPresheaf X Λ) (locallyConstantRingCatSheaf X Λ).property
      have hcomp : P₀.germ ⊤ x (Opens.mem_top x) ≫
          (Presheaf.stalkFunctor RingCat.{u} x).map (constToLocallyConstantRingCatPresheaf X Λ) =
          (locallyConstantRingCatStalkIso (X := X) (R := Λ) x).inv := by
        rw [Presheaf.stalkFunctor_map_germ]
        ext r
        exact (locallyConstantRingCatStalkIso_inv_apply (X := X) (R := Λ) x r).symm
      have hconst : IsIso ((Presheaf.stalkFunctor RingCat.{u} x).map
          (constToLocallyConstantRingCatPresheaf X Λ)) := by
        have hgerm := isIso_const_germ X (RingCat.of Λ) x
        have hiso : IsIso (P₀.germ ⊤ x (Opens.mem_top x) ≫
            (Presheaf.stalkFunctor RingCat.{u} x).map
              (constToLocallyConstantRingCatPresheaf X Λ)) := by
          rw [hcomp]
          exact Iso.isIso_inv _
        exact @IsIso.of_isIso_comp_left _ _ _ _ _ (P₀.germ ⊤ x (Opens.mem_top x)) _ hgerm hiso
      have hstalk := congrArg (Presheaf.stalkFunctor RingCat.{u} x).map hfac
      rw [Functor.map_comp] at hstalk
      have htoSheafify := Presheaf.isIso_stalkFunctor_map_toSheafify x P₀
      have hiso : IsIso ((Presheaf.stalkFunctor RingCat.{u} x).map
            (toSheafify (Opens.grothendieckTopology X) P₀) ≫
          (Presheaf.stalkFunctor RingCat.{u} x).map φ.hom) := by
        rw [hstalk]
        exact hconst
      exact @IsIso.of_isIso_comp_left _ _ _ _ _
        ((Presheaf.stalkFunctor RingCat.{u} x).map
          (toSheafify (Opens.grothendieckTopology X) P₀)) _ htoSheafify hiso
  have : IsIso φ := (Presheaf.isIso_iff_stalkFunctor_map_iso φ).2 hstalk_iso
  asIso φ

/-- The presheaf of `Λ`-modules of locally constant `Λ`-valued functions on `X`. -/
@[expose]
def locallyConstantModulePresheaf : X.Presheaf (ModuleCat.{u} Λ) where
  obj U := ModuleCat.of Λ (LocallyConstant U.unop Λ)
  map i := ModuleCat.ofHom
    (LocallyConstant.comapₗ Λ ⟨Set.inclusion i.unop.le, continuous_inclusion i.unop.le⟩)

@[simp]
theorem locallyConstantModulePresheaf_obj (U : (Opens X)ᵒᵖ) :
    (locallyConstantModulePresheaf X Λ).obj U = ModuleCat.of Λ (LocallyConstant U.unop Λ) :=
  (rfl)

variable {X Λ} in
@[simp]
theorem locallyConstantModulePresheaf_map_apply {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (f : LocallyConstant U.unop Λ) :
    (locallyConstantModulePresheaf X Λ).map i f =
      f.comap ⟨Set.inclusion i.unop.le, continuous_inclusion i.unop.le⟩ :=
  (rfl)

/-- Locally constant `Λ`-valued functions form a sheaf of `Λ`-modules on `X`. -/
theorem isSheaf_locallyConstantModulePresheaf :
    (locallyConstantModulePresheaf X Λ).IsSheaf :=
  (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_comp _ _
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).mpr
    ((CategoryTheory.Presheaf.isSheaf_iff_isSheaf_comp _ _
        (forget₂ RingCat.{u} AddCommGrpCat.{u})).mp
      (isSheaf_locallyConstantRingCatPresheaf X Λ))

/-- The sheaf of `Λ`-modules of locally constant `Λ`-valued functions on `X`. -/
@[expose]
def locallyConstantModuleSheaf : X.Sheaf (ModuleCat.{u} Λ) :=
  ⟨locallyConstantModulePresheaf X Λ, isSheaf_locallyConstantModulePresheaf X Λ⟩

@[simp]
theorem locallyConstantModuleSheaf_presheaf :
    (locallyConstantModuleSheaf X Λ).presheaf = locallyConstantModulePresheaf X Λ :=
  (rfl)

private def locallyConstantModuleStalkCocone (x : X) :
    Cocone ((OpenNhds.inclusion x).op ⋙ locallyConstantModulePresheaf X Λ) where
  pt := ModuleCat.of Λ Λ
  ι :=
    { app := fun U ↦ ModuleCat.ofHom (X := ModuleCat.of Λ (LocallyConstant U.unop.val Λ))
        (Y := ModuleCat.of Λ Λ)
        { toFun := fun f ↦ f ⟨x, U.unop.property⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl }

private def locallyConstantModuleStalkIso (x : X) :
    Presheaf.stalk (locallyConstantModulePresheaf X Λ) x ≅ ModuleCat.of Λ Λ where
  hom := colimit.desc ((OpenNhds.inclusion x).op ⋙ locallyConstantModulePresheaf X Λ)
    (locallyConstantModuleStalkCocone X Λ x)
  inv := ModuleCat.ofHom (X := ModuleCat.of Λ Λ)
      (Y := ModuleCat.of Λ (LocallyConstant (⊤ : Opens X) Λ))
      { toFun := fun r ↦ LocallyConstant.const (⊤ : Opens X) r
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } ≫
    (locallyConstantModulePresheaf X Λ).germ ⊤ x (Opens.mem_top x)
  hom_inv_id := by
    let c := locallyConstantModuleStalkCocone X Λ x
    refine Presheaf.stalk_hom_ext (locallyConstantModulePresheaf X Λ) fun U hxU ↦
      ModuleCat.hom_ext <| LinearMap.ext fun (f : LocallyConstant U Λ) ↦ ?_
    let P : X.Presheaf (ModuleCat.{u} Λ) := locallyConstantModulePresheaf X Λ
    have heval : (colimit.desc ((OpenNhds.inclusion x).op ⋙ P) c)
        (Presheaf.germ P U x hxU f) = f ⟨x, hxU⟩ :=
      ConcreteCategory.congr_hom (colimit.ι_desc c (op ⟨U, hxU⟩)) f
    obtain ⟨V, hV, hxV, hf⟩ := f.isLocallyConstant.exists_open ⟨x, hxU⟩
    let W : Opens X := ⟨Subtype.val '' V, U.isOpen.isOpenMap_subtypeVal _ hV⟩
    have hWU : W ≤ U := by rintro _ ⟨y, -, rfl⟩; exact y.property
    have hxW : x ∈ W := ⟨⟨x, hxU⟩, hxV, rfl⟩
    have he : P.map (homOfLE hWU).op f =
        P.map (homOfLE (le_top : W ≤ ⊤)).op (LocallyConstant.const _ (f ⟨x, hxU⟩)) := by
      apply LocallyConstant.ext
      rintro ⟨y, ⟨z, hz, rfl⟩⟩
      exact hf z hz
    have hgerm : Presheaf.germ P U x hxU f =
        Presheaf.germ P ⊤ x (Opens.mem_top x) (LocallyConstant.const _ (f ⟨x, hxU⟩)) :=
      (Presheaf.germ_res_apply P (homOfLE hWU) x hxW f).symm.trans
        ((congrArg (Presheaf.germ P W x hxW) he).trans
          (Presheaf.germ_res_apply P (homOfLE (le_top : W ≤ ⊤)) x hxW _))
    change Presheaf.germ P ⊤ x (Opens.mem_top x)
        (LocallyConstant.const _ ((colimit.desc _ c) (Presheaf.germ P U x hxU f))) = _
    rw [heval, Category.comp_id]
    exact hgerm.symm
  inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun r ↦
    ConcreteCategory.congr_hom
      (colimit.ι_desc (locallyConstantModuleStalkCocone X Λ x) (op ⟨⊤, Opens.mem_top x⟩))
      (LocallyConstant.const (⊤ : Opens X) r)

private def constToLocallyConstantModulePresheaf :
    (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of Λ Λ) ⟶
      locallyConstantModulePresheaf X Λ where
  app U := ModuleCat.ofHom (X := ModuleCat.of Λ Λ)
    (Y := ModuleCat.of Λ (LocallyConstant U.unop Λ))
    { toFun := fun r ↦ LocallyConstant.const U.unop r
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  naturality _ _ _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

/-- The constant sheaf `(constantSheaf _ (ModuleCat Λ)).obj (ModuleCat.of Λ Λ)` identifies with
`locallyConstantModuleSheaf X Λ`. -/
def constantSheafModuleCatIsoLocallyConstant :
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ) ≅
      locallyConstantModuleSheaf X Λ :=
  let P₀ : X.Presheaf (ModuleCat.{u} Λ) :=
    (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of Λ Λ)
  let φ : (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).obj
        (ModuleCat.of Λ Λ) ⟶ locallyConstantModuleSheaf X Λ :=
    ⟨sheafifyLift (Opens.grothendieckTopology X) (constToLocallyConstantModulePresheaf X Λ)
      (locallyConstantModuleSheaf X Λ).property⟩
  have hstalk_iso : ∀ x : X, IsIso ((Presheaf.stalkFunctor (ModuleCat.{u} Λ) x).map φ.hom) :=
    fun x ↦ by
      have hfac : toSheafify (Opens.grothendieckTopology X) P₀ ≫ φ.hom =
          constToLocallyConstantModulePresheaf X Λ :=
        toSheafify_sheafifyLift (Opens.grothendieckTopology X)
          (constToLocallyConstantModulePresheaf X Λ) (locallyConstantModuleSheaf X Λ).property
      have hcomp : P₀.germ ⊤ x (Opens.mem_top x) ≫
          (Presheaf.stalkFunctor (ModuleCat.{u} Λ) x).map
            (constToLocallyConstantModulePresheaf X Λ) =
          (locallyConstantModuleStalkIso X Λ x).inv := by
        rw [Presheaf.stalkFunctor_map_germ]
        exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
      have hconst : IsIso ((Presheaf.stalkFunctor (ModuleCat.{u} Λ) x).map
          (constToLocallyConstantModulePresheaf X Λ)) := by
        have hgerm := isIso_const_germ X (ModuleCat.of Λ Λ) x
        have hiso : IsIso (P₀.germ ⊤ x (Opens.mem_top x) ≫
            (Presheaf.stalkFunctor (ModuleCat.{u} Λ) x).map
              (constToLocallyConstantModulePresheaf X Λ)) := by
          rw [hcomp]
          exact Iso.isIso_inv _
        exact @IsIso.of_isIso_comp_left _ _ _ _ _ (P₀.germ ⊤ x (Opens.mem_top x)) _ hgerm hiso
      have hstalk := congrArg (Presheaf.stalkFunctor (ModuleCat.{u} Λ) x).map hfac
      rw [Functor.map_comp] at hstalk
      have htoSheafify := Presheaf.isIso_stalkFunctor_map_toSheafify x P₀
      have hiso : IsIso ((Presheaf.stalkFunctor (ModuleCat.{u} Λ) x).map
            (toSheafify (Opens.grothendieckTopology X) P₀) ≫
          (Presheaf.stalkFunctor (ModuleCat.{u} Λ) x).map φ.hom) := by
        rw [hstalk]
        exact hconst
      exact @IsIso.of_isIso_comp_left _ _ _ _ _
        ((Presheaf.stalkFunctor (ModuleCat.{u} Λ) x).map
          (toSheafify (Opens.grothendieckTopology X) P₀)) _ htoSheafify hiso
  have : IsIso φ := (Presheaf.isIso_iff_stalkFunctor_map_iso φ).2 hstalk_iso
  asIso φ

end ConstantSheaf

section LocallyProfiniteConstantAndCompact

variable (X : TopCat.{u}) (Λ : Type u) [CommRing Λ]

/-- The global sections of `locallyConstantModuleSheaf X Λ` identify `C(X, Λ)`-linearly with
`C(X, Λ)` itself. -/
def globalSectionsLocallyConstantEquiv :
    (globalSectionsFunctor X Λ).obj (locallyConstantModuleSheaf X Λ) ≃ₗ[LocallyConstant X Λ]
      LocallyConstant X Λ where
  toFun s := (locallyConstantTopRingEquiv X Λ).symm
    (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X Λ) s)
  map_add' _ _ := map_add _ _ _
  map_smul' f s := by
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
    rw [RingHom.id_apply, smul_eq_mul]
    ext x
    have hs : Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X Λ) (f • s) =
        locallyConstantTopRingEquiv X Λ f * s₀ := by
      rw [Sheaf.globalSectionsAddEquiv_smul]
      exact hsmul
    change (locallyConstantTopRingEquiv X Λ).symm
        (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X Λ) (f • s)) x =
      (f * (locallyConstantTopRingEquiv X Λ).symm s₀) x
    rw [hs, map_mul, RingEquiv.symm_apply_apply]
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

section CompactSpace

variable [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [CompactSpace X]

/-- On a profinite space `X`, global sections `Γ(X, -)` and `M ↦ F_M` form an equivalence
between sheaves of `Λ`-modules on `X` and all `C(X, Λ)`-modules. -/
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

end CompactSpace

end LocallyProfiniteConstantAndCompact

end TopCat

namespace SheafOfModules

open TopCat

/-- On a profinite space `X`, sheaves of modules over `Λ_X` are equivalent to
`C(X, Λ)`-modules. -/
def sheafEquivModuleCatOfCompactSpace (X : TopCat.{u}) (Λ : Type u) [CommRing Λ]
    [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [CompactSpace X] :
    SheafOfModules.{u} (locallyConstantRingCatSheaf X Λ) ≌
      ModuleCat.{u} (LocallyConstant X Λ) :=
  (TopCat.sheafModuleCatEquivLocallyConstant X Λ).symm.trans
    (TopCat.sheafEquivModuleCatOfCompactSpace X Λ)

end SheafOfModules
