/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Spectral.Prespectral
public import TauCeti.Algebra.Category.ModuleCat.Smooth.LocallyConstant
public import TauCeti.Topology.Sheaves.LocallyConstant.Basic

import TauCeti.Topology.LocallyConstant.Algebra
import TauCeti.Topology.Sets.CompactOpens
import TauCeti.Topology.Sheaves.Presheaf
import TauCeti.Topology.Spectral.Prespectral

/-!
# Global sections, compact open restriction, and extension by zero on locally profinite sets

Let `X` be a locally profinite space (i.e., Hausdorff, locally compact, and totally disconnected)
and `Λ` a ring. Write `C(X, Λ) = LocallyConstant X Λ`. This file studies the global sections
functor `Γ(X, -)` from sheaves of `Λ`-modules on `X` to `C(X, Λ)`-modules:

* **Limit and completeness:** Using extension by zero from clopen sets (`extendByZeroToTop` in
  `TauCeti.Topology.Sheaves.LocallyConstant.Basic`), when `X` is locally profinite, compact opens
  form a basis of `X`, so `F(X) ≅ lim_U F(U)` (`isLimitCompactOpensCone`) and `F(X)` is a
  complete `C(X, Λ)`-module (`completeModules_globalSections`).
* **Extension by zero colimit:** Between compact opens `U ≤ V` of `X`, extension by zero
  `compactOpenExtendByZero F h : F(U) →ₗ[Λ] F(V)` defines a covariant functor
  `compactOpenExtensionFunctor F : CompactOpens X ⥤ ModuleCat Λ`. When `X` is Hausdorff and `Λ`
  is commutative, its colimit `colim_U F(U)` identifies with the smooth part `F(X)^s` of global
  sections (`isColimitCompactOpenExtensionCocone`).

## References

* David Hansen, Tasho Kaletha and Jared Weinstein, *On the Kottwitz conjecture for local shtuka
  spaces*, Forum of Mathematics, Pi 10 (2022), Appendix B.2, Lemmas B.2.4–B.2.5.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

noncomputable section

namespace TopCat

section CompactOpensFunctor

variable (X : TopCat.{u})

/-- The functor sending a compact open set to the underlying open set. -/
abbrev compactOpensToOpensFunctor : CompactOpens X ⥤ Opens X :=
  Monotone.functor (f := CompactOpens.toOpens) fun _ _ h ↦ h

end CompactOpensFunctor

namespace Sheaf

section Ring

variable {X : TopCat.{u}} {Λ : Type u} [Ring Λ]

variable (F : X.Sheaf (ModuleCat.{u} Λ))

/-! ### Global sections as a limit over compact opens and as a complete module -/

section LocallyProfinite

variable [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]

/-- The cone over compact open sections with apex `F(X)` and restriction maps as projections. -/
def compactOpensCone :
    Cone ((TopCat.compactOpensToOpensFunctor X).op ⋙ F.presheaf) where
  pt := F.presheaf.obj (op ⊤)
  π :=
    { app := fun U ↦ F.presheaf.map (homOfLE (le_top : U.unop.toOpens ≤ ⊤)).op
      naturality := fun {U V} i ↦ by
        dsimp
        rw [Category.id_comp]
        exact (TopCat.Presheaf.map_comp_map_eq F.presheaf _ _ _).symm }

/-- In a locally profinite space, `F(X)` is the limit `lim_U F(U)` over compact opens `U`. -/
def isLimitCompactOpensCone : IsLimit (compactOpensCone F) := by
  have : PrespectralSpace X := PrespectralSpace.of_locallyCompactSpace_of_zeroDimensionalSpace
  have hcover : (⊤ : Opens X) ≤ ⨆ U : CompactOpens X, U.toOpens :=
    CompactOpens.iSup_toOpens_eq_top.ge
  let glue (s : Cone ((TopCat.compactOpensToOpensFunctor X).op ⋙ F.presheaf)) (x : s.pt) :
      {t : F.presheaf.obj (op ⊤) // ∀ U : CompactOpens X,
        F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op t = s.π.app (op U) x} :=
    have hcompat : F.presheaf.IsCompatible (fun U : CompactOpens X ↦ U.toOpens)
        (fun U ↦ s.π.app (op U) x) := fun U V ↦ by
      have h1 := ConcreteCategory.congr_hom
        (s.w ((homOfLE (X := CompactOpens X) (inf_le_left : U ⊓ V ≤ U)).op)) x
      have h2 := ConcreteCategory.congr_hom
        (s.w ((homOfLE (X := CompactOpens X) (inf_le_right : U ⊓ V ≤ V)).op)) x
      dsimp at h1 h2
      exact h1.trans h2.symm
    let hex := F.existsUnique_gluing' (fun U : CompactOpens X ↦ U.toOpens) ⊤
      (fun U : CompactOpens X ↦ homOfLE (le_top : U.toOpens ≤ ⊤)) hcover
      (fun U ↦ s.π.app (op U) x) hcompat
    ⟨hex.exists.choose, hex.exists.choose_spec⟩
  have huniq {t₁ t₂ : F.presheaf.obj (op ⊤)}
      (h : ∀ U : CompactOpens X,
        F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op t₁ =
        F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op t₂) : t₁ = t₂ := by
    refine Presheaf.section_ext F ⊤ t₁ t₂ fun p _ ↦ ?_
    obtain ⟨U, hxU⟩ := Opens.mem_iSup.mp (hcover (Opens.mem_top p))
    have hp := congrArg (F.presheaf.germ U.toOpens p hxU) (h U)
    simpa [Presheaf.germ_res_apply F.presheaf] using hp
  let lift (s : Cone ((TopCat.compactOpensToOpensFunctor X).op ⋙ F.presheaf)) :
      s.pt ⟶ (compactOpensCone F).pt :=
    ModuleCat.ofHom
      { toFun := fun x ↦ (glue s x).val
        map_add' := fun x y ↦ huniq fun U ↦ by
          rw [map_add, (glue s (x + y)).property, (glue s x).property, (glue s y).property, map_add]
        map_smul' := fun r x ↦ huniq fun U ↦ by
          rw [RingHom.id_apply, map_smul, (glue s (r • x)).property, (glue s x).property,
            map_smul] }
  refine IsLimit.mk lift
    (fun s U ↦ by
      ext x
      exact (glue s x).property U.unop)
    (fun s m hm ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      huniq (t₁ := m x) (t₂ := (glue s x).val) fun U ↦ by
        have hx := ConcreteCategory.congr_hom (hm (op U)) x
        rw [ConcreteCategory.comp_apply] at hx
        exact hx.trans ((glue s x).property U).symm)

/-- In a locally profinite space, the global sections of a sheaf of `Λ`-modules form a complete
`C(X, Λ)`-module. -/
theorem completeModules_globalSections {Λ : Type u} [CommRing Λ]
    (F : X.Sheaf (ModuleCat.{u} Λ)) :
    TauCeti.completeModules X Λ ((globalSectionsFunctor X Λ).obj F) := by
  have : PrespectralSpace X := PrespectralSpace.of_locallyCompactSpace_of_zeroDimensionalSpace
  have hcover : (⊤ : Opens X) ≤ ⨆ U : CompactOpens X, U.toOpens :=
    CompactOpens.iSup_toOpens_eq_top.ge
  refine ⟨(injective_iff_map_eq_zero _).2 fun s hs ↦ (globalSectionsAddEquiv F).injective ?_,
      fun y ↦ ?_⟩
  · refine Presheaf.section_ext F ⊤ (globalSectionsAddEquiv F s) 0 fun x _ ↦ ?_
    obtain ⟨U, hxU⟩ := Opens.mem_iSup.mp (hcover (Opens.mem_top x))
    have hU := TauCeti.completePart.ext_iff.1 hs U
    simp only [TauCeti.toCompletePart_apply_coe, ZeroMemClass.coe_zero, Pi.zero_apply] at hU
    rw [CompactOpens.charFn_def] at hU
    have hres : F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
        (globalSectionsAddEquiv F s) = 0 :=
      (map_toOpens_eq_zero_iff F U.toClopens s).2 hU
    have hx := congrArg (F.presheaf.germ U.toOpens x hxU) hres
    simpa [Presheaf.germ_res_apply] using hx
  · have hcompat : F.presheaf.IsCompatible (fun U : CompactOpens X ↦ U.toOpens)
        (fun U ↦ F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
          (globalSectionsAddEquiv F
            ((y : CompactOpens X → (globalSectionsFunctor X Λ).obj F) U))) := fun U V ↦ by
      have hU := (TauCeti.mem_completePart_iff.1 y.property) U V
      have hV := (TauCeti.mem_completePart_iff.1 y.property) V U
      rw [inf_comm] at hV
      rw [CompactOpens.charFn_def] at hU hV
      have h1 := map_toOpens_charFn_smul_of_le F (V := (U ⊓ V).toClopens) (U := V.toClopens)
        (fun _ hx ↦ (inf_le_right : U ⊓ V ≤ V) hx) ((y : CompactOpens X → _) U)
      have h2 := map_toOpens_charFn_smul_of_le F (V := (U ⊓ V).toClopens) (U := U.toClopens)
        (fun _ hx ↦ (inf_le_left : U ⊓ V ≤ U) hx) ((y : CompactOpens X → _) V)
      rw [hU] at h1
      rw [hV] at h2
      dsimp only
      rw [TopCat.Presheaf.map_map_apply F.presheaf _ _ (homOfLE le_top).op,
        TopCat.Presheaf.map_map_apply F.presheaf _ _ (homOfLE le_top).op]
      exact h1.symm.trans h2
    obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' (fun U : CompactOpens X ↦ U.toOpens) ⊤
      (fun U ↦ homOfLE le_top) hcover _ hcompat
    refine ⟨(globalSectionsAddEquiv F).symm s, TauCeti.completePart.ext fun U ↦ ?_⟩
    rw [TauCeti.toCompletePart_apply_coe]
    apply (globalSectionsAddEquiv F).injective
    have hs' : F.presheaf.map (homOfLE (le_top : U.toClopens.toOpens ≤ ⊤)).op s =
        F.presheaf.map (homOfLE (le_top : U.toClopens.toOpens ≤ ⊤)).op
          (globalSectionsAddEquiv F ((y : CompactOpens X → _) U)) := hs U
    rw [CompactOpens.charFn_def, ← extendByZeroToTop_map_toOpens F U.toClopens,
      AddEquiv.apply_symm_apply, hs', extendByZeroToTop_map_toOpens F U.toClopens,
      ← CompactOpens.charFn_def, TauCeti.charFn_smul_apply_self_of_mem_completePart y.property U]

end LocallyProfinite

/-! ### Extension by zero between compact opens and colimit of compact open sections -/

section CompactOpenExtension

/-- Extension by zero between compact open subsets `U ≤ V` of a Hausdorff space: first extend
by zero to `X`, then restrict to `V`. -/
def compactOpenExtendByZero [T2Space X] {U V : CompactOpens X} (_h : U ≤ V) :
    F.presheaf.obj (op U.toOpens) →ₗ[Λ] F.presheaf.obj (op V.toOpens) :=
  (F.presheaf.map (homOfLE (le_top : V.toOpens ≤ ⊤)).op).hom ∘ₗ
    extendByZeroToTop F U.toClopens

theorem compactOpenExtendByZero_apply [T2Space X] {U V : CompactOpens X} (h : U ≤ V)
    (s : F.presheaf.obj (op U.toOpens)) :
    compactOpenExtendByZero F h s =
      F.presheaf.map (homOfLE (le_top : V.toOpens ≤ ⊤)).op (extendByZeroToTop F U.toClopens s) :=
  (rfl)

@[simp]
theorem map_compactOpenExtendByZero [T2Space X] {U V : CompactOpens X} (h : U ≤ V)
    (s : F.presheaf.obj (op U.toOpens)) :
    F.presheaf.map (homOfLE (X := Opens X) h).op (compactOpenExtendByZero F h s) = s := by
  rw [compactOpenExtendByZero_apply,
    TopCat.Presheaf.map_map_apply F.presheaf _ _ (homOfLE (le_top : U.toOpens ≤ ⊤)).op]
  exact map_toOpens_extendByZeroToTop F U.toClopens s

@[simp]
theorem extendByZeroToTop_compactOpenExtendByZero [T2Space X] {U V : CompactOpens X} (h : U ≤ V)
    (s : F.presheaf.obj (op U.toOpens)) :
    extendByZeroToTop F V.toClopens (compactOpenExtendByZero F h s) =
      extendByZeroToTop F U.toClopens s := by
  refine (eq_extendByZeroToTop F (U := V.toClopens) ?_ ?_).symm
  · exact map_toOpens_extendByZeroToTop F U.toClopens s ▸
      (rfl : F.presheaf.map (homOfLE (le_top : V.toOpens ≤ ⊤)).op
        (extendByZeroToTop F U.toClopens s) = compactOpenExtendByZero F h s)
  · have hcompl : V.toClopensᶜ.toOpens ≤ U.toClopensᶜ.toOpens :=
      fun _ hx hmem ↦ hx (h hmem)
    exact (TopCat.Presheaf.map_map_apply F.presheaf
      (homOfLE (le_top : U.toClopensᶜ.toOpens ≤ ⊤)).op (homOfLE hcompl).op
      (homOfLE (le_top : V.toClopensᶜ.toOpens ≤ ⊤)).op
      (extendByZeroToTop F U.toClopens s)).symm.trans
        ((congrArg (F.presheaf.map (homOfLE hcompl).op)
          (map_compl_extendByZeroToTop F U.toClopens s)).trans (map_zero _))

@[simp]
theorem compactOpenExtendByZero_id [T2Space X] (U : CompactOpens X)
    (s : F.presheaf.obj (op U.toOpens)) :
    compactOpenExtendByZero F (le_refl U) s = s :=
  map_toOpens_extendByZeroToTop F U.toClopens s

@[simp]
theorem compactOpenExtendByZero_comp [T2Space X] {U V W : CompactOpens X} (hUV : U ≤ V)
    (hVW : V ≤ W) (s : F.presheaf.obj (op U.toOpens)) :
    compactOpenExtendByZero F hVW (compactOpenExtendByZero F hUV s) =
      compactOpenExtendByZero F (hUV.trans hVW) s := by
  rw [compactOpenExtendByZero_apply, extendByZeroToTop_compactOpenExtendByZero]
  rfl

theorem compactOpenExtendByZero_map_toOpens [T2Space X] {U V : CompactOpens X} (h : U ≤ V)
    (s : (globalSectionsFunctor X Λ).obj F) :
    compactOpenExtendByZero F h
        (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op (globalSectionsAddEquiv F s)) =
      F.presheaf.map (homOfLE (le_top : V.toOpens ≤ ⊤)).op
        (globalSectionsAddEquiv F (U.charFn Λ • s)) := by
  rw [compactOpenExtendByZero_apply, CompactOpens.charFn_def]
  exact congrArg (F.presheaf.map (homOfLE (le_top : V.toOpens ≤ ⊤)).op)
    (extendByZeroToTop_map_toOpens F U.toClopens s)

/-- The covariant functor `U ↦ F(U)` on compact open subsets of `X`, with extension-by-zero
transition maps. -/
@[expose]
def compactOpenExtensionFunctor [T2Space X] : CompactOpens X ⥤ ModuleCat.{u} Λ where
  obj U := F.presheaf.obj (op U.toOpens)
  map {_ _} i := ModuleCat.ofHom (compactOpenExtendByZero F i.le)
  map_id U := ModuleCat.hom_ext <| LinearMap.ext fun s ↦ compactOpenExtendByZero_id F U s
  map_comp {_ _ _} i j := ModuleCat.hom_ext <| LinearMap.ext fun s ↦
    (compactOpenExtendByZero_comp F i.le j.le s).symm

/-- On objects, `compactOpenExtensionFunctor F` evaluates `F` at `U.toOpens`. -/
@[simp]
theorem compactOpenExtensionFunctor_obj [T2Space X] (U : CompactOpens X) :
    (compactOpenExtensionFunctor F).obj U = F.presheaf.obj (op U.toOpens) :=
  (rfl)

/-- On morphisms, `compactOpenExtensionFunctor F` acts by extension by zero. -/
@[simp]
theorem compactOpenExtensionFunctor_map_apply [T2Space X] {U V : CompactOpens X} (i : U ⟶ V)
    (s : F.presheaf.obj (op U.toOpens)) :
    (compactOpenExtensionFunctor F).map i s = compactOpenExtendByZero F i.le s :=
  (rfl)

end CompactOpenExtension

end Ring

section CommRing

variable {X : TopCat.{u}} {Λ : Type u} [CommRing Λ] [T2Space X] (F : X.Sheaf (ModuleCat.{u} Λ))

private abbrev smoothPartRestrictObj (M : ModuleCat.{u} (LocallyConstant X Λ)) :
    ModuleCat.{u} Λ :=
  (ModuleCat.restrictScalars (algebraMap Λ (LocallyConstant X Λ))).obj
    (ModuleCat.of (LocallyConstant X Λ) (TauCeti.smoothPart (TauCeti.compactOpenIdeal X Λ) M))

private def smoothPartRestrictAddEquiv (M : ModuleCat.{u} (LocallyConstant X Λ)) :
    smoothPartRestrictObj M ≃+ TauCeti.smoothPart (TauCeti.compactOpenIdeal X Λ) M :=
  AddEquiv.refl _

omit [T2Space X] in
private lemma smoothPartRestrictAddEquiv_smul (M : ModuleCat.{u} (LocallyConstant X Λ)) (r : Λ)
    (x : smoothPartRestrictObj M) :
    smoothPartRestrictAddEquiv M (r • x) =
      algebraMap Λ (LocallyConstant X Λ) r • smoothPartRestrictAddEquiv M x :=
  (rfl)

omit [T2Space X] in
private lemma smoothPartRestrictAddEquiv_symm_smul (M : ModuleCat.{u} (LocallyConstant X Λ))
    (r : Λ) (x : TauCeti.smoothPart (TauCeti.compactOpenIdeal X Λ) M) :
    (smoothPartRestrictAddEquiv M).symm (algebraMap Λ (LocallyConstant X Λ) r • x) =
      r • (smoothPartRestrictAddEquiv M).symm x :=
  (rfl)

private lemma smoothPart_globalSections_extByZero_mem (U : CompactOpens X)
    (s : F.presheaf.obj (op U.toOpens)) :
    (globalSectionsAddEquiv F).symm (extendByZeroToTop F U.toClopens s) ∈
      TauCeti.smoothPart (TauCeti.compactOpenIdeal X Λ) ((globalSectionsFunctor X Λ).obj F) :=
  TauCeti.mem_smoothPart_compactOpenIdeal_iff.2
    ⟨U, (CompactOpens.charFn_def Λ U).symm ▸ charFn_smul_extendByZeroToTop F U.toClopens s⟩

private def compactOpenExtensionCoconeMap (U : CompactOpens X) :
    (compactOpenExtensionFunctor F).obj U ⟶
      smoothPartRestrictObj ((globalSectionsFunctor X Λ).obj F) :=
  let M := (globalSectionsFunctor X Λ).obj F
  let f : F.presheaf.obj (op U.toOpens) →ₗ[Λ] smoothPartRestrictObj M :=
    { toFun := fun s ↦ (smoothPartRestrictAddEquiv M).symm
        ⟨(globalSectionsAddEquiv F).symm (extendByZeroToTop F U.toClopens s),
          smoothPart_globalSections_extByZero_mem F U s⟩
      map_add' := fun x₁ x₂ ↦ by
        apply (smoothPartRestrictAddEquiv M).injective
        ext1
        exact (congrArg (globalSectionsAddEquiv F).symm
          (map_add (extendByZeroToTop F U.toClopens) x₁ x₂)).trans (map_add _ _ _)
      map_smul' := fun r s ↦ by
        rw [RingHom.id_apply, ← smoothPartRestrictAddEquiv_symm_smul]
        congr 1
        ext1
        refine (congrArg (globalSectionsAddEquiv F).symm
          (map_smul (extendByZeroToTop F U.toClopens) r s)).trans ?_
        rw [globalSectionsAddEquiv_symm_const_smul]
        simp only [Submodule.coe_smul, LocallyConstant.algebraMap_eq_const,
          Algebra.algebraMap_self_apply]
        rfl }
  ModuleCat.ofHom (X := F.presheaf.obj (op U.toOpens)) (Y := smoothPartRestrictObj M) f

@[simp]
private lemma compactOpenExtensionCoconeMap_apply (U : CompactOpens X)
    (s : F.presheaf.obj (op U.toOpens)) :
    smoothPartRestrictAddEquiv ((globalSectionsFunctor X Λ).obj F)
        (compactOpenExtensionCoconeMap F U s) =
      ⟨(globalSectionsAddEquiv F).symm (extendByZeroToTop F U.toClopens s),
        smoothPart_globalSections_extByZero_mem F U s⟩ :=
  (rfl)

/-- The cocone over `compactOpenExtensionFunctor F` with apex the smooth part `F(X)^s` of the
global sections. -/
def compactOpenExtensionCocone :
    Cocone (compactOpenExtensionFunctor F) where
  pt := smoothPartRestrictObj ((globalSectionsFunctor X Λ).obj F)
  ι :=
    { app := compactOpenExtensionCoconeMap F
      naturality := fun {U V} i ↦ ModuleCat.hom_ext <| LinearMap.ext fun
          (s : F.presheaf.obj (op U.toOpens)) ↦ by
        apply (smoothPartRestrictAddEquiv ((globalSectionsFunctor X Λ).obj F)).injective
        ext1
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
        have h1 := congrArg Subtype.val
          (compactOpenExtensionCoconeMap_apply F V (compactOpenExtendByZero F i.le s))
        have h2 := congrArg Subtype.val (compactOpenExtensionCoconeMap_apply F U s)
        exact h1.trans ((congrArg (globalSectionsAddEquiv F).symm
          (extendByZeroToTop_compactOpenExtendByZero F i.le s)).trans h2.symm) }

@[simp]
theorem compactOpenExtensionCocone_pt :
    (compactOpenExtensionCocone F).pt =
      (ModuleCat.restrictScalars (algebraMap Λ (LocallyConstant X Λ))).obj
        (ModuleCat.of (LocallyConstant X Λ)
          (TauCeti.smoothPart (TauCeti.compactOpenIdeal X Λ)
            ((globalSectionsFunctor X Λ).obj F))) :=
  (rfl)

private lemma compactOpenExtension_descOn_eq (s : Cocone (compactOpenExtensionFunctor F))
    {U V : CompactOpens X} {x : TauCeti.smoothPart (TauCeti.compactOpenIdeal X Λ)
      ((globalSectionsFunctor X Λ).obj F)}
    (hxU : U.charFn Λ • x.val = x.val) (hxV : V.charFn Λ • x.val = x.val) :
    s.ι.app U (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
        (globalSectionsAddEquiv F x.val)) =
      s.ι.app V (F.presheaf.map (homOfLE (le_top : V.toOpens ≤ ⊤)).op
        (globalSectionsAddEquiv F x.val)) := by
  have hle {A B : CompactOpens X} (h : A ≤ B) (hA : A.charFn Λ • x.val = x.val) :
      s.ι.app A (F.presheaf.map (homOfLE (le_top : A.toOpens ≤ ⊤)).op
          (globalSectionsAddEquiv F x.val)) =
        s.ι.app B (F.presheaf.map (homOfLE (le_top : B.toOpens ≤ ⊤)).op
          (globalSectionsAddEquiv F x.val)) := by
    have hnat : s.ι.app B (compactOpenExtendByZero F h
          (F.presheaf.map (homOfLE (le_top : A.toOpens ≤ ⊤)).op
            (globalSectionsAddEquiv F x.val))) =
        s.ι.app A (F.presheaf.map (homOfLE (le_top : A.toOpens ≤ ⊤)).op
          (globalSectionsAddEquiv F x.val)) :=
      ConcreteCategory.congr_hom (s.w (homOfLE (X := CompactOpens X) h))
        (F.presheaf.map (homOfLE (le_top : A.toOpens ≤ ⊤)).op (globalSectionsAddEquiv F x.val))
    rw [compactOpenExtendByZero_map_toOpens, hA] at hnat
    exact hnat.symm
  exact (hle le_sup_left hxU).trans (hle le_sup_right hxV).symm

private def compactOpenExtensionCoconeDesc (s : Cocone (compactOpenExtensionFunctor F)) :
    smoothPartRestrictObj ((globalSectionsFunctor X Λ).obj F) ⟶ s.pt :=
  let M := (globalSectionsFunctor X Λ).obj F
  let hsupp := fun x : smoothPartRestrictObj M ↦
    TauCeti.mem_smoothPart_compactOpenIdeal_iff.1 (smoothPartRestrictAddEquiv M x).property
  ModuleCat.ofHom (X := smoothPartRestrictObj M) (Y := s.pt)
    { toFun := fun x ↦
        let U := (hsupp x).choose
        s.ι.app U (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
          (globalSectionsAddEquiv F (smoothPartRestrictAddEquiv M x).val))
      map_add' := fun x y ↦ by
        dsimp only
        let U := (hsupp x).choose
        let V := (hsupp y).choose
        have hx : (U ⊔ V).charFn Λ • (smoothPartRestrictAddEquiv M x).val =
            (smoothPartRestrictAddEquiv M x).val := by
          rw [← (hsupp x).choose_spec, ← mul_smul,
            CompactOpens.charFn_mul_charFn_of_ge Λ le_sup_left, (hsupp x).choose_spec]
        have hy : (U ⊔ V).charFn Λ • (smoothPartRestrictAddEquiv M y).val =
            (smoothPartRestrictAddEquiv M y).val := by
          rw [← (hsupp y).choose_spec, ← mul_smul,
            CompactOpens.charFn_mul_charFn_of_ge Λ le_sup_right, (hsupp y).choose_spec]
        have hxy : (U ⊔ V).charFn Λ • (smoothPartRestrictAddEquiv M (x + y)).val =
            (smoothPartRestrictAddEquiv M (x + y)).val := by
          simp only [map_add, Submodule.coe_add, smul_add, hx, hy]
        rw [compactOpenExtension_descOn_eq F s (hsupp (x + y)).choose_spec hxy,
          compactOpenExtension_descOn_eq F s (hsupp x).choose_spec hx,
          compactOpenExtension_descOn_eq F s (hsupp y).choose_spec hy]
        simp only [map_add, Submodule.coe_add]
        exact map_add _ _ _
      map_smul' := fun r x ↦ by
        dsimp only
        let U := (hsupp x).choose
        have hsmul : (smoothPartRestrictAddEquiv M (r • x)).val =
            LocallyConstant.const X r • (smoothPartRestrictAddEquiv M x).val := by
          rw [smoothPartRestrictAddEquiv_smul, Submodule.coe_smul,
            LocallyConstant.algebraMap_eq_const, Algebra.algebraMap_self_apply]
        have hrx : U.charFn Λ • (smoothPartRestrictAddEquiv M (r • x)).val =
            (smoothPartRestrictAddEquiv M (r • x)).val := by
          rw [hsmul, ← mul_smul, mul_comm, mul_smul, (hsupp x).choose_spec]
        have hmap : F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
              (globalSectionsAddEquiv F (smoothPartRestrictAddEquiv M (r • x)).val) =
            r • F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
              (globalSectionsAddEquiv F (smoothPartRestrictAddEquiv M x).val) := by
          rw [hsmul, globalSectionsAddEquiv_smul, locallyConstantTopRingEquiv_const,
            const_smul, map_smul]
        refine (compactOpenExtension_descOn_eq F s (hsupp (r • x)).choose_spec hrx).trans ?_
        rw [RingHom.id_apply]
        exact (congrArg (s.ι.app U) hmap).trans (map_smul (s.ι.app U).hom r _) }

private lemma compactOpenExtensionCoconeDesc_apply (s : Cocone (compactOpenExtensionFunctor F))
    (x : smoothPartRestrictObj ((globalSectionsFunctor X Λ).obj F)) :
    compactOpenExtensionCoconeDesc F s x =
      let hsupp := TauCeti.mem_smoothPart_compactOpenIdeal_iff.1
        (smoothPartRestrictAddEquiv ((globalSectionsFunctor X Λ).obj F) x).property
      s.ι.app hsupp.choose
        (F.presheaf.map (homOfLE (le_top : hsupp.choose.toOpens ≤ ⊤)).op
          (globalSectionsAddEquiv F
            (smoothPartRestrictAddEquiv ((globalSectionsFunctor X Λ).obj F) x).val)) :=
  (rfl)

private lemma eq_compactOpenExtensionCocone_ι_app
    (x : smoothPartRestrictObj ((globalSectionsFunctor X Λ).obj F)) {U : CompactOpens X}
    (hx : U.charFn Λ • (smoothPartRestrictAddEquiv ((globalSectionsFunctor X Λ).obj F) x).val =
      (smoothPartRestrictAddEquiv ((globalSectionsFunctor X Λ).obj F) x).val) :
    x = (compactOpenExtensionCocone F).ι.app U
      (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
        (globalSectionsAddEquiv F
          (smoothPartRestrictAddEquiv ((globalSectionsFunctor X Λ).obj F) x).val)) := by
  apply (smoothPartRestrictAddEquiv ((globalSectionsFunctor X Λ).obj F)).injective
  ext1
  have h1 := congrArg Subtype.val (compactOpenExtensionCoconeMap_apply F U
    (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
      (globalSectionsAddEquiv F
        (smoothPartRestrictAddEquiv ((globalSectionsFunctor X Λ).obj F) x).val)))
  refine Eq.trans ?_ h1.symm
  apply (globalSectionsAddEquiv F).injective
  refine (congrArg (globalSectionsAddEquiv F) hx.symm).trans ?_
  rw [CompactOpens.charFn_def]
  exact (extendByZeroToTop_map_toOpens F U.toClopens _).symm

/-- The colimit `colim_U F(U)` of compactly supported sections over compact open sets identifies
with the smooth part `F(X)^s` of global sections. -/
def isColimitCompactOpenExtensionCocone :
    IsColimit (compactOpenExtensionCocone F) :=
  IsColimit.mk (compactOpenExtensionCoconeDesc F)
    (fun s U ↦ ModuleCat.hom_ext <| LinearMap.ext fun t ↦ by
      dsimp only [compactOpenExtensionCocone]
      rw [ModuleCat.hom_comp, LinearMap.comp_apply]
      have hcomp : (compactOpenExtensionCoconeDesc F s).hom
            ((compactOpenExtensionCoconeMap F U).hom t) =
          compactOpenExtensionCoconeDesc F s (compactOpenExtensionCoconeMap F U t) :=
        (rfl)
      rw [hcomp, compactOpenExtensionCoconeDesc_apply]
      have ht := TauCeti.mem_smoothPart_compactOpenIdeal_iff.1
        (smoothPartRestrictAddEquiv ((globalSectionsFunctor X Λ).obj F)
          (compactOpenExtensionCoconeMap F U t)).property
      have hm := compactOpenExtensionCoconeMap_apply F U t
      have hU : U.charFn Λ • (smoothPartRestrictAddEquiv ((globalSectionsFunctor X Λ).obj F)
            (compactOpenExtensionCoconeMap F U t)).val =
          (smoothPartRestrictAddEquiv ((globalSectionsFunctor X Λ).obj F)
            (compactOpenExtensionCoconeMap F U t)).val := by
        rw [hm, CompactOpens.charFn_def]
        exact charFn_smul_extendByZeroToTop F U.toClopens t
      refine (compactOpenExtension_descOn_eq F s ht.choose_spec hU).trans ?_
      have hres : F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
            (globalSectionsAddEquiv F (smoothPartRestrictAddEquiv
              ((globalSectionsFunctor X Λ).obj F)
              (compactOpenExtensionCoconeMap F U t)).val) = t := by
        rw [hm]
        exact (congrArg (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op)
          (AddEquiv.apply_symm_apply (globalSectionsAddEquiv F) _)).trans
          (map_toOpens_extendByZeroToTop F U.toClopens t)
      exact congrArg (s.ι.app U) hres)
    (fun s m hm ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      have hsupp := TauCeti.mem_smoothPart_compactOpenIdeal_iff.1
        (smoothPartRestrictAddEquiv ((globalSectionsFunctor X Λ).obj F) x).property
      have hx := eq_compactOpenExtensionCocone_ι_app F x hsupp.choose_spec
      have hmx := ConcreteCategory.congr_hom (hm hsupp.choose)
        (F.presheaf.map (homOfLE (le_top : hsupp.choose.toOpens ≤ ⊤)).op
          (globalSectionsAddEquiv F
            (smoothPartRestrictAddEquiv ((globalSectionsFunctor X Λ).obj F) x).val))
      exact (congrArg m hx).trans hmx)

end CommRing

end Sheaf

end TopCat
