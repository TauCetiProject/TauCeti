/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Spectral.Prespectral
public import TauCeti.Algebra.Category.ModuleCat.Smooth.LocallyConstant
public import TauCeti.Topology.Sheaves.LocallyConstant.Basic

import TauCeti.Topology.Sheaves.DisjointGluing
import TauCeti.Topology.Spectral.Prespectral

/-!
# Global sections, compact open restriction, and extension by zero on locally profinite sets

Let `X` be a Hausdorff space (and later locally profinite, i.e., Hausdorff, locally compact, and
totally disconnected) and `Λ` a ring. Write `C(X, Λ) = LocallyConstant X Λ`. This file studies
the global sections functor `Γ(X, -)` from sheaves of `Λ`-modules on `X` to `C(X, Λ)`-modules:

* **Restriction to compact opens:** For any sheaf `F` of `Λ`-modules on a Hausdorff space `X`
  and any compact open `U ⊆ X`, extension by zero `extendByZeroToTop F U : F(U) →ₗ[Λ] F(X)`
  glues a section on `U` with `0` on `Uᶜ`. Restriction `F(X) → F(U)` is surjective with kernel
  `(1 - 1_U) • F(X)` and restricts to an isomorphism
  `{s ∈ F(X) | 1_U • s = s} ≃ₗ[Λ] F(U)`
  (and `1_U • F(X) ≃ₗ[Λ] F(U)` when `Λ` is commutative).
* **Limit and completeness:** When `X` is locally profinite, compact opens form a basis of `X`, so
  `F(X) ≅ lim_U F(U)` (`isLimitCompactOpensCone`) and `F(X)` is a complete `C(X, Λ)`-module
  (`completeModules_globalSections`).
* **Extension by zero colimit:** Between compact opens `U ≤ V` of a Hausdorff space, extension by
  zero `compactOpenExtendByZero F h : F(U) →ₗ[Λ] F(V)` defines a covariant functor
  `compactOpenExtensionFunctor F : CompactOpens X ⥤ ModuleCat Λ`. When `Λ` is commutative, its
  colimit `colim_U F(U)` identifies with the smooth part `F(X)^s` of global sections
  (`isColimitCompactOpenExtensionCocone`).

## References

* David Hansen, Tasho Kaletha and Jared Weinstein, *On the Kottwitz conjecture for local shtuka
  spaces*, Forum of Mathematics, Pi 10 (2022), Appendix B.2, Lemmas B.2.4–B.2.5.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

noncomputable section

namespace TopCat

section GlobalSections

variable (X : TopCat.{u}) (Λ : Type u) [Ring Λ]

/-- Identification of locally constant functions on `X` with locally constant functions on
`(⊤ : Opens X)`. -/
def locallyConstantTopRingEquiv :
    LocallyConstant X Λ ≃+* LocallyConstant (⊤ : Opens X) Λ :=
  (LocallyConstant.congrLeftRingEquiv (Homeomorph.Set.univ X)).symm

@[simp]
theorem locallyConstantTopRingEquiv_apply (f : LocallyConstant X Λ) (x : (⊤ : Opens X)) :
    locallyConstantTopRingEquiv X Λ f x = f x.val :=
  (rfl)

@[simp]
theorem locallyConstantTopRingEquiv_symm_apply (f : LocallyConstant (⊤ : Opens X) Λ) (x : X) :
    (locallyConstantTopRingEquiv X Λ).symm f x = f ⟨x, Opens.mem_top x⟩ :=
  (rfl)

@[simp]
theorem locallyConstantTopRingEquiv_const (r : Λ) :
    locallyConstantTopRingEquiv X Λ (LocallyConstant.const X r) =
      LocallyConstant.const (⊤ : Opens X) r :=
  LocallyConstant.ext fun _ ↦ rfl

/-- The functor taking a sheaf of `Λ`-modules on `X` to its global sections viewed as a module
over `LocallyConstant X Λ`. -/
@[expose]
def globalSectionsFunctor :
    X.Sheaf (ModuleCat.{u} Λ) ⥤ ModuleCat.{u} (LocallyConstant X Λ) where
  obj F :=
    letI : Module (LocallyConstant (⊤ : Opens X) Λ) (F.presheaf.obj (op ⊤)) :=
      Sheaf.instModuleLocallyConstant F ⊤
    (ModuleCat.restrictScalars (locallyConstantTopRingEquiv X Λ).toRingHom).obj
      (ModuleCat.of (LocallyConstant (⊤ : Opens X) Λ) (F.presheaf.obj (op ⊤)))
  map {F G} φ :=
    letI : Module (LocallyConstant (⊤ : Opens X) Λ) (F.presheaf.obj (op ⊤)) :=
      Sheaf.instModuleLocallyConstant F ⊤
    letI : Module (LocallyConstant (⊤ : Opens X) Λ) (G.presheaf.obj (op ⊤)) :=
      Sheaf.instModuleLocallyConstant G ⊤
    (ModuleCat.restrictScalars (locallyConstantTopRingEquiv X Λ).toRingHom).map
      (ModuleCat.ofHom
        { toFun := φ.hom.app (op ⊤)
          map_add' := fun _ _ ↦ map_add (φ.hom.app (op ⊤)).hom _ _
          map_smul' := fun f s ↦ Sheaf.hom_app_smul φ f s })
  map_id F := by
    ext s
    rfl
  map_comp {F G H} φ ψ := by
    ext s
    rfl

/-- The functor sending a compact open set to the underlying open set. -/
abbrev compactOpensToOpensFunctor : CompactOpens X ⥤ Opens X :=
  Monotone.functor (f := CompactOpens.toOpens) fun _ _ h ↦ h

end GlobalSections

namespace Sheaf

section Ring

variable {X : TopCat.{u}} {Λ : Type u} [Ring Λ]

/-- The canonical additive equivalence identifying `(globalSectionsFunctor X Λ).obj F` with
`F.presheaf.obj (op ⊤)`. -/
@[expose]
def globalSectionsAddEquiv (F : X.Sheaf (ModuleCat.{u} Λ)) :
    (globalSectionsFunctor X Λ).obj F ≃+ F.presheaf.obj (op ⊤) :=
  AddEquiv.refl _

@[simp]
theorem globalSectionsAddEquiv_smul (F : X.Sheaf (ModuleCat.{u} Λ))
    (f : LocallyConstant X Λ) (s : (globalSectionsFunctor X Λ).obj F) :
    globalSectionsAddEquiv F (f • s) =
      letI := Sheaf.instModuleLocallyConstant F ⊤
      locallyConstantTopRingEquiv X Λ f • globalSectionsAddEquiv F s :=
  (rfl)

@[simp]
theorem globalSectionsAddEquiv_symm_smul (F : X.Sheaf (ModuleCat.{u} Λ))
    (f : LocallyConstant (⊤ : Opens X) Λ) (s : F.presheaf.obj (op ⊤)) :
    letI := Sheaf.instModuleLocallyConstant F ⊤
    (globalSectionsAddEquiv F).symm (f • s) =
      (locallyConstantTopRingEquiv X Λ).symm f • (globalSectionsAddEquiv F).symm s := by
  apply (globalSectionsAddEquiv F).injective
  rw [AddEquiv.apply_symm_apply, globalSectionsAddEquiv_smul, AddEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply]

@[simp]
theorem globalSectionsAddEquiv_symm_const_smul (F : X.Sheaf (ModuleCat.{u} Λ))
    (r : Λ) (s : F.presheaf.obj (op ⊤)) :
    (globalSectionsAddEquiv F).symm (r • s) =
      LocallyConstant.const X r • (globalSectionsAddEquiv F).symm s := by
  apply (globalSectionsAddEquiv F).injective
  rw [AddEquiv.apply_symm_apply, globalSectionsAddEquiv_smul, AddEquiv.apply_symm_apply,
    locallyConstantTopRingEquiv_const, Sheaf.const_smul]

@[simp]
theorem globalSectionsAddEquiv_map (F G : X.Sheaf (ModuleCat.{u} Λ)) (φ : F ⟶ G)
    (s : (globalSectionsFunctor X Λ).obj F) :
    globalSectionsAddEquiv G ((globalSectionsFunctor X Λ).map φ s) =
      φ.hom.app (op ⊤) (globalSectionsAddEquiv F s) :=
  (rfl)

variable (F : X.Sheaf (ModuleCat.{u} Λ))

section T2Space

variable [T2Space X]

private lemma disjoint_toOpens_compl (U : CompactOpens X) :
    Disjoint U.toOpens U.toClopensᶜ.toOpens :=
  disjoint_iff.mpr (Opens.ext (Set.inter_compl_self (U : Set X)))

private lemma toOpens_sup_compl (U : CompactOpens X) :
    U.toOpens ⊔ U.toClopensᶜ.toOpens = ⊤ :=
  Opens.ext (Set.union_compl_self (U : Set X))

theorem germ_charFn_smul (U : CompactOpens X) (s : (globalSectionsFunctor X Λ).obj F)
    (x : X) :
    F.presheaf.germ ⊤ x (Opens.mem_top x) (globalSectionsAddEquiv F (U.charFn Λ • s)) =
      U.charFn Λ x • F.presheaf.germ ⊤ x (Opens.mem_top x) (globalSectionsAddEquiv F s) := by
  rw [globalSectionsAddEquiv_smul, germ_smul]
  rfl

/-- Multiplying a global section by `1_U` does not change its restriction to `U`. -/
theorem map_toOpens_charFn_smul (U : CompactOpens X)
    (s : (globalSectionsFunctor X Λ).obj F) :
    F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
        (globalSectionsAddEquiv F (U.charFn Λ • s)) =
      F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op (globalSectionsAddEquiv F s) := by
  refine Presheaf.section_ext F U.toOpens _ _ fun x hx ↦ ?_
  rw [Presheaf.germ_res_apply, Presheaf.germ_res_apply, germ_charFn_smul,
    CompactOpens.charFn_apply_of_mem hx, one_smul]

/-- Multiplying a global section by `1_U` kills its restriction to `Uᶜ`. -/
theorem map_compl_charFn_smul (U : CompactOpens X)
    (s : (globalSectionsFunctor X Λ).obj F) :
    F.presheaf.map (homOfLE (le_top : U.toClopensᶜ.toOpens ≤ ⊤)).op
      (globalSectionsAddEquiv F (U.charFn Λ • s)) = 0 := by
  refine Presheaf.section_ext F U.toClopensᶜ.toOpens _ _ fun x hx ↦ ?_
  rw [Presheaf.germ_res_apply, germ_charFn_smul,
    CompactOpens.charFn_apply_of_notMem hx, zero_smul, map_zero]

/-- A global section vanishes on a compact open `U` iff it is killed by `1_U`. -/
theorem map_toOpens_eq_zero_iff (U : CompactOpens X)
    (s : (globalSectionsFunctor X Λ).obj F) :
    F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op (globalSectionsAddEquiv F s) = 0 ↔
      U.charFn Λ • s = 0 := by
  refine ⟨fun h ↦ (globalSectionsAddEquiv F).injective ?_, fun h ↦ ?_⟩
  · refine Presheaf.section_ext F ⊤ _ _ fun x _ ↦ ?_
    rw [germ_charFn_smul, map_zero, map_zero]
    by_cases hx : x ∈ U
    · rw [← Presheaf.germ_res_apply F.presheaf (homOfLE (le_top : U.toOpens ≤ ⊤)) x hx, h,
        map_zero, smul_zero]
    · rw [CompactOpens.charFn_apply_of_notMem hx, zero_smul]
  · rw [← map_toOpens_charFn_smul F U s, h, map_zero, map_zero]

/-- A global section vanishes outside a compact open `U` iff it is fixed by `1_U`. -/
theorem map_compl_eq_zero_iff (U : CompactOpens X)
    (s : (globalSectionsFunctor X Λ).obj F) :
    F.presheaf.map (homOfLE (le_top : U.toClopensᶜ.toOpens ≤ ⊤)).op
        (globalSectionsAddEquiv F s) = 0 ↔ U.charFn Λ • s = s := by
  refine ⟨fun h ↦ (globalSectionsAddEquiv F).injective ?_, fun h ↦ ?_⟩
  · refine Presheaf.section_ext F ⊤ _ _ fun x _ ↦ ?_
    rw [germ_charFn_smul]
    by_cases hx : x ∈ U
    · rw [CompactOpens.charFn_apply_of_mem hx, one_smul]
    · rw [← Presheaf.germ_res_apply F.presheaf
          (homOfLE (le_top : U.toClopensᶜ.toOpens ≤ ⊤)) x hx,
        h, map_zero, smul_zero]
  · rw [← h]
    exact map_compl_charFn_smul F U s

private lemma existsUnique_extendByZeroToTop (U : CompactOpens X)
    (s : F.presheaf.obj (op U.toOpens)) :
    ∃! t : F.presheaf.obj (op ⊤),
      F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op t = s ∧
        F.presheaf.map (homOfLE (le_top : U.toClopensᶜ.toOpens ≤ ⊤)).op t = 0 := by
  obtain ⟨τ, hτ₁, hτ₂⟩ :=
    exists_section_sup_of_disjoint F (disjoint_toOpens_compl U) s (0 : F.presheaf.obj _)
  let t : F.presheaf.obj (op ⊤) := F.presheaf.map (eqToHom (toOpens_sup_compl U).symm).op τ
  refine ⟨t, ⟨?_, ?_⟩, fun t' ⟨ht'₁, ht'₂⟩ ↦
      Presheaf.section_ext F ⊤ _ _ fun x _ ↦ ?_⟩
  · refine Presheaf.section_ext F U.toOpens _ _ fun x hx ↦ ?_
    have := congrArg (F.presheaf.germ U.toOpens x hx) hτ₁
    simpa [t, Presheaf.germ_res_apply, ← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
      using this
  · refine Presheaf.section_ext F U.toClopensᶜ.toOpens _ _ fun x hx ↦ ?_
    have := congrArg (F.presheaf.germ U.toClopensᶜ.toOpens x hx) hτ₂
    simpa [t, Presheaf.germ_res_apply, ← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
      using this
  · have h3 : F.presheaf.germ (U.toOpens ⊔ U.toClopensᶜ.toOpens) x
        ((toOpens_sup_compl U).symm ▸ Opens.mem_top x) τ =
        F.presheaf.germ ⊤ x (Opens.mem_top x) t := by
      simpa [t] using (Presheaf.germ_res_apply F.presheaf
        (eqToHom (toOpens_sup_compl U).symm) x (Opens.mem_top x) τ).symm
    by_cases hx : x ∈ U
    · rw [← Presheaf.germ_res_apply F.presheaf (homOfLE (le_top : U.toOpens ≤ ⊤)) x hx t',
        ht'₁, ← hτ₁, Presheaf.germ_res_apply F.presheaf (homOfLE le_sup_left) x hx τ, h3]
    · have hx' : x ∈ U.toClopensᶜ.toOpens := hx
      rw [← Presheaf.germ_res_apply F.presheaf
          (homOfLE (le_top : U.toClopensᶜ.toOpens ≤ ⊤)) x hx' t',
        ht'₂, ← hτ₂, Presheaf.germ_res_apply F.presheaf (homOfLE le_sup_right) x hx' τ, h3]

/-- Extension by zero from a compact open `U` to global sections, obtained by gluing with `0` on
`Uᶜ`. -/
def extendByZeroToTop (U : CompactOpens X) :
    F.presheaf.obj (op U.toOpens) →ₗ[Λ] F.presheaf.obj (op ⊤) where
  toFun s := (existsUnique_extendByZeroToTop F U s).exists.choose
  map_add' s t := by
    refine (existsUnique_extendByZeroToTop F U (s + t)).unique
      (existsUnique_extendByZeroToTop F U (s + t)).exists.choose_spec ⟨?_, ?_⟩
    · have hs := (existsUnique_extendByZeroToTop F U s).exists.choose_spec
      have ht := (existsUnique_extendByZeroToTop F U t).exists.choose_spec
      rw [map_add, hs.1, ht.1]
    · have hs := (existsUnique_extendByZeroToTop F U s).exists.choose_spec
      have ht := (existsUnique_extendByZeroToTop F U t).exists.choose_spec
      rw [map_add, hs.2, ht.2, add_zero]
  map_smul' r s := by
    refine (existsUnique_extendByZeroToTop F U (r • s)).unique
      (existsUnique_extendByZeroToTop F U (r • s)).exists.choose_spec ⟨?_, ?_⟩
    · have hs := (existsUnique_extendByZeroToTop F U s).exists.choose_spec
      rw [RingHom.id_apply, map_smul, hs.1]
    · have hs := (existsUnique_extendByZeroToTop F U s).exists.choose_spec
      rw [RingHom.id_apply, map_smul, hs.2, smul_zero]

@[simp]
theorem map_toOpens_extendByZeroToTop (U : CompactOpens X) (s : F.presheaf.obj (op U.toOpens)) :
    F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op (extendByZeroToTop F U s) = s :=
  (existsUnique_extendByZeroToTop F U s).exists.choose_spec.1

@[simp]
theorem map_compl_extendByZeroToTop (U : CompactOpens X) (s : F.presheaf.obj (op U.toOpens)) :
    F.presheaf.map (homOfLE (le_top : U.toClopensᶜ.toOpens ≤ ⊤)).op
      (extendByZeroToTop F U s) = 0 :=
  (existsUnique_extendByZeroToTop F U s).exists.choose_spec.2

@[simp]
theorem charFn_smul_extendByZeroToTop (U : CompactOpens X) (s : F.presheaf.obj (op U.toOpens)) :
    U.charFn Λ • (globalSectionsAddEquiv F).symm (extendByZeroToTop F U s) =
      (globalSectionsAddEquiv F).symm (extendByZeroToTop F U s) :=
  (map_compl_eq_zero_iff F U _).mp (by
    simpa only [AddEquiv.apply_symm_apply] using map_compl_extendByZeroToTop F U s)

@[simp]
theorem extendByZeroToTop_map_toOpens (U : CompactOpens X)
    (s : (globalSectionsFunctor X Λ).obj F) :
    extendByZeroToTop F U
        (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op (globalSectionsAddEquiv F s)) =
      globalSectionsAddEquiv F (U.charFn Λ • s) :=
  (existsUnique_extendByZeroToTop F U _).unique
    (existsUnique_extendByZeroToTop F U _).exists.choose_spec
    ⟨map_toOpens_charFn_smul F U s, map_compl_charFn_smul F U s⟩

@[simp]
theorem charFn_smul_extendByZeroToTop_of_le {U V : CompactOpens X} (h : V ≤ U)
    (s : F.presheaf.obj (op U.toOpens)) :
    V.charFn Λ • (globalSectionsAddEquiv F).symm (extendByZeroToTop F U s) =
      (globalSectionsAddEquiv F).symm
        (extendByZeroToTop F V (F.presheaf.map (homOfLE (X := Opens X) h).op s)) := by
  apply (globalSectionsAddEquiv F).injective
  rw [AddEquiv.apply_symm_apply, ← extendByZeroToTop_map_toOpens, AddEquiv.apply_symm_apply]
  have hcomp : F.presheaf.map (homOfLE (le_top : V.toOpens ≤ ⊤)).op (extendByZeroToTop F U s) =
      F.presheaf.map (homOfLE (X := Opens X) h).op
        (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op (extendByZeroToTop F U s)) := by
    rw [← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
    rfl
  rw [hcomp, map_toOpens_extendByZeroToTop]

@[simp]
theorem extendByZeroToTop_naturality {F G : X.Sheaf (ModuleCat.{u} Λ)} (φ : F ⟶ G)
    (U : CompactOpens X) (s : F.presheaf.obj (op U.toOpens)) :
    extendByZeroToTop G U (φ.hom.app (op U.toOpens) s) =
      φ.hom.app (op ⊤) (extendByZeroToTop F U s) := by
  refine (existsUnique_extendByZeroToTop G U _).unique
    (existsUnique_extendByZeroToTop G U _).exists.choose_spec ⟨?_, ?_⟩
  · have hnat := ConcreteCategory.congr_hom
      (φ.hom.naturality (homOfLE (le_top : U.toOpens ≤ ⊤)).op) (extendByZeroToTop F U s)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      map_toOpens_extendByZeroToTop] at hnat
    exact hnat.symm
  · have hnat := ConcreteCategory.congr_hom
      (φ.hom.naturality (homOfLE (le_top : U.toClopensᶜ.toOpens ≤ ⊤)).op)
      (extendByZeroToTop F U s)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      map_compl_extendByZeroToTop, map_zero] at hnat
    exact hnat.symm

/-- Restriction of global sections to any compact open `U` of a Hausdorff space is surjective. -/
theorem surjective_map_compactOpens (U : CompactOpens X) :
    Function.Surjective (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op) :=
  fun s ↦ ⟨extendByZeroToTop F U s, map_toOpens_extendByZeroToTop F U s⟩

/-- The kernel of restriction `F(X) → F(U)` to a compact open `U` is `(1 - 1_U) • F(X)`. -/
theorem mem_ker_map_compactOpens_iff (U : CompactOpens X)
    (s : F.presheaf.obj (op ⊤)) :
    s ∈ LinearMap.ker (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op).hom ↔
      ∃ t : (globalSectionsFunctor X Λ).obj F,
        globalSectionsAddEquiv F ((1 - U.charFn Λ) • t) = s := by
  rw [LinearMap.mem_ker]
  have h0 : (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op).hom s =
      F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
        (globalSectionsAddEquiv F ((globalSectionsAddEquiv F).symm s)) := by
    rw [AddEquiv.apply_symm_apply]
  rw [h0, map_toOpens_eq_zero_iff]
  refine ⟨fun h ↦ ⟨(globalSectionsAddEquiv F).symm s, ?_⟩, fun ⟨t, ht⟩ ↦ ?_⟩
  · rw [sub_smul, one_smul, h, sub_zero, AddEquiv.apply_symm_apply]
  · rw [← ht, AddEquiv.symm_apply_apply, ← mul_smul, mul_sub, mul_one,
      (U.isIdempotentElem_charFn Λ).eq, sub_self, zero_smul]

/-- The `Λ`-submodule `{s ∈ F(X) | 1_U • s = s}` of global sections supported in a compact open
`U`. -/
def charFnSubmodule (U : CompactOpens X) : Submodule Λ (F.presheaf.obj (op ⊤)) where
  carrier := {s : F.presheaf.obj (op ⊤) |
    U.charFn Λ • (globalSectionsAddEquiv F).symm s = (globalSectionsAddEquiv F).symm s}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add, smul_add] at ha hb ⊢
    rw [ha, hb]
  zero_mem' := by simp
  smul_mem' r a ha := by
    simp only [Set.mem_ofPred_eq, globalSectionsAddEquiv_symm_const_smul] at ha ⊢
    rw [← mul_smul, show U.charFn Λ * LocallyConstant.const X r =
        LocallyConstant.const X r * U.charFn Λ from LocallyConstant.ext fun x ↦ by
      by_cases hx : x ∈ U <;> simp [hx], mul_smul, ha]

@[simp]
theorem mem_charFnSubmodule_iff (U : CompactOpens X) (s : F.presheaf.obj (op ⊤)) :
    s ∈ charFnSubmodule F U ↔
      U.charFn Λ • (globalSectionsAddEquiv F).symm s = (globalSectionsAddEquiv F).symm s :=
  Iff.rfl

/-- Restriction to a compact open `U` identifies `{s ∈ F(X) | 1_U • s = s}` (which equals
`1_U • F(X)`) with `F(U)`. -/
def charFnSubmoduleEquivSections (U : CompactOpens X) :
    charFnSubmodule F U ≃ₗ[Λ] F.presheaf.obj (op U.toOpens) where
  toFun s := F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op s.val
  map_add' _ _ := map_add _ _ _
  map_smul' r s := map_smul _ r s.val
  invFun s := ⟨extendByZeroToTop F U s, charFn_smul_extendByZeroToTop F U s⟩
  left_inv s := by
    ext1
    have hs : F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
        (globalSectionsAddEquiv F ((globalSectionsAddEquiv F).symm s.val)) =
        F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op s.val := by
      rw [AddEquiv.apply_symm_apply]
    dsimp only
    rw [← hs, extendByZeroToTop_map_toOpens, s.property, AddEquiv.apply_symm_apply]
  right_inv s := map_toOpens_extendByZeroToTop F U s

@[simp]
theorem charFnSubmoduleEquivSections_apply (U : CompactOpens X) (s : charFnSubmodule F U) :
    charFnSubmoduleEquivSections F U s =
      F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op s.val :=
  (rfl)

@[simp]
theorem charFnSubmoduleEquivSections_symm_apply_coe (U : CompactOpens X)
    (s : F.presheaf.obj (op U.toOpens)) :
    ((charFnSubmoduleEquivSections F U).symm s : F.presheaf.obj (op ⊤)) =
      extendByZeroToTop F U s :=
  (rfl)

/-- For a commutative ring `Λ`, a global section lies in the kernel of `F(X) → F(U)` iff it lies
in the range of multiplication by `1 - 1_U` on `F(X)`. -/
theorem mem_ker_map_compactOpens_iff_mem_range {Λ : Type u} [CommRing Λ]
    (F : X.Sheaf (ModuleCat.{u} Λ)) (U : CompactOpens X) (s : (globalSectionsFunctor X Λ).obj F) :
    globalSectionsAddEquiv F s ∈
        LinearMap.ker (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op).hom ↔
      s ∈ LinearMap.range (LinearMap.lsmul (LocallyConstant X Λ)
        ((globalSectionsFunctor X Λ).obj F) (1 - U.charFn Λ)) := by
  rw [mem_ker_map_compactOpens_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, (globalSectionsAddEquiv F).injective ht⟩,
    fun ⟨t, ht⟩ ↦ ⟨t, congrArg (globalSectionsAddEquiv F) ht⟩⟩

/-- For a commutative ring `Λ`, a global section lies in the range of multiplication by `1_U` on
`F(X)` iff its underlying section belongs to `charFnSubmodule F U`. -/
theorem mem_range_lsmul_charFn_iff {Λ : Type u} [CommRing Λ]
    (F : X.Sheaf (ModuleCat.{u} Λ)) (U : CompactOpens X) (s : (globalSectionsFunctor X Λ).obj F) :
    s ∈ LinearMap.range (LinearMap.lsmul (LocallyConstant X Λ)
        ((globalSectionsFunctor X Λ).obj F) (U.charFn Λ)) ↔
      globalSectionsAddEquiv F s ∈ charFnSubmodule F U := by
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun h ↦ ⟨s, ?_⟩⟩
  · rw [mem_charFnSubmodule_iff, AddEquiv.symm_apply_apply, ← ht, LinearMap.lsmul_apply,
      ← mul_smul, (U.isIdempotentElem_charFn Λ).eq]
  · simpa [LinearMap.lsmul_apply] using h

/-- For a commutative ring `Λ`, `1_U • F(X)` is `Λ`-linearly isomorphic to `F(U)`. -/
def charFnRangeEquivSections {Λ : Type u} [CommRing Λ]
    (F : X.Sheaf (ModuleCat.{u} Λ)) (U : CompactOpens X) :
    RestrictScalars Λ (LocallyConstant X Λ)
        (LinearMap.range (LinearMap.lsmul (LocallyConstant X Λ)
          ((globalSectionsFunctor X Λ).obj F) (U.charFn Λ))) ≃ₗ[Λ]
      F.presheaf.obj (op U.toOpens) where
  toFun s := F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
    (globalSectionsAddEquiv F ((RestrictScalars.addEquiv _ _ _ s).val))
  map_add' s t := by
    rw [map_add, AddSubmonoid.coe_add, map_add, map_add]
  map_smul' r s := by
    rw [RingHom.id_apply, RestrictScalars.addEquiv_map_smul, Submodule.coe_smul,
      show algebraMap Λ (LocallyConstant X Λ) r = LocallyConstant.const X r from rfl,
      globalSectionsAddEquiv_smul, locallyConstantTopRingEquiv_const, const_smul, map_smul]
  invFun s := (RestrictScalars.addEquiv _ _ _).symm
    ⟨(globalSectionsAddEquiv F).symm (extendByZeroToTop F U s),
      (mem_range_lsmul_charFn_iff F U _).2 (by
        rw [AddEquiv.apply_symm_apply]
        exact charFn_smul_extendByZeroToTop F U s)⟩
  left_inv s := by
    apply (RestrictScalars.addEquiv _ _ _).injective
    ext1
    rw [AddEquiv.apply_symm_apply]
    apply (globalSectionsAddEquiv F).injective
    rw [AddEquiv.apply_symm_apply, extendByZeroToTop_map_toOpens]
    have hs := (mem_range_lsmul_charFn_iff F U _).1 (RestrictScalars.addEquiv _ _ _ s).property
    rw [mem_charFnSubmodule_iff, AddEquiv.symm_apply_apply] at hs
    rw [hs]
  right_inv s := by
    simp only [AddEquiv.apply_symm_apply, map_toOpens_extendByZeroToTop]

@[simp]
theorem charFnRangeEquivSections_symm_apply_coe {Λ : Type u} [CommRing Λ]
    (F : X.Sheaf (ModuleCat.{u} Λ)) (U : CompactOpens X)
    (s : F.presheaf.obj (op U.toOpens)) :
    (RestrictScalars.addEquiv _ _ _ ((charFnRangeEquivSections F U).symm s)).val =
      (globalSectionsAddEquiv F).symm (extendByZeroToTop F U s) := by
  simp [charFnRangeEquivSections]

end T2Space

/-! ### Global sections as a limit over compact opens and as a complete module -/

section LocallyProfinite

variable [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]

private lemma top_le_iSup_compactOpens :
    (⊤ : Opens X) ≤ ⨆ U : CompactOpens X, U.toOpens := by
  let _ : PrespectralSpace X := PrespectralSpace.of_locallyCompactSpace_of_zeroDimensionalSpace
  intro x _
  obtain ⟨V, ⟨hVo, hVc⟩, hxV, -⟩ :=
    PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact Opens.mem_iSup.mpr ⟨⟨⟨V, hVc⟩, hVo⟩, hxV⟩

/-- The cone over compact open sections with apex `F(X)` and restriction maps as projections. -/
def compactOpensCone :
    Cone ((TopCat.compactOpensToOpensFunctor X).op ⋙ F.presheaf) where
  pt := F.presheaf.obj (op ⊤)
  π :=
    { app := fun U ↦ F.presheaf.map (homOfLE (le_top : U.unop.toOpens ≤ ⊤)).op
      naturality := fun {U V} i ↦ by
        dsimp
        rw [Category.id_comp, ← F.presheaf.map_comp]
        rfl }

/-- In a locally profinite space, `F(X)` is the limit `lim_U F(U)` over compact opens `U`. -/
def isLimitCompactOpensCone : IsLimit (compactOpensCone F) := by
  have hcover := top_le_iSup_compactOpens (X := X)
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
  have hcover := top_le_iSup_compactOpens (X := X)
  refine ⟨(injective_iff_map_eq_zero _).2 fun s hs ↦ (globalSectionsAddEquiv F).injective ?_,
      fun y ↦ ?_⟩
  · refine Presheaf.section_ext F ⊤ (globalSectionsAddEquiv F s) 0 fun x _ ↦ ?_
    obtain ⟨U, hxU⟩ := Opens.mem_iSup.mp (hcover (Opens.mem_top x))
    have hU := TauCeti.completePart.ext_iff.1 hs U
    simp only [TauCeti.toCompletePart_apply_coe, ZeroMemClass.coe_zero, Pi.zero_apply] at hU
    have hres := (map_toOpens_eq_zero_iff F U s).2 hU
    have hx := congrArg (F.presheaf.germ U.toOpens x hxU) hres
    simpa [Presheaf.germ_res_apply] using hx
  · have hcompat : F.presheaf.IsCompatible (fun U : CompactOpens X ↦ U.toOpens)
        (fun U ↦ F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
          (globalSectionsAddEquiv F
            ((y : CompactOpens X → (globalSectionsFunctor X Λ).obj F) U))) :=
      fun U V ↦ by
        have hU := (TauCeti.mem_completePart_iff.1 y.property) U V
        have hV := (TauCeti.mem_completePart_iff.1 y.property) V U
        rw [inf_comm] at hV
        have h1 : F.presheaf.map (homOfLE (le_top : (U ⊓ V).toOpens ≤ ⊤)).op
            (globalSectionsAddEquiv F ((y : CompactOpens X → _) (U ⊓ V))) =
            F.presheaf.map (homOfLE (le_top : (U ⊓ V).toOpens ≤ ⊤)).op
              (globalSectionsAddEquiv F ((y : CompactOpens X → _) U)) := by
          rw [← hU]
          refine Presheaf.section_ext F (U ⊓ V).toOpens _ _ fun x hx ↦ ?_
          rw [Presheaf.germ_res_apply, Presheaf.germ_res_apply, germ_charFn_smul,
            CompactOpens.charFn_apply_of_mem hx.2, one_smul]
        have h2 : F.presheaf.map (homOfLE (le_top : (U ⊓ V).toOpens ≤ ⊤)).op
            (globalSectionsAddEquiv F ((y : CompactOpens X → _) (U ⊓ V))) =
            F.presheaf.map (homOfLE (le_top : (U ⊓ V).toOpens ≤ ⊤)).op
              (globalSectionsAddEquiv F ((y : CompactOpens X → _) V)) := by
          rw [← hV]
          refine Presheaf.section_ext F (U ⊓ V).toOpens _ _ fun x hx ↦ ?_
          rw [Presheaf.germ_res_apply, Presheaf.germ_res_apply, germ_charFn_smul,
            CompactOpens.charFn_apply_of_mem hx.1, one_smul]
        simp only [← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
        exact h1.symm.trans h2
    obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' (fun U : CompactOpens X ↦ U.toOpens) ⊤
      (fun U ↦ homOfLE le_top) hcover _ hcompat
    refine ⟨(globalSectionsAddEquiv F).symm s, TauCeti.completePart.ext fun U ↦ ?_⟩
    rw [TauCeti.toCompletePart_apply_coe]
    apply (globalSectionsAddEquiv F).injective
    rw [← extendByZeroToTop_map_toOpens, AddEquiv.apply_symm_apply, hs U,
      extendByZeroToTop_map_toOpens,
      TauCeti.charFn_smul_apply_self_of_mem_completePart y.property U]

end LocallyProfinite

/-! ### Extension by zero between compact opens and colimit of compact open sections -/

section CompactOpenExtension

variable [T2Space X]

/-- Extension by zero between compact open subsets `U ≤ V` of a Hausdorff space: first extend
by zero to `X`, then restrict to `V`. -/
def compactOpenExtendByZero {U V : CompactOpens X} (_h : U ≤ V) :
    F.presheaf.obj (op U.toOpens) →ₗ[Λ] F.presheaf.obj (op V.toOpens) :=
  (F.presheaf.map (homOfLE (le_top : V.toOpens ≤ ⊤)).op).hom ∘ₗ extendByZeroToTop F U

theorem compactOpenExtendByZero_apply {U V : CompactOpens X} (h : U ≤ V)
    (s : F.presheaf.obj (op U.toOpens)) :
    compactOpenExtendByZero F h s =
      F.presheaf.map (homOfLE (le_top : V.toOpens ≤ ⊤)).op (extendByZeroToTop F U s) :=
  (rfl)

@[simp]
theorem map_compactOpenExtendByZero {U V : CompactOpens X} (h : U ≤ V)
    (s : F.presheaf.obj (op U.toOpens)) :
    F.presheaf.map (homOfLE (X := Opens X) h).op (compactOpenExtendByZero F h s) = s := by
  rw [compactOpenExtendByZero_apply, ← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
  exact map_toOpens_extendByZeroToTop F U s

@[simp]
theorem extendByZeroToTop_compactOpenExtendByZero {U V : CompactOpens X} (h : U ≤ V)
    (s : F.presheaf.obj (op U.toOpens)) :
    extendByZeroToTop F V (compactOpenExtendByZero F h s) = extendByZeroToTop F U s := by
  refine (existsUnique_extendByZeroToTop F V _).unique
    (existsUnique_extendByZeroToTop F V _).exists.choose_spec ⟨?_, ?_⟩
  · exact map_toOpens_extendByZeroToTop F U s ▸
      (rfl : F.presheaf.map (homOfLE (le_top : V.toOpens ≤ ⊤)).op
        (extendByZeroToTop F U s) = compactOpenExtendByZero F h s)
  · have hcompl : V.toClopensᶜ.toOpens ≤ U.toClopensᶜ.toOpens :=
      fun _ hx hmem ↦ hx (h hmem)
    rw [show (homOfLE (le_top : V.toClopensᶜ.toOpens ≤ ⊤)).op =
        (homOfLE (le_top : U.toClopensᶜ.toOpens ≤ ⊤)).op ≫ (homOfLE hcompl).op from rfl,
      F.presheaf.map_comp, ConcreteCategory.comp_apply, map_compl_extendByZeroToTop, map_zero]

@[simp]
theorem compactOpenExtendByZero_id (U : CompactOpens X) (s : F.presheaf.obj (op U.toOpens)) :
    compactOpenExtendByZero F (le_refl U) s = s :=
  map_toOpens_extendByZeroToTop F U s

@[simp]
theorem compactOpenExtendByZero_comp {U V W : CompactOpens X} (hUV : U ≤ V) (hVW : V ≤ W)
    (s : F.presheaf.obj (op U.toOpens)) :
    compactOpenExtendByZero F hVW (compactOpenExtendByZero F hUV s) =
      compactOpenExtendByZero F (hUV.trans hVW) s := by
  rw [compactOpenExtendByZero_apply, extendByZeroToTop_compactOpenExtendByZero]
  rfl

theorem compactOpenExtendByZero_map_toOpens {U V : CompactOpens X} (h : U ≤ V)
    (s : (globalSectionsFunctor X Λ).obj F) :
    compactOpenExtendByZero F h
        (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op (globalSectionsAddEquiv F s)) =
      F.presheaf.map (homOfLE (le_top : V.toOpens ≤ ⊤)).op
        (globalSectionsAddEquiv F (U.charFn Λ • s)) := by
  rw [compactOpenExtendByZero_apply, extendByZeroToTop_map_toOpens]

/-- The covariant functor `U ↦ F(U)` on compact open subsets of `X`, with extension-by-zero
transition maps. -/
def compactOpenExtensionFunctor : CompactOpens X ⥤ ModuleCat.{u} Λ where
  obj U := F.presheaf.obj (op U.toOpens)
  map {_ _} i := ModuleCat.ofHom (compactOpenExtendByZero F i.le)
  map_id U := ModuleCat.hom_ext <| LinearMap.ext fun s ↦ compactOpenExtendByZero_id F U s
  map_comp {_ _ _} i j := ModuleCat.hom_ext <| LinearMap.ext fun s ↦
    (compactOpenExtendByZero_comp F i.le j.le s).symm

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
    (globalSectionsAddEquiv F).symm (extendByZeroToTop F U s) ∈
      TauCeti.smoothPart (TauCeti.compactOpenIdeal X Λ) ((globalSectionsFunctor X Λ).obj F) :=
  TauCeti.mem_smoothPart_compactOpenIdeal_iff.2 ⟨U, charFn_smul_extendByZeroToTop F U s⟩

private def compactOpenExtensionCoconeMap (U : CompactOpens X) :
    (compactOpenExtensionFunctor F).obj U ⟶
      smoothPartRestrictObj ((globalSectionsFunctor X Λ).obj F) :=
  let M := (globalSectionsFunctor X Λ).obj F
  let f : F.presheaf.obj (op U.toOpens) →ₗ[Λ] smoothPartRestrictObj M :=
    { toFun := fun s ↦ (smoothPartRestrictAddEquiv M).symm
        ⟨(globalSectionsAddEquiv F).symm (extendByZeroToTop F U s),
          smoothPart_globalSections_extByZero_mem F U s⟩
      map_add' := fun _ _ ↦ by
        apply (smoothPartRestrictAddEquiv M).injective
        ext1
        simp only [map_add, AddEquiv.apply_symm_apply, Submodule.coe_add]
      map_smul' := fun r s ↦ by
        rw [RingHom.id_apply, ← smoothPartRestrictAddEquiv_symm_smul]
        congr 1
        ext1
        simp only [Submodule.coe_smul, map_smul, globalSectionsAddEquiv_symm_const_smul]
        rfl }
  ModuleCat.ofHom (X := F.presheaf.obj (op U.toOpens)) (Y := smoothPartRestrictObj M) f

private lemma compactOpenExtensionCoconeMap_apply (U : CompactOpens X)
    (s : F.presheaf.obj (op U.toOpens)) :
    smoothPartRestrictAddEquiv ((globalSectionsFunctor X Λ).obj F)
        (compactOpenExtensionCoconeMap F U s) =
      ⟨(globalSectionsAddEquiv F).symm (extendByZeroToTop F U s),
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
        have hL : (smoothPartRestrictAddEquiv ((globalSectionsFunctor X Λ).obj F)
            (((compactOpenExtensionFunctor F).map i ≫ compactOpenExtensionCoconeMap F V) s)).val =
            (globalSectionsAddEquiv F).symm (extendByZeroToTop F V
              (compactOpenExtendByZero F i.le s)) :=
          (rfl)
        have hR : (smoothPartRestrictAddEquiv ((globalSectionsFunctor X Λ).obj F)
            ((compactOpenExtensionCoconeMap F U ≫
              ((Functor.const (CompactOpens X)).obj
                (smoothPartRestrictObj ((globalSectionsFunctor X Λ).obj F))).map i) s)).val =
            (globalSectionsAddEquiv F).symm (extendByZeroToTop F U s) :=
          (rfl)
        rw [hL, hR, extendByZeroToTop_compactOpenExtendByZero] }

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
          rw [smoothPartRestrictAddEquiv_smul, Submodule.coe_smul]
          rfl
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

/-- The colimit `colim_U F(U)` of compactly supported sections over compact open sets identifies
with the smooth part `F(X)^s` of global sections. -/
def isColimitCompactOpenExtensionCocone :
    IsColimit (compactOpenExtensionCocone F) :=
  let M := (globalSectionsFunctor X Λ).obj F
  IsColimit.mk (compactOpenExtensionCoconeDesc F)
    (fun s U ↦ ModuleCat.hom_ext <| LinearMap.ext fun (t : F.presheaf.obj (op U.toOpens)) ↦ by
      have hcomp : ((compactOpenExtensionCocone F).ι.app U ≫
            compactOpenExtensionCoconeDesc F s) t =
          compactOpenExtensionCoconeDesc F s (compactOpenExtensionCoconeMap F U t) :=
        (rfl)
      rw [hcomp, compactOpenExtensionCoconeDesc_apply]
      have ht := TauCeti.mem_smoothPart_compactOpenIdeal_iff.1
        (smoothPartRestrictAddEquiv M ((compactOpenExtensionCoconeMap F U) t)).property
      have hU : U.charFn Λ • (smoothPartRestrictAddEquiv M
            ((compactOpenExtensionCoconeMap F U) t)).val =
          (smoothPartRestrictAddEquiv M ((compactOpenExtensionCoconeMap F U) t)).val := by
        rw [show smoothPartRestrictAddEquiv M (compactOpenExtensionCoconeMap F U t) =
            smoothPartRestrictAddEquiv ((globalSectionsFunctor X Λ).obj F)
              (compactOpenExtensionCoconeMap F U t) from rfl,
          compactOpenExtensionCoconeMap_apply]
        exact charFn_smul_extendByZeroToTop F U t
      refine (compactOpenExtension_descOn_eq F s ht.choose_spec hU).trans ?_
      have hres : F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
            (globalSectionsAddEquiv F (smoothPartRestrictAddEquiv M
              (compactOpenExtensionCoconeMap F U t)).val) = t := by
        rw [show smoothPartRestrictAddEquiv M (compactOpenExtensionCoconeMap F U t) =
            smoothPartRestrictAddEquiv ((globalSectionsFunctor X Λ).obj F)
              (compactOpenExtensionCoconeMap F U t) from rfl,
          compactOpenExtensionCoconeMap_apply]
        exact (congrArg (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op)
          (AddEquiv.apply_symm_apply (globalSectionsAddEquiv F) _)).trans
          (map_toOpens_extendByZeroToTop F U t)
      exact congrArg (s.ι.app U) hres)
    (fun s m hm ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      have hsupp := TauCeti.mem_smoothPart_compactOpenIdeal_iff.1
        (smoothPartRestrictAddEquiv M x).property
      let U := hsupp.choose
      have hx : x = (compactOpenExtensionCocone F).ι.app U
          (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
            (globalSectionsAddEquiv F (smoothPartRestrictAddEquiv M x).val)) := by
        apply (smoothPartRestrictAddEquiv M).injective
        ext1
        have hcone : smoothPartRestrictAddEquiv M ((compactOpenExtensionCocone F).ι.app U
            (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
              (globalSectionsAddEquiv F (smoothPartRestrictAddEquiv M x).val))) =
            ⟨(globalSectionsAddEquiv F).symm (extendByZeroToTop F U
              (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
                (globalSectionsAddEquiv F (smoothPartRestrictAddEquiv M x).val))),
              smoothPart_globalSections_extByZero_mem F U _⟩ :=
          (rfl)
        rw [hcone]
        apply (globalSectionsAddEquiv F).injective
        rw [AddEquiv.apply_symm_apply, extendByZeroToTop_map_toOpens, hsupp.choose_spec]
      have hmx : m ((compactOpenExtensionCocone F).ι.app U
          (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
            (globalSectionsAddEquiv F (smoothPartRestrictAddEquiv M x).val))) =
          s.ι.app U (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
            (globalSectionsAddEquiv F (smoothPartRestrictAddEquiv M x).val)) :=
        congrArg (fun φ : (compactOpenExtensionFunctor F).obj U ⟶ s.pt ↦
          φ (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
            (globalSectionsAddEquiv F (smoothPartRestrictAddEquiv M x).val))) (hm U)
      exact (congrArg m hx).trans hmx)

end CommRing

end Sheaf

end TopCat
