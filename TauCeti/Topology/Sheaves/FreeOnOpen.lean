/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.StrongGenerator
public import Mathlib.Topology.Spectral.Prespectral
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Module
public import TauCeti.Topology.Sheaves.Functors
import TauCeti.CategoryTheory.Yoneda
import TauCeti.Topology.Sheaves.Cohomology.FilteredColimit

/-!
# The free sheaf of modules on an open set

Let `Λ` be a ring and `X` a topological space. The free sheaf of `Λ`-modules on an open subset `U`
of `X` corepresents the sections over `U`; it is the extension by zero of the constant sheaf `Λ`
on `U`. On a quasi-separated space with a basis of quasi-compact open sets, the free sheaves on the
quasi-compact open sets are finitely presentable and form a strong generator, so the category of
sheaves of `Λ`-modules is locally finitely presentable.

## Main declarations

* `TopCat.Sheaf.pullbackFreeOnOpenIso`: the inverse image of the free sheaf on `U` is the free sheaf
  on the preimage of `U`.
* `TopCat.Sheaf.freeOnOpenTopIso`: the free sheaf on the whole space is the constant sheaf `Λ`.
* `TopCat.Sheaf.isZero_freeOnOpen_bot`: the free sheaf on the empty set is zero.
* `TopCat.Sheaf.isFinitelyPresentable_freeOnOpen`: on a space with a basis of quasi-compact open
  sets, the free sheaf on a quasi-compact and quasi-separated open set is finitely presentable.
* `TopCat.Sheaf.isStrongGenerator_freeOnOpen_of_isBasis`: the free sheaves on the members of a basis
  of open sets form a strong generator.
* `TopCat.Sheaf.isStrongGenerator_freeOnOpen`: on a space with a basis of quasi-compact open sets,
  the free sheaves on the quasi-compact open sets form a strong generator.
* `TopCat.Sheaf.ofObj_freeOnOpen_le_isFinitelyPresentable`: on a quasi-separated space with a basis
  of quasi-compact open sets, these free sheaves are finitely presentable.
* `TopCat.Sheaf.isLocallyFinitelyPresentable`: on such a space, the category of sheaves of modules
  is locally finitely presentable.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, Lemma 20.4.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace TopCat.Sheaf

open TauCeti.CategoryTheory (freeModuleYonedaSheafFunctor)

open TauCeti.CategoryTheory (freeModuleYonedaSheafSectionsEquivOfRing
  freeModuleYonedaSheafSectionsEquivOfRing_naturality_right)

local notation "site" => Opens.grothendieckTopology

variable (Λ : Type u) [Ring Λ] {X Y : TopCat.{u}}

/-- The free sheaf on `U` corepresents the sections over `U`. -/
noncomputable def freeOnOpenCorepresentableBy (U : Opens X) :
    ((sheafSections (site X) (ModuleCat.{u} Λ)).obj (op U) ⋙
      CategoryTheory.forget (ModuleCat.{u} Λ)).CorepresentableBy (
        (freeModuleYonedaSheafFunctor (site X) Λ).obj U) where
  homEquiv := freeModuleYonedaSheafSectionsEquivOfRing (site X) Λ U _
  homEquiv_comp g f := freeModuleYonedaSheafSectionsEquivOfRing_naturality_right (site X) Λ f g

/-- The bijection of `freeOnOpenCorepresentableBy` is `freeModuleYonedaSheafSectionsEquivOfRing`.
This is no `simp` lemma,
because `simp` first rewrites the type of sections on its left side. -/
lemma freeOnOpenCorepresentableBy_homEquiv {U : Opens X} {F : X.Sheaf (ModuleCat.{u} Λ)}
    (f : (freeModuleYonedaSheafFunctor (site X) Λ).obj U ⟶ F) :
    (freeOnOpenCorepresentableBy Λ U).homEquiv f =
      freeModuleYonedaSheafSectionsEquivOfRing (site X) Λ U F f :=
  (rfl)

/-- The inverse image of the free sheaf on `U` corepresents the sections over the preimage. -/
private noncomputable def pullbackCorepresentableBy (f : Y ⟶ X) (U : Opens X) :
    ((sheafSections (site Y) (ModuleCat.{u} Λ)).obj
      (op ((Opens.map f).obj U)) ⋙ CategoryTheory.forget (ModuleCat.{u} Λ)).CorepresentableBy
        ((pullback (ModuleCat.{u} Λ) f).obj ((freeModuleYonedaSheafFunctor (site X) Λ).obj U)) where
  homEquiv := ((pullbackPushforwardAdjunction (ModuleCat.{u} Λ) f).homEquiv _ _).trans
    (freeModuleYonedaSheafSectionsEquivOfRing (site X) Λ U _)
  -- sections of the direct image over `U` are by definition sections over the preimage of `U`
  homEquiv_comp g h := (congrArg (freeModuleYonedaSheafSectionsEquivOfRing (site X) Λ U _)
    ((pullbackPushforwardAdjunction (ModuleCat.{u} Λ) f).homEquiv_naturality_right h g)).trans
      (freeModuleYonedaSheafSectionsEquivOfRing_naturality_right (site X) Λ _ _)

/-- The inverse image of the free sheaf on `U` is the free sheaf on the preimage of `U`. -/
noncomputable def pullbackFreeOnOpenIso (f : Y ⟶ X) (U : Opens X) :
    (pullback (ModuleCat.{u} Λ) f).obj ((freeModuleYonedaSheafFunctor (site X) Λ).obj U) ≅
      (freeModuleYonedaSheafFunctor (site Y) Λ).obj ((Opens.map f).obj U) :=
  (pullbackCorepresentableBy Λ f U).uniqueUpToIso
    (freeOnOpenCorepresentableBy Λ ((Opens.map f).obj U))

/-- Under `pullbackFreeOnOpenIso`, a section `s` of `F` over the preimage of `U` corresponds to `s`
as a section over `U` of the direct image of `F`.

This is no `simp` lemma: `simp` rewrites the type of sections of the direct image on its left
side. -/
lemma sectionsEquiv_homEquiv_pullbackFreeOnOpenIso_hom_comp (f : Y ⟶ X) {U : Opens X}
    {F : Y.Sheaf (ModuleCat.{u} Λ)}
      (g : (freeModuleYonedaSheafFunctor (site Y) Λ).obj ((Opens.map f).obj U) ⟶ F) :
    freeModuleYonedaSheafSectionsEquivOfRing (site X) Λ U ((pushforward (ModuleCat.{u} Λ) f).obj F)
        ((pullbackPushforwardAdjunction (ModuleCat.{u} Λ) f).homEquiv _ _
          ((pullbackFreeOnOpenIso Λ f U).hom ≫ g)) =
      freeModuleYonedaSheafSectionsEquivOfRing (site Y) Λ ((Opens.map f).obj U) F g := by
  rw [← freeOnOpenCorepresentableBy_homEquiv]
  -- the left side is by definition the bijection of the private `pullbackCorepresentableBy`
  exact (pullbackCorepresentableBy Λ f U).homEquiv_uniqueUpToIso_hom_comp _ g

variable (X) in
/-- The constant sheaf with value `Λ` corepresents the global sections. -/
private noncomputable def constantSheafCorepresentableBy :
    ((sheafSections (site X) (ModuleCat.{u} Λ)).obj (op ⊤) ⋙
      CategoryTheory.forget (ModuleCat.{u} Λ)).CorepresentableBy
        ((constantSheaf (site X) (ModuleCat.{u} Λ)).obj
          (ModuleCat.of Λ Λ)) where
  homEquiv := ((constantSheafAdj (site X) (ModuleCat.{u} Λ)
      (isTerminalTop (α := Opens X))).homEquiv _ _).trans
    (ModuleCat.homEquiv.trans (LinearMap.ringLmapEquivSelf Λ ℕ _).toEquiv)
  homEquiv_comp g h := by
    rw [Equiv.trans_apply, Adjunction.homEquiv_naturality_right]
    -- both sides are the value at `1` of the same composite of linear maps
    rfl

variable (X) in
/-- The free sheaf on the whole space is the constant sheaf with value `Λ`. -/
noncomputable def freeOnOpenTopIso :
    (freeModuleYonedaSheafFunctor (site X) Λ).obj ⊤ ≅
      (constantSheaf (site X) (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ) :=
  (freeOnOpenCorepresentableBy Λ ⊤).uniqueUpToIso (constantSheafCorepresentableBy Λ X)

/-- Under `freeOnOpenTopIso`, a morphism from the constant sheaf `Λ` corresponds to the image of
`1` in the global sections.

This is no `simp` lemma: `simp` first evaluates the composite by coefficient naturality. -/
lemma sectionsEquiv_freeOnOpenTopIso_hom_comp {F : X.Sheaf (ModuleCat.{u} Λ)}
    (g : (constantSheaf (site X) (ModuleCat.{u} Λ)).obj
      (ModuleCat.of Λ Λ) ⟶ F) :
    freeModuleYonedaSheafSectionsEquivOfRing (site X) Λ ⊤ F ((freeOnOpenTopIso Λ X).hom ≫ g) =
      ((constantSheafAdj (site X) (ModuleCat.{u} Λ)
        (isTerminalTop (α := Opens X))).homEquiv _ _ g).hom (1 : Λ) := by
  rw [← freeOnOpenCorepresentableBy_homEquiv]
  -- the right side is by definition the bijection of the private `constantSheafCorepresentableBy`
  exact (freeOnOpenCorepresentableBy Λ ⊤).homEquiv_uniqueUpToIso_hom_comp
    (constantSheafCorepresentableBy Λ X) g

variable (X) in
/-- The free sheaf on the empty set is zero. -/
lemma isZero_freeOnOpen_bot : IsZero ((freeModuleYonedaSheafFunctor (site X) Λ).obj ⊥) := by
  rw [IsZero.iff_id_eq_zero]
  let P : X.Sheaf (ModuleCat.{u} Λ) := (freeModuleYonedaSheafFunctor (site X) Λ).obj ⊥
  have hP : Subsingleton (P.obj.obj (op ⊥)) :=
    ModuleCat.subsingleton_of_isZero (TopCat.Sheaf.isTerminalOfEmpty P).isZero
  exact (freeModuleYonedaSheafSectionsEquivOfRing (site X) Λ ⊥ P).injective
    (hP.elim _ _)

/-- The free sheaves on the members of a basis of open sets form a strong generator of the category
of sheaves of modules. -/
theorem isStrongGenerator_freeOnOpen_of_isBasis {ι : Type*} {B : ι → Opens X}
    (hB : Opens.IsBasis (Set.range B)) :
    (ObjectProperty.ofObj fun i ↦
      (freeModuleYonedaSheafFunctor (site X) Λ).obj (B i)).IsStrongGenerator := by
  have hS : (ObjectProperty.ofObj fun i ↦
    (freeModuleYonedaSheafFunctor (site X) Λ).obj (B i)).IsSeparating :=
      fun F G f g h ↦ by
    refine ObjectProperty.hom_ext _ (TopCat.Sheaf.hom_ext _ _ hB fun i ↦ ?_)
    ext s
    let e := freeModuleYonedaSheafSectionsEquivOfRing (site X) Λ (B i) F
    have he := congrArg (freeModuleYonedaSheafSectionsEquivOfRing (site X) Λ (B i) G)
      (h _ ⟨i⟩ (e.symm s))
    rw [freeModuleYonedaSheafSectionsEquivOfRing_naturality_right,
      freeModuleYonedaSheafSectionsEquivOfRing_naturality_right, e.apply_symm_apply] at he
    exact he
  exact ObjectProperty.isStrongGenerator_iff.2 ⟨hS, fun _ _ i _ h ↦
    (hS.isDetecting.isIso_iff_of_mono i).2 h⟩

section Prespectral

variable [PrespectralSpace X]

/-- On a space with a basis of quasi-compact open sets, the free sheaf on a quasi-compact and
quasi-separated open set is finitely presentable. -/
theorem isFinitelyPresentable_freeOnOpen {U : Opens X} (hU : IsCompact (U : Set X))
    (hU' : IsQuasiSeparated (U : Set X)) :
    IsFinitelyPresentable.{u} ((freeModuleYonedaSheafFunctor (site X) Λ).obj U) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun I _ _ ↦ ?_⟩
  have := TauCeti.Topology.preservesColimitsOfShape_sheafSections_moduleCat Λ hU hU' I
  exact preservesColimitsOfShape_of_natIso (freeOnOpenCorepresentableBy Λ U).toIso.symm

/-- On a space with a basis of quasi-compact open sets, the free sheaves on the quasi-compact open
sets form a strong generator of the category of sheaves of modules. -/
theorem isStrongGenerator_freeOnOpen :
    (ObjectProperty.ofObj fun U : {U : Opens X // IsCompact (U : Set X)} ↦
      (freeModuleYonedaSheafFunctor (site X) Λ).obj U.val).IsStrongGenerator :=
  isStrongGenerator_freeOnOpen_of_isBasis Λ (B := Subtype.val) (by
    rw [Subtype.range_val_subtype]
    exact PrespectralSpace.isBasis_opens X)

variable [QuasiSeparatedSpace X]

/-- On a quasi-separated space with a basis of quasi-compact open sets, the free sheaves on the
quasi-compact open sets are finitely presentable. -/
lemma ofObj_freeOnOpen_le_isFinitelyPresentable :
    (ObjectProperty.ofObj fun U : {U : Opens X // IsCompact (U : Set X)} ↦
      (freeModuleYonedaSheafFunctor (site X) Λ).obj U.val) ≤
        ObjectProperty.isFinitelyPresentable.{u} (X.Sheaf (ModuleCat.{u} Λ)) := by
  rintro _ ⟨U⟩
  exact isFinitelyPresentable_freeOnOpen Λ U.property
    (isQuasiSeparated_univ.of_subset (Set.subset_univ _))

/-- On a quasi-separated space with a basis of quasi-compact open sets, the category of sheaves of
modules is locally finitely presentable. -/
instance isLocallyFinitelyPresentable :
    IsLocallyFinitelyPresentable.{u} (X.Sheaf (ModuleCat.{u} Λ)) := by
  have : HasColimitsOfSize.{u, u} (X.Sheaf (ModuleCat.{u} Λ)) :=
    ⟨fun K _ ↦ inferInstanceAs (HasColimitsOfShape K
      (CategoryTheory.Sheaf (site X) (ModuleCat.{u} Λ)))⟩
  have h := ofObj_freeOnOpen_le_isFinitelyPresentable Λ (X := X)
  rw [ObjectProperty.isFinitelyPresentable_eq_isCardinalPresentable] at h
  exact (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator _ _).2
    ⟨_, inferInstance, isStrongGenerator_freeOnOpen Λ, h⟩

end Prespectral

end TopCat.Sheaf
