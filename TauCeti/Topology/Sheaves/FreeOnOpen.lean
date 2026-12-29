/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.StrongGenerator
public import Mathlib.Topology.Spectral.Prespectral
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
public import TauCeti.Topology.Sheaves.Functors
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
* `TopCat.Sheaf.freeOnOpen`: the free module sheaf on an open set.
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

variable (Λ : Type u) [Ring Λ] {X Y : TopCat.{u}}

/-- The free sheaf of `Λ`-modules on the open set `U`. -/
-- FinitelyPresentable.lean composes pullback with mapIso on the underlying free sheaf.
noncomputable abbrev freeOnOpen (U : Opens X) : X.Sheaf (ModuleCat.{u} Λ) :=
  (freeModuleYonedaSheafFunctor (Opens.grothendieckTopology X) Λ).obj U

/-- The inverse image of the free sheaf on `U` is the free sheaf on the preimage of `U`. -/
noncomputable def pullbackFreeOnOpenIso (f : Y ⟶ X) (U : Opens X) :
    (pullback (ModuleCat.{u} Λ) f).obj (freeOnOpen Λ U) ≅
      freeOnOpen Λ ((Opens.map f).obj U) :=
  -- The topological inverse image is the site pullback along `Opens.map f`.
  TauCeti.CategoryTheory.pullbackFreeModuleYonedaSheafIso (Opens.grothendieckTopology X) Λ
    (Opens.grothendieckTopology Y) (Opens.map f) U

open TauCeti.CategoryTheory in
/-- Under `pullbackFreeOnOpenIso`, a section `s` of `F` over the preimage of `U` corresponds to `s`
as a section over `U` of the direct image of `F`.

This is no `simp` lemma: `simp` rewrites the type of sections of the direct image on its left
side. -/
lemma freeModuleYonedaSheafSectionsEquivOfRing_homEquiv_pullbackFreeOnOpenIso_hom_comp
    (f : Y ⟶ X) {U : Opens X}
    {F : Y.Sheaf (ModuleCat.{u} Λ)}
      (g : freeOnOpen Λ ((Opens.map f).obj U) ⟶ F) :
    freeModuleYonedaSheafSectionsEquivOfRing (Opens.grothendieckTopology X) Λ U
      ((pushforward (ModuleCat.{u} Λ) f).obj F)
        ((pullbackPushforwardAdjunction (ModuleCat.{u} Λ) f).homEquiv _ _
          ((pullbackFreeOnOpenIso Λ f U).hom ≫ g)) =
      freeModuleYonedaSheafSectionsEquivOfRing (Opens.grothendieckTopology Y) Λ
        ((Opens.map f).obj U) F g :=
  -- The topological adjunction is the continuous functor adjunction for `Opens.map f`.
  freeModuleYonedaSheafSectionsEquivOfRing_homEquiv_pullbackFreeModuleYonedaSheafIso_hom_comp
    (Opens.grothendieckTopology X) Λ (Opens.grothendieckTopology Y) (Opens.map f) g

variable (X) in
/-- The free sheaf on the empty set is zero. -/
lemma isZero_freeOnOpen_bot : IsZero (freeOnOpen Λ (⊥ : Opens X)) := by
  rw [IsZero.iff_id_eq_zero]
  let P : X.Sheaf (ModuleCat.{u} Λ) := freeOnOpen Λ (⊥ : Opens X)
  have hP : Subsingleton (P.obj.obj (op ⊥)) :=
    ModuleCat.subsingleton_of_isZero (TopCat.Sheaf.isTerminalOfEmpty P).isZero
  exact (freeModuleYonedaSheafSectionsEquivOfRing (Opens.grothendieckTopology X) Λ ⊥ P).injective
    (hP.elim _ _)

/-- The free sheaves on the members of a basis of open sets form a strong generator of the category
of sheaves of modules. -/
theorem isStrongGenerator_freeOnOpen_of_isBasis {ι : Type*} {B : ι → Opens X}
    (hB : Opens.IsBasis (Set.range B)) :
    (ObjectProperty.ofObj fun i ↦
      freeOnOpen Λ (B i)).IsStrongGenerator := by
  have hS : (ObjectProperty.ofObj fun i ↦
    freeOnOpen Λ (B i)).IsSeparating :=
      fun F G f g h ↦ by
    refine ObjectProperty.hom_ext _ (TopCat.Sheaf.hom_ext _ _ hB fun i ↦ ?_)
    ext s
    let e := freeModuleYonedaSheafSectionsEquivOfRing (Opens.grothendieckTopology X) Λ (B i) F
    have he := congrArg
      (freeModuleYonedaSheafSectionsEquivOfRing (Opens.grothendieckTopology X) Λ (B i) G)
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
    IsFinitelyPresentable.{u} (freeOnOpen Λ U) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun I _ _ ↦ ?_⟩
  have := TauCeti.Topology.preservesColimitsOfShape_sheafSections_moduleCat Λ hU hU' I
  exact preservesColimitsOfShape_of_natIso
    (TauCeti.CategoryTheory.freeModuleYonedaSheafCorepresentableBy
      (Opens.grothendieckTopology X) Λ U).toIso.symm

/-- On a space with a basis of quasi-compact open sets, the free sheaves on the quasi-compact open
sets form a strong generator of the category of sheaves of modules. -/
theorem isStrongGenerator_freeOnOpen :
    (ObjectProperty.ofObj fun U : {U : Opens X // IsCompact (U : Set X)} ↦
      freeOnOpen Λ U.val).IsStrongGenerator :=
  isStrongGenerator_freeOnOpen_of_isBasis Λ (B := Subtype.val) (by
    rw [Subtype.range_val_subtype]
    exact PrespectralSpace.isBasis_opens X)

variable [QuasiSeparatedSpace X]

/-- On a quasi-separated space with a basis of quasi-compact open sets, the free sheaves on the
quasi-compact open sets are finitely presentable. -/
lemma ofObj_freeOnOpen_le_isFinitelyPresentable :
    (ObjectProperty.ofObj fun U : {U : Opens X // IsCompact (U : Set X)} ↦
      freeOnOpen Λ U.val) ≤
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
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)))⟩
  have h := ofObj_freeOnOpen_le_isFinitelyPresentable Λ (X := X)
  rw [ObjectProperty.isFinitelyPresentable_eq_isCardinalPresentable] at h
  exact (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator _ _).2
    ⟨_, inferInstance, isStrongGenerator_freeOnOpen Λ, h⟩

end Prespectral

end TopCat.Sheaf
