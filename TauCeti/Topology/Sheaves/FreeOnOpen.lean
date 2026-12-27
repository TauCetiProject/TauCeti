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
public import TauCeti.CategoryTheory.Sites.FreeYoneda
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

* `TopCat.Sheaf.freeOnOpen`: the free sheaf of `Λ`-modules on an open set, as a functor.
* `TopCat.Sheaf.freeOnOpenEquiv`: morphisms from the free sheaf on `U` to `F` are the sections of
  `F` over `U`.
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

variable (Λ : Type u) [Ring Λ] {X Y : TopCat.{u}}

variable (X) in
/-- The free sheaf of `Λ`-modules on an open set, as a functor of the open set. -/
noncomputable def freeOnOpen : Opens X ⥤ X.Sheaf (ModuleCat.{u} Λ) :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free Λ) ⋙
    presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)

/-- Morphisms from the free sheaf on `U` to `F` are the sections of `F` over `U`. -/
noncomputable def freeOnOpenEquiv (U : Opens X) (F : X.Sheaf (ModuleCat.{u} Λ)) :
    ((freeOnOpen Λ X).obj U ⟶ F) ≃ F.obj.obj (op U) :=
  (ModuleCat.adj Λ).freeYonedaSectionsEquiv (Opens.grothendieckTopology X) U F

/-- Composition with a morphism of sheaves applies this morphism to the section. -/
@[simp]
lemma freeOnOpenEquiv_comp {U : Opens X} {F G : X.Sheaf (ModuleCat.{u} Λ)}
    (f : (freeOnOpen Λ X).obj U ⟶ F) (g : F ⟶ G) :
    freeOnOpenEquiv Λ U G (f ≫ g) = g.hom.app (op U) (freeOnOpenEquiv Λ U F f) :=
  (ModuleCat.adj Λ).freeYonedaSectionsEquiv_naturality_right (Opens.grothendieckTopology X) f g

/-- Composition with the map of free sheaves given by an inclusion restricts the section.

This is no `simp` lemma: `simp` first evaluates the composite with `freeOnOpenEquiv_comp`. -/
lemma freeOnOpenEquiv_map_comp {U V : Opens X} (i : U ⟶ V) {F : X.Sheaf (ModuleCat.{u} Λ)}
    (f : (freeOnOpen Λ X).obj V ⟶ F) :
    freeOnOpenEquiv Λ U F ((freeOnOpen Λ X).map i ≫ f) =
      F.obj.map i.op (freeOnOpenEquiv Λ V F f) :=
  (ModuleCat.adj Λ).freeYonedaSectionsEquiv_naturality_left (Opens.grothendieckTopology X) i F f

/-- The morphism given by a section, followed by a morphism of sheaves, is given by the image of
the section. -/
@[simp]
lemma freeOnOpenEquiv_symm_comp {U : Opens X} {F G : X.Sheaf (ModuleCat.{u} Λ)}
    (s : F.obj.obj (op U)) (g : F ⟶ G) :
    (freeOnOpenEquiv Λ U F).symm s ≫ g = (freeOnOpenEquiv Λ U G).symm (g.hom.app (op U) s) := by
  rw [Equiv.eq_symm_apply, freeOnOpenEquiv_comp, Equiv.apply_symm_apply]

/-- The map of free sheaves given by an inclusion, followed by the morphism given by a section, is
given by the restriction of the section. -/
@[simp]
lemma freeOnOpen_map_comp_freeOnOpenEquiv_symm {U V : Opens X} (i : U ⟶ V)
    {F : X.Sheaf (ModuleCat.{u} Λ)} (s : F.obj.obj (op V)) :
    (freeOnOpen Λ X).map i ≫ (freeOnOpenEquiv Λ V F).symm s =
      (freeOnOpenEquiv Λ U F).symm (F.obj.map i.op s) := by
  rw [Equiv.eq_symm_apply, freeOnOpenEquiv_map_comp, Equiv.apply_symm_apply]

/-- The free sheaf on `U` corepresents the sections over `U`. -/
noncomputable def freeOnOpenCorepresentableBy (U : Opens X) :
    ((sheafSections (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).obj (op U) ⋙
      CategoryTheory.forget (ModuleCat.{u} Λ)).CorepresentableBy ((freeOnOpen Λ X).obj U) where
  homEquiv := freeOnOpenEquiv Λ U _
  homEquiv_comp g f := freeOnOpenEquiv_comp Λ f g

/-- The bijection of `freeOnOpenCorepresentableBy` is `freeOnOpenEquiv`. This is no `simp` lemma,
because `simp` first rewrites the type of sections on its left side. -/
lemma freeOnOpenCorepresentableBy_homEquiv {U : Opens X} {F : X.Sheaf (ModuleCat.{u} Λ)}
    (f : (freeOnOpen Λ X).obj U ⟶ F) :
    (freeOnOpenCorepresentableBy Λ U).homEquiv f = freeOnOpenEquiv Λ U F f :=
  (rfl)

/-- The inverse image of the free sheaf on `U` corepresents the sections over the preimage. -/
private noncomputable def pullbackCorepresentableBy (f : Y ⟶ X) (U : Opens X) :
    ((sheafSections (Opens.grothendieckTopology Y) (ModuleCat.{u} Λ)).obj
      (op ((Opens.map f).obj U)) ⋙ CategoryTheory.forget (ModuleCat.{u} Λ)).CorepresentableBy
        ((pullback (ModuleCat.{u} Λ) f).obj ((freeOnOpen Λ X).obj U)) where
  homEquiv := ((pullbackPushforwardAdjunction (ModuleCat.{u} Λ) f).homEquiv _ _).trans
    (freeOnOpenEquiv Λ U _)
  -- sections of the direct image over `U` are by definition sections over the preimage of `U`
  homEquiv_comp g h := (congrArg (freeOnOpenEquiv Λ U _)
    ((pullbackPushforwardAdjunction (ModuleCat.{u} Λ) f).homEquiv_naturality_right h g)).trans
      (freeOnOpenEquiv_comp Λ _ _)

/-- The inverse image of the free sheaf on `U` is the free sheaf on the preimage of `U`. -/
noncomputable def pullbackFreeOnOpenIso (f : Y ⟶ X) (U : Opens X) :
    (pullback (ModuleCat.{u} Λ) f).obj ((freeOnOpen Λ X).obj U) ≅
      (freeOnOpen Λ Y).obj ((Opens.map f).obj U) :=
  (pullbackCorepresentableBy Λ f U).uniqueUpToIso
    (freeOnOpenCorepresentableBy Λ ((Opens.map f).obj U))

/-- Under `pullbackFreeOnOpenIso`, a section `s` of `F` over the preimage of `U` corresponds to `s`
as a section over `U` of the direct image of `F`.

This is no `simp` lemma: `simp` rewrites the type of sections of the direct image on its left
side. -/
lemma freeOnOpenEquiv_homEquiv_pullbackFreeOnOpenIso_hom_comp (f : Y ⟶ X) {U : Opens X}
    {F : Y.Sheaf (ModuleCat.{u} Λ)} (g : (freeOnOpen Λ Y).obj ((Opens.map f).obj U) ⟶ F) :
    freeOnOpenEquiv Λ U ((pushforward (ModuleCat.{u} Λ) f).obj F)
        ((pullbackPushforwardAdjunction (ModuleCat.{u} Λ) f).homEquiv _ _
          ((pullbackFreeOnOpenIso Λ f U).hom ≫ g)) =
      freeOnOpenEquiv Λ ((Opens.map f).obj U) F g := by
  rw [← freeOnOpenCorepresentableBy_homEquiv]
  -- the left side is by definition the bijection of the private `pullbackCorepresentableBy`
  exact (pullbackCorepresentableBy Λ f U).homEquiv_uniqueUpToIso_hom_comp _ g

variable (X) in
/-- The constant sheaf with value `Λ` corepresents the global sections. -/
private noncomputable def constantSheafCorepresentableBy :
    ((sheafSections (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).obj (op ⊤) ⋙
      CategoryTheory.forget (ModuleCat.{u} Λ)).CorepresentableBy
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).obj
          (ModuleCat.of Λ Λ)) where
  homEquiv := ((constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)
      (isTerminalTop (α := Opens X))).homEquiv _ _).trans
    (ModuleCat.homEquiv.trans (LinearMap.ringLmapEquivSelf Λ ℕ _).toEquiv)
  homEquiv_comp g h := by
    rw [Equiv.trans_apply, Adjunction.homEquiv_naturality_right]
    -- both sides are the value at `1` of the same composite of linear maps
    rfl

variable (X) in
/-- The free sheaf on the whole space is the constant sheaf with value `Λ`. -/
noncomputable def freeOnOpenTopIso :
    (freeOnOpen Λ X).obj ⊤ ≅
      (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ) :=
  (freeOnOpenCorepresentableBy Λ ⊤).uniqueUpToIso (constantSheafCorepresentableBy Λ X)

/-- Under `freeOnOpenTopIso`, a morphism from the constant sheaf `Λ` corresponds to the image of
`1` in the global sections.

This is no `simp` lemma: `simp` first evaluates the composite with `freeOnOpenEquiv_comp`. -/
lemma freeOnOpenEquiv_freeOnOpenTopIso_hom_comp {F : X.Sheaf (ModuleCat.{u} Λ)}
    (g : (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).obj
      (ModuleCat.of Λ Λ) ⟶ F) :
    freeOnOpenEquiv Λ ⊤ F ((freeOnOpenTopIso Λ X).hom ≫ g) =
      ((constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)
        (isTerminalTop (α := Opens X))).homEquiv _ _ g).hom (1 : Λ) := by
  rw [← freeOnOpenCorepresentableBy_homEquiv]
  -- the right side is by definition the bijection of the private `constantSheafCorepresentableBy`
  exact (freeOnOpenCorepresentableBy Λ ⊤).homEquiv_uniqueUpToIso_hom_comp
    (constantSheafCorepresentableBy Λ X) g

variable (X) in
/-- The free sheaf on the empty set is zero. -/
lemma isZero_freeOnOpen_bot : IsZero ((freeOnOpen Λ X).obj ⊥) := by
  rw [IsZero.iff_id_eq_zero]
  have := ModuleCat.subsingleton_of_isZero
    (((freeOnOpen Λ X).obj ⊥).isTerminalOfEmpty.isZero)
  exact (freeOnOpenEquiv Λ ⊥ _).injective (Subsingleton.elim _ _)

/-- The free sheaves on the members of a basis of open sets form a strong generator of the category
of sheaves of modules. -/
theorem isStrongGenerator_freeOnOpen_of_isBasis {ι : Type*} {B : ι → Opens X}
    (hB : Opens.IsBasis (Set.range B)) :
    (ObjectProperty.ofObj fun i ↦ (freeOnOpen Λ X).obj (B i)).IsStrongGenerator := by
  have hS : (ObjectProperty.ofObj fun i ↦ (freeOnOpen Λ X).obj (B i)).IsSeparating :=
      fun F G f g h ↦ by
    refine ObjectProperty.hom_ext _ (TopCat.Sheaf.hom_ext _ _ hB fun i ↦ ?_)
    ext s
    simpa using h _ ⟨i⟩ ((freeOnOpenEquiv Λ (B i) F).symm s)
  exact ObjectProperty.isStrongGenerator_iff.2 ⟨hS, fun _ _ i _ h ↦
    (hS.isDetecting.isIso_iff_of_mono i).2 h⟩

section Prespectral

variable [PrespectralSpace X]

/-- On a space with a basis of quasi-compact open sets, the free sheaf on a quasi-compact and
quasi-separated open set is finitely presentable. -/
theorem isFinitelyPresentable_freeOnOpen {U : Opens X} (hU : IsCompact (U : Set X))
    (hU' : IsQuasiSeparated (U : Set X)) :
    IsFinitelyPresentable.{u} ((freeOnOpen Λ X).obj U) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun I _ _ ↦ ?_⟩
  have := TauCeti.Topology.preservesColimitsOfShape_sheafSections_moduleCat Λ hU hU' I
  exact preservesColimitsOfShape_of_natIso (freeOnOpenCorepresentableBy Λ U).toIso.symm

/-- On a space with a basis of quasi-compact open sets, the free sheaves on the quasi-compact open
sets form a strong generator of the category of sheaves of modules. -/
theorem isStrongGenerator_freeOnOpen :
    (ObjectProperty.ofObj fun U : {U : Opens X // IsCompact (U : Set X)} ↦
      (freeOnOpen Λ X).obj U.val).IsStrongGenerator :=
  isStrongGenerator_freeOnOpen_of_isBasis Λ (B := Subtype.val) (by
    rw [Subtype.range_val_subtype]
    exact PrespectralSpace.isBasis_opens X)

variable [QuasiSeparatedSpace X]

/-- On a quasi-separated space with a basis of quasi-compact open sets, the free sheaves on the
quasi-compact open sets are finitely presentable. -/
lemma ofObj_freeOnOpen_le_isFinitelyPresentable :
    (ObjectProperty.ofObj fun U : {U : Opens X // IsCompact (U : Set X)} ↦
      (freeOnOpen Λ X).obj U.val) ≤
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
