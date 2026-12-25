/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import TauCeti.Topology.Sheaves.Constructible.Colimits
public import TauCeti.Topology.Sheaves.FreeOnOpen

/-!
# Every sheaf of modules is a filtered colimit of constructible sheaves

Let `Λ` be a ring and `X` a quasi-compact and quasi-separated space with a basis of quasi-compact
open sets, for example a spectral space. Every sheaf of `Λ`-modules on `X` is a filtered colimit of
constructible sheaves, and the finitely presentable objects of the category of sheaves of
`Λ`-modules are constructible. The ring need not be noetherian.

## Main results

* `TopCat.Sheaf.isConstructible_freeOnOpen`: on a quasi-separated space, the free
  sheaf on a quasi-compact open set is constructible.
* `TopCat.Sheaf.isLocallyFinitelyPresentable`: on a quasi-separated space with a basis of
  quasi-compact open sets, the category of sheaves of modules is locally finitely presentable.
* `TopCat.Sheaf.isFinitelyPresentable_le_isConstructible`: on a quasi-compact and quasi-separated
  space with a basis of quasi-compact open sets, finitely presentable sheaves are constructible.
* `TopCat.Sheaf.ind_isConstructible`: on such a space, every sheaf of modules is a filtered colimit
  of constructible sheaves.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, Lemma 20.4.
-/

public section

open CategoryTheory Limits TopologicalSpace Topology Opposite

universe u

namespace TopCat.Sheaf

variable (Λ : Type u) [Ring Λ] {X : TopCat.{u}} [QuasiSeparatedSpace X]

/-- The free sheaf on a quasi-compact open set of a quasi-separated space is constructible. -/
theorem isConstructible_freeOnOpen {U : Opens X} (hU : IsCompact (U : Set X)) :
    ((freeOnOpen Λ X).obj U).IsConstructible := by
  have hc : Topology.IsConstructible (U : Set X) := hU.isConstructible U.isOpen
  have h₁ : ((freeOnOpen Λ X).obj U).IsFiniteConstantOn U := by
    refine isFiniteConstantOn_iff.2 ⟨ModuleCat.of Λ Λ, inferInstanceAs (Module.Finite Λ Λ),
      ⟨pullbackFreeOnOpenIso Λ _ U ≪≫ (freeOnOpen Λ _).mapIso (eqToIso ?_) ≪≫
        freeOnOpenTopIso Λ _⟩⟩
    ext y
    exact iff_of_true y.property (Opens.mem_top y)
  have h₂ : ((freeOnOpen Λ X).obj U).IsFiniteConstantOn (U : Set X)ᶜ := by
    refine isFiniteConstantOn_iff.2 (isFiniteConstant_iff.1 (isFiniteConstant_of_isZero
      ((isZero_freeOnOpen_bot Λ _).of_iso
        (pullbackFreeOnOpenIso Λ _ U ≪≫ (freeOnOpen Λ _).mapIso (eqToIso ?_)))))
    ext y
    exact iff_of_false y.property id
  refine isConstructible_iff.2 ⟨2, ![U, (U : Set X)ᶜ], Fin.forall_fin_two.2
    ⟨⟨hc, U.isOpen.isLocallyClosed⟩, hc.compl, U.isOpen.isClosed_compl.isLocallyClosed⟩, ?_, ?_,
    Fin.forall_fin_two.2 ⟨h₁, h₂⟩⟩
  · simp [_root_.Pairwise, Fin.forall_fin_two, Function.onFun, disjoint_compl_left,
      disjoint_compl_right]
  · exact Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 <| (em (x ∈ U)).elim
      (fun h ↦ ⟨0, h⟩) fun h ↦ ⟨1, h⟩

variable [PrespectralSpace X]

private lemma ofObj_freeOnOpen_le : (ObjectProperty.ofObj fun U : {U : Opens X //
    IsCompact (U : Set X)} ↦ (freeOnOpen Λ X).obj U.val) ≤
      isCardinalPresentable (X.Sheaf (ModuleCat.{u} Λ)) Cardinal.aleph0.{u} := by
  rintro _ ⟨U⟩
  exact isFinitelyPresentable_freeOnOpen Λ U.property
    (isQuasiSeparated_univ.of_subset (Set.subset_univ _))

omit [QuasiSeparatedSpace X] [PrespectralSpace X] in
private lemma hasColimitsOfSize : HasColimitsOfSize.{u, u} (X.Sheaf (ModuleCat.{u} Λ)) :=
  ⟨fun K _ ↦ inferInstanceAs (HasColimitsOfShape K
    (CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)))⟩

/-- On a quasi-separated space with a basis of quasi-compact open sets, the category of sheaves of
modules is locally finitely presentable. -/
instance isLocallyFinitelyPresentable :
    IsLocallyFinitelyPresentable.{u} (X.Sheaf (ModuleCat.{u} Λ)) :=
  have := hasColimitsOfSize Λ (X := X)
  (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator _ _).2
    ⟨_, inferInstance, isStrongGenerator_freeOnOpen Λ, ofObj_freeOnOpen_le Λ⟩

variable [CompactSpace X]

/-- On a quasi-compact and quasi-separated space with a basis of quasi-compact open sets, every
finitely presentable sheaf of modules is constructible. -/
theorem isFinitelyPresentable_le_isConstructible :
    ObjectProperty.isFinitelyPresentable.{u} (X.Sheaf (ModuleCat.{u} Λ)) ≤ IsConstructible := by
  have := hasColimitsOfSize Λ (X := X)
  rw [ObjectProperty.isFinitelyPresentable_eq_isCardinalPresentable]
  refine (IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable
    (isStrongGenerator_freeOnOpen Λ) (ofObj_freeOnOpen_le Λ)).trans_le ?_
  refine ObjectProperty.colimitsCardinalClosure_le _ _ (fun J _ hJ ↦ ?_) ?_
  · rw [hasCardinalLT_aleph0_iff, Arrow.finite_iff] at hJ
    obtain ⟨_⟩ := hJ
    exact .of_equivalence (FinCategory.equivAsType J)
  · rintro _ ⟨U⟩
    exact isConstructible_freeOnOpen Λ U.property

/-- On a quasi-compact and quasi-separated space with a basis of quasi-compact open sets, every
sheaf of modules is a filtered colimit of constructible sheaves. -/
theorem ind_isConstructible (F : X.Sheaf (ModuleCat.{u} Λ)) :
    ObjectProperty.ind.{u} IsConstructible F := by
  obtain ⟨J, _, _, ⟨p⟩⟩ := (isCardinalFilteredGenerator_isCardinalPresentable
    (X.Sheaf (ModuleCat.{u} Λ)) Cardinal.aleph0.{u}).exists_colimitsOfShape F
  exact ⟨J, inferInstance, isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u},
    p.toColimitPresentation, fun j ↦ isFinitelyPresentable_le_isConstructible Λ _
      (p.prop_diag_obj j)⟩

end TopCat.Sheaf
