/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.Milnor
public import TauCeti.Algebra.Category.ModuleCat.Tower.Milnor.Cofinal
import all TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.Milnor

/-!
# Cofinal reindexing of Tate's inverse-limit sequence

A cofinal monotone change of indices acts by restriction on the limit of cohomology
and by sums over successive blocks on its first derived limit. We compare both maps
of Tate's sequence with the coefficient map induced by `limit.pre`, the canonical
isomorphism from the original limit to the reindexed limit. The injection comparison
does not require the cohomology groups to be finite.

As in `TauCeti.ContinuousCohomology.limOneToCohomology_naturality`, the comparison
passes through homology of the limit complex of homogeneous cochains.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopRep

namespace TauCeti.ContinuousCohomology

universe u v

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (X : ℕᵒᵖ ⥤ TopRep.{v} R G) (φ : ℕ →o ℕ) (hφ : ∀ n, ∃ m, n ≤ φ m)

local notation "P" => φ.monotone.functor.op
local notation "U" => forget₂ (TopModuleCat R) (ModuleCat R)
local notation "C" => continuousCochainsFunctor R G ⋙
  Functor.mapHomologicalComplex U (ComplexShape.up ℕ)

/-- The projection of Tate's sequence commutes with restriction to a cofinal
subsequence, without any conditions on the coefficient transitions. -/
theorem cohomologyToLim_subsequence (n : ℕ) :
    cohomologyToLim (P ⋙ X) n ∘ₗ (coeffMap (limit.pre X P) n).hom.toLinearMap =
      ((cohomologyTower X n).limSubsequenceEquiv φ hφ).toLinearMap ∘ₗ
        cohomologyToLim X n := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext i
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, cohomologyToLim_apply,
    LinearEquiv.coe_toLinearMap, ModuleTower.coe_limSubsequenceEquiv_apply]
  have h := congrArg (fun g ↦ coeffMap g n) (limit.pre_π X P (op i))
  rw [coeffMap_comp] at h
  exact congrArg (fun g ↦ g.hom x) h

/-- The comparison between cochains of the limit and the limit of cochains
intertwines cofinal restriction on coefficients and on complexes. -/
@[reassoc]
theorem cochainLimitIso_hom_subsequence :
    (C).map (limit.pre X P) ≫ (cochainLimitIso (P ⋙ X)).hom =
      (cochainLimitIso X).hom ≫ ((cochainTower X).limComplexSubsequenceIso φ hφ).hom := by
  apply (cochainTower (P ⋙ X)).isLimitLimComplexCone.hom_ext
  rintro ⟨i⟩
  -- Reassociating the composite functors identifies the two reindexed cochain towers.
  erw [ComplexTower.limComplexCone_π_app, Category.assoc, Category.assoc,
    cochainLimitIso_hom_comp_π, ComplexTower.limComplexSubsequenceIso_hom_comp_π,
    cochainLimitIso_hom_comp_π]
  exact ((C).map_comp _ _).symm.trans (congrArg (C).map (limit.pre_π X P (op i)))

/-- The limit-cohomology comparison commutes with cofinal restriction. -/
theorem limitCohomologyEquiv_subsequence (n : ℕ) (x : continuousCohomology n (limit X)) :
    limitCohomologyEquiv (P ⋙ X) n (coeffMap (limit.pre X P) n x) =
      HomologicalComplex.homologyMap ((cochainTower X).limComplexSubsequenceIso φ hφ).hom n
        (limitCohomologyEquiv X n x) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℕ) n
  have h := H.map_commSq ⟨cochainLimitIso_hom_subsequence X φ hφ⟩
  have e := forget₂_map_coeffMap (limit.pre X P) n
  erw [← Category.assoc, ← Iso.comp_inv_eq] at e
  exact congrArg (fun g ↦ g.hom x) ((CommSq.mk e).vert_comp h).w

variable (hπ : ∀ i : ℕ, Function.Surjective (X.map (homOfLE (Nat.le_succ i)).op).hom)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hπ in
/-- Surjective coefficient transitions remain surjective after monotone reindexing. -/
theorem subsequence_transition_surjective (i : ℕ) :
    Function.Surjective ((P ⋙ X).map (homOfLE (Nat.le_succ i)).op).hom := by
  let T : ModuleTower R := X ⋙ toActionTopModFunc ⋙ Action.forget _ G ⋙ U
  have h : ∀ n, Function.Surjective (T.transition n) := by
    intro n
    rw [ModuleTower.transition_def]
    exact hπ n
  have e := T.transitionOfLE_surjective (fun n _ ↦ h n) (φ.monotone (Nat.le_succ i))
  rw [ModuleTower.transitionOfLE_def] at e
  exact e

variable [∀ i, DiscreteTopology (X.obj i).V]
  (hX : ∀ i, Continuous fun p : G × (X.obj i).V ↦ (X.obj i).ρ p.1 p.2)

local instance (i : ℕᵒᵖ) : DiscreteTopology ((P ⋙ X).obj i).V :=
  inferInstanceAs (DiscreteTopology (X.obj ((P).obj i)).V)

/-- The injection in Tate's sequence commutes with the cofinal equivalence on
`lim¹` of continuous cohomology, including for towers with repeated levels. -/
theorem limOneToCohomology_subsequence (n : ℕ) :
    (coeffMap (limit.pre X P) (n + 1)).hom.toLinearMap ∘ₗ limOneToCohomology X hX hπ n =
      limOneToCohomology (P ⋙ X) (fun i ↦ hX ((P).obj i))
        (subsequence_transition_surjective X φ hπ) n ∘ₗ
        ((cohomologyTower X n).limOneSubsequenceEquiv φ hφ).toLinearMap := by
  apply LinearMap.ext
  intro x
  apply (limitCohomologyEquiv (P ⋙ X) (n + 1)).injective
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    limitCohomologyEquiv_subsequence X φ hφ, limOneToCohomology,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    ModuleTower.limOneEquivOfIso_symm_apply]
  have h := (cochainTower X).limOneToHomology_subsequence φ hφ
    (cochainTower_shift_surjective X hX hπ) (i := n) (j := n + 1) rfl
  rw [← LinearMap.comp_apply, h, LinearMap.comp_apply]
  have e := ModuleTower.limOneSubsequenceEquiv_naturality φ hφ (cochainTowerHomologyIso X n).inv
  exact congrArg _ (LinearMap.congr_fun e x)

end TauCeti.ContinuousCohomology
