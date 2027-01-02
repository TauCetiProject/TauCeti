/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.Milnor
public import TauCeti.Algebra.Category.ModuleCat.Tower.Milnor.Subsequence
-- The injection comparison unfolds limOneToCohomology, as in Naturality.
import all TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.Milnor
import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.Naturality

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

open _root_.ContinuousCohomology (homogeneousCochainsFunctor)

universe u v

section Monoid

variable {R : Type u} [Ring R] [TopologicalSpace R] {G : Type v} [Monoid G]

/-- Surjective coefficient transitions remain surjective after monotone reindexing. -/
theorem subsequence_transition_surjective (X : ℕᵒᵖ ⥤ TopRep.{v} R G) (φ : ℕ →o ℕ)
    (hπ : ∀ i : ℕ, Function.Surjective (X.map (homOfLE (Nat.le_succ i)).op).hom) (i : ℕ) :
    Function.Surjective ((φ.monotone.functor.op ⋙ X).map (homOfLE (Nat.le_succ i)).op).hom := by
  let T : ModuleTower R := X ⋙ toActionTopModFunc ⋙ Action.forget _ G ⋙
    forget₂ (TopModuleCat R) (ModuleCat R)
  -- Forgetting the action and topology preserves the underlying function.
  have hmap {a b : ℕᵒᵖ} (f : a ⟶ b) :
      Function.Surjective (T.map f).hom ↔ Function.Surjective (X.map f).hom := Iff.rfl
  have h : ∀ n, Function.Surjective (T.transition n) := by
    intro n
    rw [ModuleTower.transition_def, hmap]
    exact hπ n
  rw [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op, Monotone.functor_map_homOfLE,
    ← hmap, ← ModuleTower.transitionOfLE_def]
  exact T.transitionOfLE_surjective (fun n _ _ ↦ h n) _

end Monoid

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (X : ℕᵒᵖ ⥤ TopRep.{v} R G) (φ : ℕ →o ℕ) (hφ : ∀ n, ∃ m, n ≤ φ m)

local notation "P" => φ.monotone.functor.op
local notation "U" => forget₂ (TopModuleCat R) (ModuleCat R)
local notation "C" => homogeneousCochainsFunctor R G ⋙
  Functor.mapHomologicalComplex U (ComplexShape.up ℕ)

/-- The projection of Tate's sequence commutes with restriction to a cofinal
subsequence, without any conditions on the coefficient transitions. -/
theorem cohomologyToLim_subsequence (n : ℕ) :
    cohomologyToLim (P ⋙ X) n ∘ₗ
      ((continuousCohomologyFunctor _ _ n).map (limit.pre X P)).hom.toLinearMap =
      ((cohomologyTower X n).limSubsequenceEquiv φ hφ).toLinearMap ∘ₗ
        cohomologyToLim X n := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext i
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, cohomologyToLim_apply,
    LinearEquiv.coe_toLinearMap, ModuleTower.coe_limSubsequenceEquiv_apply]
  have h := congrArg (fun g ↦ (continuousCohomologyFunctor _ _ n).map g) (limit.pre_π X P (op i))
  rw [CategoryTheory.Functor.map_comp] at h
  rw [cohomologyToLim_apply]
  exact congrArg (fun g ↦ g.hom x) h

/-- The comparison between cochains of the limit and the limit of cochains
intertwines cofinal restriction on coefficients and on complexes. -/
@[reassoc]
theorem cochainLimitIso_hom_subsequence :
    (C).map (limit.pre X P) ≫ (cochainLimitIso (P ⋙ X)).hom =
      (cochainLimitIso X).hom ≫ ((cochainTower X).limComplexSubsequenceIso φ hφ).hom := by
  apply (cochainTower (P ⋙ X)).isLimitLimComplexCone.hom_ext
  rintro ⟨i⟩
  rw [ComplexTower.limComplexCone_π_app]
  -- Spell both comparisons with the same composite functor objects so that
  -- reassociation does not have to unfold homogeneous cochains or reindexing.
  let e (Y : ℕᵒᵖ ⥤ TopRep.{v} R G) : (C).obj (limit Y) ≅ (cochainTower Y).limComplex :=
    cochainLimitIso Y
  have proj (Y : ℕᵒᵖ ⥤ TopRep.{v} R G) (j : ℕ) :
      (e Y).hom ≫ (cochainTower Y).limComplexπ j = (C).map (limit.π Y (op j)) :=
    cochainLimitIso_hom_comp_π Y j
  let s : (cochainTower X).limComplex ≅ (cochainTower (P ⋙ X)).limComplex :=
    (cochainTower X).limComplexSubsequenceIso φ hφ
  have hπ : s.hom ≫ (cochainTower (P ⋙ X)).limComplexπ i = (cochainTower X).limComplexπ (φ i) :=
    (cochainTower X).limComplexSubsequenceIso_hom_comp_π φ hφ i
  -- Category.assoc cannot match the original mismatched intermediate objects.
  change ((C).map (limit.pre X P) ≫ (e (P ⋙ X)).hom) ≫ _ = ((e X).hom ≫ s.hom) ≫ _
  simp only [Category.assoc, proj, hπ, ← Functor.map_comp, limit.pre_π,
    Functor.op_obj, unop_op, Monotone.functor_obj]

/-- The limit-cohomology comparison commutes with cofinal restriction. -/
theorem limitCohomologyEquiv_subsequence (n : ℕ) (x : continuousCohomology n (limit X)) :
    limitCohomologyEquiv (P ⋙ X) n ((continuousCohomologyFunctor _ _ n).map (limit.pre X P) x) =
      HomologicalComplex.homologyMap ((cochainTower X).limComplexSubsequenceIso φ hφ).hom n
        (limitCohomologyEquiv X n x) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℕ) n
  have h := H.map_commSq ⟨cochainLimitIso_hom_subsequence X φ hφ⟩
  have sq := (coeffMap_commSq (limit.pre X P) n).vert_comp h
  exact congrArg (fun g ↦ g.hom x) sq.w

variable (hπ : ∀ i : ℕ, Function.Surjective (X.map (homOfLE (Nat.le_succ i)).op).hom)

variable [∀ i, DiscreteTopology (X.obj i).V]
  (hX : ∀ i, Continuous fun p : G × (X.obj i).V ↦ (X.obj i).ρ p.1 p.2)

local instance (i : ℕᵒᵖ) : DiscreteTopology ((P ⋙ X).obj i).V :=
  inferInstanceAs (DiscreteTopology (X.obj ((P).obj i)).V)

/-- The injection in Tate's sequence commutes with the cofinal equivalence on
`lim¹` of continuous cohomology, including for towers with repeated levels. -/
theorem limOneToCohomology_subsequence (n : ℕ) :
    ((continuousCohomologyFunctor _ _ (n + 1)).map (limit.pre X P)).hom.toLinearMap ∘ₗ
      limOneToCohomology X hX hπ n =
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
    (cochainTower_shift_surjective X hX hπ)
    (fun k ↦ ((cochainTower X).term k).subsequence_shift_surjective φ hφ
      (cochainTower_shift_surjective X hX hπ k)) (i := n) (j := n + 1) rfl
  rw [← LinearMap.comp_apply, h, LinearMap.comp_apply]
  have e := ModuleTower.limOneSubsequenceEquiv_naturality φ hφ (cochainTowerHomologyIso X n).inv
  exact congrArg _ (LinearMap.congr_fun e x)

end TauCeti.ContinuousCohomology
