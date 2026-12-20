/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.Milnor
public import TauCeti.Algebra.Category.ModuleCat.Tower.Milnor.Naturality
import all TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.Milnor

/-!
# Naturality of Tate's inverse-limit sequence

A map of coefficient towers induces a commutative square for the injection of
`lim¹ Hⁿ(G, Xᵢ)` into `Hⁿ⁺¹(G, lim Xᵢ)`. Together with `cohomologyToLim_naturality`
this makes Tate's short exact sequence natural even when the preceding cohomology
tower fails the Mittag-Leffler condition.

The comparison with `TauCeti.ComplexTower.limOneToHomology_naturality` uses two
squares, one for forgetting topology levelwise and one for passing to the limit
of homogeneous cochains. Neither comparison requires discrete coefficients.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopRep

namespace TauCeti.ContinuousCohomology

universe u v

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y : ℕᵒᵖ ⥤ TopRep.{v} R G}

local notation "U" => forget₂ (TopModuleCat R) (ModuleCat R)
local notation "C" => ContinuousCohomology.homogeneousCochainsFunctor R G ⋙
  Functor.mapHomologicalComplex U (ComplexShape.up ℕ)

/-- The homology comparison for forgetting topology intertwines the continuous cohomology
map induced by `g` with the homology map of the underlying cochain map. -/
theorem coeffMap_commSq {A B : TopRep.{v} R G} (g : A ⟶ B) (n : ℕ) :
    CommSq ((U).map ((continuousCohomologyFunctor _ _ n).map g))
      ((A.homogeneousCochains.sc n).mapHomologyIso U).inv
      ((B.homogeneousCochains.sc n).mapHomologyIso U).inv
      (HomologicalComplex.homologyMap ((C).map g) n) := by
  have h := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ n).map
      ((ContinuousCohomology.homogeneousCochainsFunctor R G).map g)) U
  -- `h` matches the goal by definition: `(continuousCohomologyFunctor _ _ n).map g` is the
  -- `ShortComplex.homologyMap` of `(shortComplexFunctor _ _ n).map` applied to the cochain map of
  -- `g`, since the functor is a composite with `homologyFunctor` and
  -- `HomologicalComplex.homologyMap` unfolds to `ShortComplex.homologyMap`.
  exact ⟨h⟩

/-- Forgetting topology before taking cohomology commutes with a change of coefficient
tower under the canonical homology comparison. -/
@[reassoc]
theorem cochainTowerHomologyIso_inv_naturality (f : X ⟶ Y) (n : ℕ) :
    Functor.whiskerRight f (continuousCohomologyFunctor R G n ⋙ U) ≫
        (cochainTowerHomologyIso Y n).inv =
      (cochainTowerHomologyIso X n).inv ≫
        Functor.whiskerRight (Functor.whiskerRight f C)
          (HomologicalComplex.homologyFunctor _ _ n) := by
  ext i : 2
  simp only [NatTrans.comp_app, cochainTowerHomologyIso_inv_app]
  exact (coeffMap_commSq (f.app i) n).w

/-- The comparison of cochains on the limit with the limit of cochains is natural
in the coefficient tower. -/
@[reassoc]
theorem cochainLimitIso_hom_naturality (f : X ⟶ Y) :
    (C).map (limMap f) ≫ (cochainLimitIso Y).hom =
      (cochainLimitIso X).hom ≫ ComplexTower.limComplexMap (Functor.whiskerRight f C) := by
  apply (cochainTower Y).isLimitLimComplexCone.hom_ext
  rintro ⟨i⟩
  erw [ComplexTower.limComplexCone_π_app, Category.assoc, Category.assoc,
    cochainLimitIso_hom_comp_π, ComplexTower.limComplexMap_comp_π,
    cochainLimitIso_hom_comp_π_assoc]
  exact ((C).map_commSq ⟨limMap_π f (op i)⟩).w

/-- The comparison of continuous cohomology with homology of the limit complex
intertwines the two maps induced by a morphism of towers. -/
theorem limitCohomologyEquiv_naturality (f : X ⟶ Y) (n : ℕ)
    (x : continuousCohomology n (limit X)) :
    limitCohomologyEquiv Y n ((continuousCohomologyFunctor _ _ n).map (limMap f) x) =
      HomologicalComplex.homologyMap
        (ComplexTower.limComplexMap (Functor.whiskerRight f C)) n
        (limitCohomologyEquiv X n x) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℕ) n
  have h := H.map_commSq ⟨cochainLimitIso_hom_naturality f⟩
  have sq := (coeffMap_commSq (limMap f) n).vert_comp h
  exact congrArg (fun g ↦ g.hom x) sq.w

variable [∀ i, DiscreteTopology (X.obj i).V] [∀ i, DiscreteTopology (Y.obj i).V]
  (hX : ∀ i, Continuous fun p : G × (X.obj i).V ↦ (X.obj i).ρ p.1 p.2)
  (hY : ∀ i, Continuous fun p : G × (Y.obj i).V ↦ (Y.obj i).ρ p.1 p.2)
  (hπ : ∀ i : ℕ, Function.Surjective (X.map (homOfLE (Nat.le_succ i)).op).hom)
  (hτ : ∀ i : ℕ, Function.Surjective (Y.map (homOfLE (Nat.le_succ i)).op).hom)

/-- The injection from the first derived limit in Tate's inverse-limit sequence is
natural in maps of surjective towers of discrete coefficients with continuous action. -/
theorem limOneToCohomology_naturality (f : X ⟶ Y) (n : ℕ) :
    ((continuousCohomologyFunctor _ _ (n + 1)).map (limMap f)).hom.toLinearMap ∘ₗ
        limOneToCohomology X hX hπ n =
      limOneToCohomology Y hY hτ n ∘ₗ ModuleTower.limOneMap
        (Functor.whiskerRight f (continuousCohomologyFunctor R G n ⋙ U)) := by
  apply LinearMap.ext
  intro x
  apply (limitCohomologyEquiv Y (n + 1)).injective
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    limitCohomologyEquiv_naturality, limOneToCohomology, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, ModuleTower.limOneEquivOfIso_symm_apply]
  have h := ComplexTower.limOneToHomology_naturality (Functor.whiskerRight f C)
    (cochainTower_shift_surjective X hX hπ) (cochainTower_shift_surjective Y hY hτ)
    (i := n) (j := n + 1) rfl
  have e := congrArg ModuleTower.limOneMap (cochainTowerHomologyIso_inv_naturality f n)
  simp only [ModuleTower.limOneMap_comp] at e
  rw [← LinearMap.comp_apply, h, LinearMap.comp_apply]
  exact congrArg _ (LinearMap.congr_fun e.symm x)

end TauCeti.ContinuousCohomology
