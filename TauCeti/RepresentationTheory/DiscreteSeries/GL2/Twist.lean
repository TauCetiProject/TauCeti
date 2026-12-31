/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.GL2.GKModule
public import TauCeti.RepresentationTheory.GKModule.Twist.AbsDet

/-!
# Twisting the discrete series of `GL₂(ℝ)` by a power of `|det|`

The twist of the `(𝔤𝔩₂(ℂ), O(2))`-module `D_k(μ)` by `|det| ^ s` is `D_k(μ + 2s)`: the trace of the
identity matrix is `2`, so the central scalar moves by `2s`, and nothing else changes. In particular
`D_k(μ)` is the twist by `|det| ^ (μ / 2)` of `D_k(0)`, on which the positive scalar matrices act
trivially.

## Main definitions

* `TauCeti.discreteSeriesTwistHom k μ s`: the isomorphism from `D_k(μ) ⊗ |det| ^ s` to
  `D_k(μ + 2s)` that preserves the coordinates in the weight vectors.

## Main results

* `TauCeti.discreteSeriesTwistHom_bijective`: it is an isomorphism.
* `TauCeti.exists_bijective_twist_discreteSeriesGKModule_zero`: `D_k(μ)` is a twist of `D_k(0)`.
-/

public section

noncomputable section

open LieAlgebra Matrix

namespace TauCeti

open CompactWeightModule LieCharacterTwist

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] isLieAbelian_of_commRing

variable (k : ℕ) (μ s : ℂ)

/-- The change of central scalar on `D_k(μ)`: the identity on coordinates. -/
private def discreteSeriesScalarEquiv (μ μ' : ℂ) : discreteSeries k μ ≃ₗ[ℂ] discreteSeries k μ' :=
  ((equivFinsupp (k : ℂ) μ).trans (equivFinsupp (k : ℂ) μ').symm).ofSubmodules _ _ <| by
    ext v
    simp [Submodule.map_equiv_eq_comap_symm, mem_discreteSeries_iff]

private theorem equivFinsupp_discreteSeriesScalarEquiv (μ μ' : ℂ) (v : discreteSeries k μ) :
    equivFinsupp (k : ℂ) μ' (discreteSeriesScalarEquiv k μ μ' v) = equivFinsupp (k : ℂ) μ v := by
  rw [discreteSeriesScalarEquiv, LinearEquiv.ofSubmodules_apply]
  simp

/-- The action of `O(2)` does not see the central scalar. -/
private theorem equivFinsupp_orthogonalRep (μ μ' : ℂ) (g : orthogonalGroup (Fin 2) ℝ)
    {v : CompactWeightModule (k : ℂ) μ} {v' : CompactWeightModule (k : ℂ) μ'}
    (h : equivFinsupp (k : ℂ) μ v = equivFinsupp (k : ℂ) μ' v') :
    equivFinsupp (k : ℂ) μ (orthogonalRep (k : ℂ) μ g v) =
      equivFinsupp (k : ℂ) μ' (orthogonalRep (k : ℂ) μ' g v') := by
  rw [← sum_smul_weightVector v, ← sum_smul_weightVector v', h]
  simp

/-- **The twist of `D_k(μ)` by `|det| ^ s` is `D_k(μ + 2s)`**: the map that preserves the
coordinates in the weight vectors, which is an isomorphism of `(𝔤𝔩₂(ℂ), O(2))`-modules by
`TauCeti.discreteSeriesTwistHom_bijective`. -/
def discreteSeriesTwistHom :
    ((discreteSeriesGKModule k μ).twist (GKModule.absDetPairCharacter (Fin 2) (.ofAdd s))).Hom
      (discreteSeriesGKModule k (μ + 2 * s)) where
  toLieModuleHom :=
    { toLinearMap := (discreteSeriesScalarEquiv k μ (μ + 2 * s)).toLinearMap.comp
        (LieCharacterTwist.linearEquiv _ _).toLinearMap
      map_lie' := fun {x v} ↦ Subtype.ext <| (equivFinsupp (k : ℂ) (μ + 2 * s)).injective <| by
        have hx : compactCoordOne x = x.trace / 2 := by
          rw [compactCoordOne_apply, trace_fin_two]
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, LieCharacterTwist.linearEquiv_apply,
          equivFinsupp_discreteSeriesScalarEquiv, LieSubmodule.coe_bracket, equivFinsupp_lie,
          ofTwist_lie, LieSubmodule.coe_add, LieSubmodule.coe_smul, map_add, map_smul,
          compactRep_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, hx,
          GKModule.toLieCharacter_absDetPairCharacter_apply, toAdd_ofAdd]
        module }
  map_ρ g v := Subtype.ext <| (equivFinsupp (k : ℂ) (μ + 2 * s)).injective <| by
    simp only [LieModuleHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LieCharacterTwist.linearEquiv_apply,
      equivFinsupp_discreteSeriesScalarEquiv, GKModule.ofTwist_twist_ρ,
      GKModule.toMonoidHom_absDetPairCharacter, one_apply, Units.val_one, one_smul,
      discreteSeriesGKModule_ρ_apply_coe]
    exact equivFinsupp_orthogonalRep k _ _ g (equivFinsupp_discreteSeriesScalarEquiv k _ _ _).symm

/-- The isomorphism `D_k(μ) ⊗ |det| ^ s ≅ D_k(μ + 2s)` preserves the coordinates in the weight
vectors. -/
@[simp]
theorem equivFinsupp_discreteSeriesTwistHom (v) :
    equivFinsupp (k : ℂ) (μ + 2 * s) (discreteSeriesTwistHom k μ s v) =
      equivFinsupp (k : ℂ) μ (ofTwist v : discreteSeries k μ) := by
  rw [discreteSeriesTwistHom, GKModule.Hom.coe_mk]
  refine (equivFinsupp_discreteSeriesScalarEquiv k μ (μ + 2 * s)
    (LieCharacterTwist.linearEquiv _ _ v)).trans ?_
  rw [LieCharacterTwist.linearEquiv_apply]

theorem discreteSeriesTwistHom_bijective : Function.Bijective (discreteSeriesTwistHom k μ s) := by
  rw [discreteSeriesTwistHom, GKModule.Hom.coe_mk]
  exact ((LieCharacterTwist.linearEquiv _ _).trans
    (discreteSeriesScalarEquiv k μ (μ + 2 * s))).bijective

/-- `D_k(μ)` is the twist by `|det| ^ (μ / 2)` of `D_k(0)`, on which the positive scalar matrices
act trivially. -/
theorem exists_bijective_twist_discreteSeriesGKModule_zero :
    ∃ φ : ((discreteSeriesGKModule k 0).twist
        (GKModule.absDetPairCharacter (Fin 2) (.ofAdd (μ / 2)))).Hom (discreteSeriesGKModule k μ),
      Function.Bijective φ := by
  have key (ν : ℂ) (h : 0 + 2 * (μ / 2) = ν) : ∃ φ : ((discreteSeriesGKModule k 0).twist
      (GKModule.absDetPairCharacter (Fin 2) (.ofAdd (μ / 2)))).Hom (discreteSeriesGKModule k ν),
      Function.Bijective φ := by
    subst h
    exact ⟨_, discreteSeriesTwistHom_bijective k 0 (μ / 2)⟩
  exact key μ (by ring)

end TauCeti
