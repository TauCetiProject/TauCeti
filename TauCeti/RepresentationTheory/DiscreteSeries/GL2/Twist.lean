/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.GL2.GKModule
public import TauCeti.RepresentationTheory.GL2.CompactWeight.Twist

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

/-- **The twist of `D_k(μ)` by `|det| ^ s` is `D_k(μ + 2s)`**: the map that preserves the
coordinates in the weight vectors, which is an isomorphism of `(𝔤𝔩₂(ℂ), O(2))`-modules by
`TauCeti.discreteSeriesTwistHom_bijective`. -/
def discreteSeriesTwistHom :
    ((discreteSeriesGKModule k μ).twist (GKModule.absDetPairCharacter (Fin 2) (.ofAdd s))).Hom
      (discreteSeriesGKModule k (μ + 2 * s)) :=
  absDetTwistHomOfSupported (δ := 0) mem_discreteSeries_iff mem_discreteSeries_iff (by simp)
    (by simp)

/-- The isomorphism `D_k(μ) ⊗ |det| ^ s ≅ D_k(μ + 2s)` preserves the coordinates in the weight
vectors. -/
@[simp]
theorem equivFinsupp_discreteSeriesTwistHom (v) :
    equivFinsupp (k : ℂ) (μ + 2 * s) (discreteSeriesTwistHom k μ s v) =
      equivFinsupp (k : ℂ) μ (ofTwist v : discreteSeries k μ) := by
  rw [discreteSeriesTwistHom,
    equivFinsupp_absDetTwistHomOfSupported mem_discreteSeries_iff mem_discreteSeries_iff]

/-- **`D_k(μ) ⊗ |det| ^ s ≅ D_k(μ + 2s)`**: the morphism `TauCeti.discreteSeriesTwistHom k μ s` of
`(𝔤𝔩₂(ℂ), O(2))`-modules is bijective. -/
theorem discreteSeriesTwistHom_bijective : Function.Bijective (discreteSeriesTwistHom k μ s) := by
  rw [discreteSeriesTwistHom]
  exact absDetTwistHomOfSupported_bijective mem_discreteSeries_iff mem_discreteSeries_iff _ _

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
