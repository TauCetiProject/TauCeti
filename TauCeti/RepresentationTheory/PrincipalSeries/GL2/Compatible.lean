/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GL2.CompactWeight.Compatible
public import TauCeti.RepresentationTheory.GL2.CompactWeight.WeightSpace.Compatible
public import TauCeti.RepresentationTheory.PrincipalSeries.GL2.GKModule
public import TauCeti.Topology.Algebra.Matrix.OrthogonalGroup.FinTwo

/-!
# Compatibility of the principal series of `GL₂(ℝ)`

The `(𝔤𝔩₂(ℂ), O(2))`-module of the principal series, `TauCeti.principalSeriesGKModule ε δ k μ`, is a
submodule of the twist of the module of all compact weights by the character `det^δ` of `O(2)`. This
character is locally constant, so the action of `O(2)` is smooth, with differential the action of
`Lie O(2) ⊆ 𝔤𝔩₂(ℂ)`.

## Main results

* `TauCeti.isCompatible_principalSeriesGKModule`: the principal series is a compatible
  `(𝔤𝔩₂(ℂ), O(2))`-module.
* `TauCeti.hasCompactWeights_principalSeriesGKModule`: it is spanned by its compact weight
  spaces, on which `H_c` acts by the weight.
* `TauCeti.GKModule.weightVector_mem_compactWeightSpace_principalSeriesGKModule`: `v_ℓ` has compact
  weight `ℓ`.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, in *Motives*, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 398–400.
-/

public section

open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

namespace TauCeti

/-- **The principal series is a compatible `(𝔤𝔩₂(ℂ), O(2))`-module**, for all parameters: the action
of `O(2)` is smooth with differential the action of `Lie O(2) ⊆ 𝔤𝔩₂(ℂ)`. -/
theorem isCompatible_principalSeriesGKModule (ε δ : ZMod 2) (k μ : ℂ) :
    (principalSeriesGKModule ε δ k μ).IsCompatible (orthogonalLieInclusion (Fin 2)) :=
  CompactWeightModule.isCompatible_of_coe_ρ_apply_eq principalSeriesGKModule_ρ_apply_coe

/-- **The principal series has compact weights**: it is spanned by its compact
weight spaces, and `H_c` acts on that of weight `ℓ` by `ℓ`. -/
theorem hasCompactWeights_principalSeriesGKModule (ε δ : ZMod 2) (k μ : ℂ) :
    (principalSeriesGKModule ε δ k μ).HasCompactWeights :=
  (isCompatible_principalSeriesGKModule ε δ k μ).hasCompactWeights

/-- The weight vector `v_ℓ` of the principal series has compact weight `ℓ`. -/
theorem GKModule.weightVector_mem_compactWeightSpace_principalSeriesGKModule {ε δ : ZMod 2}
    {k μ : ℂ} {ℓ : ℤ} (hℓ : ℓ ∈ principalSeriesWeights ε) :
    (⟨CompactWeightModule.weightVector k μ ℓ, weightVector_mem_principalSeries hℓ⟩ :
      principalSeries ε k μ) ∈ (principalSeriesGKModule ε δ k μ).compactWeightSpace ℓ :=
  CompactWeightModule.weightVector_mem_compactWeightSpace principalSeriesGKModule_ρ_apply_coe _

end TauCeti
