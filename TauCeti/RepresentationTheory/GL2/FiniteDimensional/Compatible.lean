/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GL2.CompactWeight.Compatible
public import TauCeti.RepresentationTheory.GL2.CompactWeight.WeightSpace.Compatible
public import TauCeti.RepresentationTheory.GL2.FiniteDimensional.Basic
public import TauCeti.Topology.Algebra.Matrix.OrthogonalGroup.FinTwo

/-!
# Compatibility of the finite-dimensional `(𝔤𝔩₂(ℂ), O(2))`-modules

The irreducible finite-dimensional `(𝔤𝔩₂(ℂ), O(2))`-module `TauCeti.gl2FiniteGKModule n δ μ` is a
submodule of the twist of the module of all compact weights by the character `det^δ` of `O(2)`. This
character is locally constant, so the action of `O(2)` is smooth, with differential the action of
`Lie O(2) ⊆ 𝔤𝔩₂(ℂ)`.

## Main results

* `TauCeti.isCompatible_gl2FiniteGKModule`: `TauCeti.gl2FiniteGKModule n δ μ` is compatible.
* `TauCeti.hasCompactWeights_gl2FiniteGKModule`: it is spanned by its compact weight spaces, on
  which `H_c` acts by the weight.
* `TauCeti.GKModule.weightVector_mem_compactWeightSpace_gl2FiniteGKModule`: `v_ℓ` has compact
  weight `ℓ`.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, in *Motives*, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 398–400.
* The compatibility statements follow the formal template of
  `TauCeti.RepresentationTheory.PrincipalSeries.GL2.Compatible`.
-/

public section

open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

namespace TauCeti

/-- **`TauCeti.gl2FiniteGKModule n δ μ` is a compatible `(𝔤𝔩₂(ℂ), O(2))`-module**: the action of
`O(2)` is smooth with differential the action of `Lie O(2) ⊆ 𝔤𝔩₂(ℂ)`. -/
theorem isCompatible_gl2FiniteGKModule (n : ℕ) (δ : ZMod 2) (μ : ℂ) :
    (gl2FiniteGKModule n δ μ).IsCompatible (orthogonalLieInclusion (Fin 2)) :=
  CompactWeightModule.isCompatible_of_coe_ρ_apply_eq gl2FiniteGKModule_ρ_apply_coe

/-- **`TauCeti.gl2FiniteGKModule n δ μ` has compact weights**: it is spanned by its compact
weight spaces, and `H_c` acts on that of weight `ℓ` by `ℓ`. -/
theorem hasCompactWeights_gl2FiniteGKModule (n : ℕ) (δ : ZMod 2) (μ : ℂ) :
    (gl2FiniteGKModule n δ μ).HasCompactWeights :=
  (isCompatible_gl2FiniteGKModule n δ μ).hasCompactWeights

/-- The weight vector `v_ℓ` of `TauCeti.gl2FiniteGKModule n δ μ` has compact weight `ℓ`. -/
theorem GKModule.weightVector_mem_compactWeightSpace_gl2FiniteGKModule {n : ℕ} {δ : ZMod 2} {μ : ℂ}
    {ℓ : ℤ} (hℓ : ℓ ∈ gl2FiniteWeights n) :
    (⟨CompactWeightModule.weightVector (-(n : ℂ)) μ ℓ, weightVector_mem_gl2FiniteModule hℓ⟩ :
      gl2FiniteModule n μ) ∈ (gl2FiniteGKModule n δ μ).compactWeightSpace ℓ :=
  CompactWeightModule.weightVector_mem_compactWeightSpace gl2FiniteGKModule_ρ_apply_coe _

end TauCeti
