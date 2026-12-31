/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.GL2.GKModule
public import TauCeti.RepresentationTheory.GL2.CompactWeight.Compatible
public import TauCeti.RepresentationTheory.GL2.CompactWeight.WeightSpace.Compatible

/-!
# Compatibility of the discrete series of `GL₂(ℝ)`

The `(𝔤𝔩₂(ℂ), O(2))`-module `D_k(μ)` is a submodule of the module of all compact weights, so its
action of `O(2)` is smooth, with differential the action of `Lie O(2) ⊆ 𝔤𝔩₂(ℂ)`: the derivative of
`r_θ v_ℓ = e^{iℓθ} v_ℓ` at `θ = 0` is `J v_ℓ = iℓ v_ℓ`.

## Main results

* `TauCeti.isCompatible_discreteSeriesGKModule`: `D_k(μ)` is a compatible `(𝔤𝔩₂(ℂ), O(2))`-module.
* `TauCeti.hasCompactWeights_discreteSeriesGKModule`: it is spanned by its compact weight spaces, on
  which `H_c` acts by the weight.
* `TauCeti.GKModule.weightVector_mem_compactWeightSpace_discreteSeriesGKModule`: `v_ℓ` has compact
  weight `ℓ`.
* `TauCeti.GKModule.finrank_compactWeightSpace_discreteSeriesGKModule`: the compact weights have
  multiplicity one.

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

/-- **`D_k(μ)` is a compatible `(𝔤𝔩₂(ℂ), O(2))`-module**, for every `k`, including the limit `k = 1`
of the discrete series: the action of `O(2)` is smooth with differential the action of
`Lie O(2) ⊆ 𝔤𝔩₂(ℂ)`. -/
theorem isCompatible_discreteSeriesGKModule (k : ℕ) (μ : ℂ) :
    (discreteSeriesGKModule k μ).IsCompatible (orthogonalLieInclusion (Fin 2)) :=
  CompactWeightModule.isCompatible_of_coe_ρ_apply_eq (δ := 0) (by simp)

/-- **The discrete series `D_k(μ)` has compact weights**: it is spanned by its compact
weight spaces, and `H_c` acts on that of weight `ℓ` by `ℓ`. -/
theorem hasCompactWeights_discreteSeriesGKModule (k : ℕ) (μ : ℂ) :
    (discreteSeriesGKModule k μ).HasCompactWeights :=
  (isCompatible_discreteSeriesGKModule k μ).hasCompactWeights

/-- The weight vector `v_ℓ` of `D_k(μ)` has compact weight `ℓ`. -/
theorem GKModule.weightVector_mem_compactWeightSpace_discreteSeriesGKModule {k : ℕ} {μ : ℂ} {ℓ : ℤ}
    (hℓ : ℓ ∈ discreteSeriesWeights k) :
    (⟨CompactWeightModule.weightVector (k : ℂ) μ ℓ, weightVector_mem_discreteSeries hℓ⟩ :
      discreteSeries k μ) ∈ (discreteSeriesGKModule k μ).compactWeightSpace ℓ :=
  CompactWeightModule.weightVector_mem_compactWeightSpace (δ := 0) (by simp) _

/-- **The compact weights of `D_k(μ)` have multiplicity one**, and they are the integers `ℓ` with
`|ℓ| ≥ k` and `ℓ ≡ k mod 2`. -/
theorem GKModule.finrank_compactWeightSpace_discreteSeriesGKModule (k : ℕ) (μ : ℂ) (ℓ : ℤ)
    [Decidable (ℓ ∈ discreteSeriesWeights k)] :
    Module.finrank ℂ ((discreteSeriesGKModule k μ).compactWeightSpace ℓ) =
      if ℓ ∈ discreteSeriesWeights k then 1 else 0 := by
  have hH {v : discreteSeries k μ} (hv : v ∈ (discreteSeriesGKModule k μ).compactWeightSpace ℓ) :
      (v : CompactWeightModule (k : ℂ) μ) =
        CompactWeightModule.equivFinsupp (k : ℂ) μ v ℓ •
          CompactWeightModule.weightVector (k : ℂ) μ ℓ := by
    refine CompactWeightModule.eq_smul_weightVector_of_lie_compactCartanH ?_
    simpa using congrArg Subtype.val
      ((hasCompactWeights_discreteSeriesGKModule k μ).lie_compactCartanH hv)
  split_ifs with h
  · refine finrank_eq_one_iff'.2 ⟨⟨_, weightVector_mem_compactWeightSpace_discreteSeriesGKModule h⟩,
      fun h0 ↦ CompactWeightModule.weightVector_ne_zero (k := (k : ℂ)) (μ := μ) ℓ
        (congrArg Subtype.val (congrArg Subtype.val h0)), fun w ↦
      ⟨CompactWeightModule.equivFinsupp (k : ℂ) μ (w : discreteSeries k μ) ℓ,
        Subtype.ext (Subtype.ext (hH w.property).symm)⟩⟩
  · have hbot : (discreteSeriesGKModule k μ).compactWeightSpace ℓ = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun v hv ↦ Subtype.ext ?_
      have hc : CompactWeightModule.equivFinsupp (k : ℂ) μ v ℓ = 0 := by
        by_contra hc
        exact h (mem_discreteSeriesWeights_of_equivFinsupp_ne_zero v.property hc)
      rw [hH hv, hc, zero_smul, LieSubmodule.coe_zero]
    rw [hbot, finrank_bot]

end TauCeti
