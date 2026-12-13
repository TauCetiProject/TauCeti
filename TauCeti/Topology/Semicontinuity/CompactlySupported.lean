/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.Metrizable.Basic
import TauCeti.Topology.Semicontinuity.Approximation
import TauCeti.Topology.UrysohnsLemma

/-!
# Approximating a lower semicontinuous function by compactly supported functions

On a locally compact, `σ`-compact, pseudometrizable space, an `ℝ≥0∞`-valued lower semicontinuous
function is the pointwise supremum of an increasing sequence of compactly supported continuous
`ℝ≥0`-valued functions. This is the compactly supported version of
`LowerSemicontinuous.exists_boundedContinuous_monotone_iSup_eq`: the bounded continuous
approximations given there are multiplied by the increasing Urysohn cutoffs
`CompactExhaustion.exists_monotone_cutoff` along a compact exhaustion.

## Main results

* `LowerSemicontinuous.exists_compactlySupported_monotone_iSup_eq`: a lower semicontinuous
  `f : X → ℝ≥0∞` is the pointwise supremum of a monotone sequence in `C_c(X, ℝ≥0)`.
-/

public section

open Set TopologicalSpace
open scoped ENNReal NNReal CompactlySupported

variable {X : Type*} [TopologicalSpace X]

/-- On a locally compact, `σ`-compact, pseudometrizable space, a lower semicontinuous
`f : X → ℝ≥0∞` is the pointwise supremum of a monotone sequence of compactly supported
continuous `ℝ≥0`-valued functions. -/
theorem LowerSemicontinuous.exists_compactlySupported_monotone_iSup_eq [PseudoMetrizableSpace X]
    [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X] {f : X → ℝ≥0∞}
    (hf : LowerSemicontinuous f) :
    ∃ g : ℕ → C_c(X, ℝ≥0), Monotone g ∧ ∀ x, ⨆ n, (g n x : ℝ≥0∞) = f x := by
  let _ : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric X
  obtain ⟨u, hu_mono, hu_sup⟩ := hf.exists_boundedContinuous_monotone_iSup_eq
  let K := CompactExhaustion.choice X
  obtain ⟨ψ, hψ_cpt, -, hψ_mem, hψ_one, hψ_mono⟩ := K.exists_monotone_cutoff
  let g (n : ℕ) : C_c(X, ℝ≥0) := u n • (⟨ψ n, hψ_cpt n⟩ : C_c(X, ℝ)).nnrealPart
  have hg (n : ℕ) (x : X) : g n x = u n x * (ψ n x).toNNReal := by
    simp only [g, CompactlySupportedContinuousMap.smulc_apply,
      CompactlySupportedContinuousMap.nnrealPart_apply, CompactlySupportedContinuousMap.coe_mk,
      smul_eq_mul]
  have hg_le (n : ℕ) (x : X) : (g n x : ℝ≥0∞) ≤ u n x := by
    rw [hg, ENNReal.coe_le_coe]
    exact mul_le_of_le_one_right' (Real.toNNReal_le_one.2 (hψ_mem n x).2)
  refine ⟨g, fun m n hmn x ↦ ?_, fun x ↦ le_antisymm ?_ ?_⟩
  · rw [hg, hg]
    exact mul_le_mul' (ENNReal.coe_le_coe.1 (hu_mono hmn x))
      (Real.toNNReal_le_toNNReal (hψ_mono x hmn))
  · exact iSup_le fun n ↦ (hg_le n x).trans (hu_sup x ▸ le_iSup (fun n ↦ (u n x : ℝ≥0∞)) n)
  · obtain ⟨N, hN⟩ := K.exists_mem x
    rw [← hu_sup x]
    refine iSup_le fun n ↦ le_iSup_of_le (max n N) ?_
    rw [hg, hψ_one _ (K.subset (le_max_right n N) hN), Pi.one_apply, Real.toNNReal_one, mul_one]
    exact hu_mono (le_max_left n N) x
