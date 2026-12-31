/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Limits of parallel sums in `[0, ∞]`

The parallel sum `(x⁻¹ + y⁻¹)⁻¹` of `x` and `y`, seen as the harmonic truncation of `x` at `y`,
converges to `x` as `y → ∞`. It increases with `y`, by `ENNReal.monotone_inv_inv_add_inv`.
-/

public section

open Filter
open scoped ENNReal Topology

namespace ENNReal

/-- The harmonic truncations `(x⁻¹ + y⁻¹)⁻¹` of `x` at `y` converge to `x` as `y → ∞`. -/
theorem tendsto_inv_inv_add_inv_nhds_top (x : ℝ≥0∞) :
    Tendsto (fun y : ℝ≥0∞ ↦ (x⁻¹ + y⁻¹)⁻¹) (𝓝 ∞) (𝓝 x) := by
  have h : Continuous fun y : ℝ≥0∞ ↦ (x⁻¹ + y⁻¹)⁻¹ := by fun_prop
  simpa using h.tendsto ∞

/-- The harmonic truncations `(x⁻¹ + N⁻¹)⁻¹` of `x` at a real number `N` converge to `x` as
`N → ∞`. -/
theorem tendsto_inv_inv_add_inv_ofReal_atTop (x : ℝ≥0∞) :
    Tendsto (fun N : ℝ ↦ (x⁻¹ + (ENNReal.ofReal N)⁻¹)⁻¹) atTop (𝓝 x) :=
  (tendsto_inv_inv_add_inv_nhds_top x).comp tendsto_ofReal_atTop

end ENNReal
