/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Coarse.QuasiGeodesic
import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Discretizing quasi-geodesics

Sampling a real quasi-geodesic at integer times preserves both constants. Conversely,
extending a discrete quasi-geodesic constantly across each half-open unit interval adds
at most the multiplicative constant to its additive error. Using preimages for the time
domains handles segments, rays and lines uniformly.
-/

public section

namespace Metric

namespace QuasiGeodesicOnWith

variable {X : Type*} [PseudoMetricSpace X] {L C : ℝ}

/-- Sampling a quasi-geodesic on its integer times gives a discrete quasi-geodesic
with the same constants. For `s = Icc a b` the integer times form `Icc ⌈a⌉ ⌊b⌋`, by
`Int.preimage_Icc`. -/
theorem comp_intCast {γ : ℝ → X} {s : Set ℝ} (h : QuasiGeodesicOnWith L C γ s) :
    QuasiGeodesicOnWith L C (fun n : ℤ ↦ γ n) ((↑) ⁻¹' s) :=
  h.comp_isometry Real.isometry_intCast

/-- Extend a discrete quasi-geodesic by the value at time `n` throughout `[n, n + 1)`.
The extra additive error is at most `L`, including at the ends of finite segments. -/
theorem comp_floor {γ : ℤ → X} {s : Set ℤ} (h : QuasiGeodesicOnWith L C γ s) :
    QuasiGeodesicOnWith L (C + L) (fun t : ℝ ↦ γ ⌊t⌋) (Int.floor ⁻¹' s) := by
  simpa only [mul_one, add_comm L C, Function.comp_def] using
    h.comp quasiIsometricEmbeddingWith_floor

end QuasiGeodesicOnWith

end Metric
