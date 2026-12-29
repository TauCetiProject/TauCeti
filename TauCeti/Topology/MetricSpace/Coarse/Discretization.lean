/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Coarse.QuasiIsometry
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

namespace QuasiIsometricEmbeddingWith

variable {Z : Type*} [PseudoMetricSpace Z] {L C : ℝ}

/-- Sampling a quasi-geodesic on its integer times gives a discrete quasi-geodesic
with the same constants. -/
theorem comp_intCast {s : Set ℝ} {γ : s → Z} (hγ : QuasiIsometricEmbeddingWith L C γ) :
    QuasiIsometricEmbeddingWith L C
      (γ ∘ s.restrictPreimage (Int.cast : ℤ → ℝ)) := by
  simpa only [mul_one, mul_zero, zero_add] using
    hγ.comp (Real.isometry_intCast.quasiIsometricEmbeddingWith.restrictPreimage s)

/-- Extend a discrete quasi-geodesic by the value at time `n` throughout `[n, n + 1)`.
The extra additive error is at most `L`, including at the ends of finite segments. -/
theorem comp_floor {s : Set ℤ} {γ : s → Z} (hγ : QuasiIsometricEmbeddingWith L C γ) :
    QuasiIsometricEmbeddingWith L (C + L)
      (γ ∘ s.restrictPreimage (Int.floor : ℝ → ℤ)) := by
  simpa only [mul_one, add_comm L C] using
    hγ.comp (quasiIsometricEmbeddingWith_floor.restrictPreimage s)

end QuasiIsometricEmbeddingWith

end Metric
