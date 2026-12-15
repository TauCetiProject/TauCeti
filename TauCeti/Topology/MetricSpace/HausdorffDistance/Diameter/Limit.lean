/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

import TauCeti.Topology.MetricSpace.HausdorffDistance.Diameter

/-!
# Diameter limits from Hausdorff convergence

Hausdorff edistance convergence of sets implies convergence of their real diameters. The real
diameter `Metric.diam` is `0` on unbounded sets.

## Main results

* `Metric.tendsto_diam_of_tendsto_hausdorffEDist`: Hausdorff edistance convergence to zero implies
  convergence of real diameters.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace Metric

/-- If sets `s i` converge to `t` in Hausdorff edistance, their real diameters `Metric.diam`
converge to the real diameter of `t`. The real diameter is `0` on unbounded sets. -/
theorem tendsto_diam_of_tendsto_hausdorffEDist {X ι : Type*} [PseudoMetricSpace X] {l : Filter ι}
    {s : ι → Set X} {t : Set X} (h : Tendsto (fun i ↦ hausdorffEDist (s i) t) l (𝓝 0)) :
    Tendsto (fun i ↦ diam (s i)) l (𝓝 (diam t)) := by
  have hHD : Tendsto (fun i ↦ hausdorffDist (s i) t) l (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, hausdorffDist, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have hfin : ∀ᶠ i in l, hausdorffEDist (s i) t ≠ ∞ := h.eventually_ne ENNReal.zero_ne_top
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g := fun i ↦ 2 * hausdorffDist (s i) t)
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ ?_
  · filter_upwards [hfin] with i hi
    rw [Real.dist_eq]
    exact abs_diam_sub_diam_le_two_mul_hausdorffDist hi
  · simpa using hHD.const_mul (2 : ℝ)

end Metric
