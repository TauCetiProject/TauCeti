/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticCone.Measure
public import TauCeti.Topology.MetricSpace.AsymptoticCone.UniformDistance
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Hausdorff volume of the asymptotic cone

At a positive scale `L`, the `1 / L`-Lipschitz source ray projection maps source ray points
in the ball of radius `r * L` onto the cone points of radius less than `r`. Applying the
Hausdorff measure bound for Lipschitz images and then measure monotonicity bounds the
Euclidean Hausdorff measure of the cone ball by the normalized source-ball measure.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Theorem 41.2, Case 2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Set MeasureTheory
open scoped NNReal ENNReal

namespace TauCeti

variable {X : Type*} [MetricSpace X] {p : X}

/-- The `n`-dimensional Euclidean Hausdorff measure of the cone ball of radius `r` is
at most `L⁻ⁿ` times that of the source ball centered at `p` with radius `r * L`. -/
theorem euclideanHausdorffMeasure_asymptoticCone_radial_ball_le
    [MeasurableSpace X] [BorelSpace X] (hcomparison : RayComparison p)
    (n : ℕ) {L : ℝ} (hL : 0 < L) (r : ℝ) :
    Measure.euclideanHausdorffMeasure n {z | (asymptoticConeRadius hcomparison z : ℝ) < r} ≤
      (ENNReal.ofReal L)⁻¹ ^ n *
        Measure.euclideanHausdorffMeasure n (Metric.ball p (r * L)) := by
  let s : Set (asymptoticConeSourceRayRange p L) :=
    Subtype.val ⁻¹' Metric.ball p (r * L)
  rw [← image_asymptoticConeSourceRayProjection_ball hcomparison hL r]
  calc
    _ ≤ ((L.toNNReal⁻¹ : ℝ≥0) : ℝ≥0∞) ^ n * Measure.euclideanHausdorffMeasure n s :=
      (lipschitzWith_asymptoticConeSourceRayProjection hcomparison L).lipschitzOnWith
        |>.euclideanHausdorffMeasure_image_le n
    _ ≤ (ENNReal.ofReal L)⁻¹ ^ n *
        Measure.euclideanHausdorffMeasure n (Metric.ball p (r * L)) := by
      rw [ENNReal.coe_inv (by positivity : L.toNNReal ≠ 0), ENNReal.ofReal,
        ← isometry_subtypeVal.euclideanHausdorffMeasure_image]
      gcongr
      exact image_preimage_subset _ _

end TauCeti
