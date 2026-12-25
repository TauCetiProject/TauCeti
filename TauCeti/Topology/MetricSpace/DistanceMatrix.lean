/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.EMetricSpace.MetricCoupling
import TauCeti.Topology.EMetricSpace.Basic

/-!
# The distance matrix of a family of points

The matrix `TauCeti.distanceMatrix x` of the distances `dist (x i) (x j)` between the points of a
family `x` in a pseudometric space. It depends continuously on the points, isometries preserve it,
and if two families in two spaces are matched by a metric coupling with cross distances at most `r`,
their distance matrices differ by at most `2 * r`. So distance matrices compare families of points
in different spaces without a common ambient space.

For the vertices of a graph with the graph distance, see `SimpleGraph.distMatrix`.

## References

* See also random-trees-lean v1.0.1, `BGW/MetricMeasure/SampledDistanceLaw.lean`, whose
  `distanceMatrix` is the same definition for families indexed by `Fin k`.
-/

public section

open scoped ENNReal

namespace TauCeti

variable {ι X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The matrix of the distances between the points of a family. -/
def distanceMatrix (x : ι → X) : ι → ι → ℝ :=
  fun i j ↦ dist (x i) (x j)

/-- The entries of the distance matrix are the distances. -/
@[simp]
theorem distanceMatrix_apply (x : ι → X) (i j : ι) : distanceMatrix x i j = dist (x i) (x j) :=
  (rfl)

/-- The distance matrix depends continuously on the points. -/
@[fun_prop]
theorem continuous_distanceMatrix : Continuous (distanceMatrix : (ι → X) → ι → ι → ℝ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).dist (continuous_apply j)

/-- Isometries preserve distance matrices. -/
theorem _root_.Isometry.distanceMatrix_comp {T : X → Y} (hT : Isometry T) (x : ι → X) :
    distanceMatrix (T ∘ x) = distanceMatrix x := by
  ext i j
  simp [hT.dist_eq]

/-- The distance matrix of a family of at most one point is zero. -/
theorem distanceMatrix_eq_zero_of_subsingleton [Subsingleton ι] (x : ι → X) :
    distanceMatrix x = 0 := by
  ext i j
  simp [Subsingleton.elim i j]

/-- Across a metric coupling, if matched points are at cross distance at most `r`, the distance
matrices differ by at most `2 * r` in the supremum distance. -/
theorem IsMetricCoupling.edist_distanceMatrix_le [Fintype ι] {f : X → Y → ℝ≥0∞}
    (hf : IsMetricCoupling f) {x : ι → X} {y : ι → Y} {r : ℝ≥0∞} (h : ∀ i, f (x i) (y i) ≤ r) :
    edist (distanceMatrix x) (distanceMatrix y) ≤ 2 * r := by
  refine edist_pi_le_iff.2 fun i ↦ edist_pi_le_iff.2 fun j ↦ ?_
  rw [distanceMatrix_apply, distanceMatrix_apply, ← edist_edist_edist_eq_edist_dist, two_mul]
  exact (hf.edist_edist_le_add _ _ _ _).trans (add_le_add (h i) (h j))

end TauCeti
