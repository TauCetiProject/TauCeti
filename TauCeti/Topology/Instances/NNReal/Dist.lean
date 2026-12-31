/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Algebra.Order.Group.MinMax

/-!
# Truncations of nonnegative reals do not increase distances

Stopping times at `L`, `t ↦ min t L`, and shifting them back by `L`, `t ↦ t - L`, are
`1`-Lipschitz on `ℝ≥0`. These are the two reparametrizations of the time of a Moore path of length
`L` and of the second factor of a concatenation.

## Main results

* `NNReal.dist_min_min_le`: `t ↦ min t L` does not increase distances.
* `NNReal.dist_tsub_tsub_le`: `t ↦ t - L` does not increase distances.
-/

public section

open scoped NNReal

namespace NNReal

/-- Truncating two nonnegative reals at `L` does not increase their distance. -/
theorem dist_min_min_le (s t L : ℝ≥0) : dist (min s L) (min t L) ≤ dist s t := by
  simpa [NNReal.dist_eq] using abs_min_sub_min_le_max (s : ℝ) L t L

/-- Subtracting `L`, truncated at `0`, from two nonnegative reals does not increase their
distance. -/
theorem dist_tsub_tsub_le (s t L : ℝ≥0) : dist (s - L) (t - L) ≤ dist s t := by
  simpa [NNReal.dist_eq, NNReal.coe_sub_def] using abs_max_sub_max_le_max ((s : ℝ) - L) 0 (t - L) 0

end NNReal
