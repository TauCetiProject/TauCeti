/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Natural-index Hausdorff nullity

Hausdorff measure vanishes when its index is strictly greater than the set’s Hausdorff dimension.
Mathlib states this with an `NNReal` measure index. This lemma exposes the same result for a natural
index, with the coercion in the measure handled explicitly.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Set

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A set of Hausdorff dimension less than `n` has zero `n`-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_eq_zero_of_dimH_lt {n : ℕ} (s : Set X) (hdim : dimH s < n) :
    μH[n] s = 0 := by
  have h := hausdorffMeasure_of_dimH_lt (s := s) (d := (n : ℝ≥0))
    (by simpa using hdim)
  rw [NNReal.coe_natCast] at h
  exact h

end Set
