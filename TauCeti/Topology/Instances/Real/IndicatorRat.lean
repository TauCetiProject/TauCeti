/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Irrational

/-!
# The indicator of the rationals is continuous nowhere

The indicator function of `ℚ` in `ℝ` (the Dirichlet function) is continuous at no point
(`Real.not_continuousAt_indicator_rat`): every neighbourhood of a point contains both rational
and irrational numbers.
-/

public section

open Set Filter Topology

namespace Real

/-- The indicator of `ℚ` on `ℝ` is continuous at no point. -/
theorem not_continuousAt_indicator_rat (x : ℝ) :
    ¬ ContinuousAt (Set.indicator (Set.range ((↑) : ℚ → ℝ)) fun _ ↦ (1 : ℝ)) x := by
  intro h
  have hU := Metric.tendsto_nhds.1 h (1 / 2) (by norm_num)
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := Dense.inter_nhds_nonempty (Rat.denseRange_cast (𝕜 := ℝ)) hU
  obtain ⟨r, hr, hr'⟩ := dense_irrational.inter_nhds_nonempty hU
  rw [mem_ofPred_eq, indicator_of_mem (mem_range_self q)] at hq
  rw [mem_ofPred_eq, indicator_of_notMem hr] at hr'
  rw [Real.dist_eq] at hq hr'
  have := abs_sub_lt_iff.1 hq
  have := abs_sub_lt_iff.1 hr'
  linarith

end Real
