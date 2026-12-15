/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Based minimizing rays

A based ray is an isometry from the nonnegative real numbers with a prescribed value at zero.
-/

public section

open Set
open scoped NNReal

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X]

/-- Unit-speed minimizing rays based at a prescribed point. -/
def basedMinimizingRays (p : X) : Set (ℝ≥0 → X) := {γ | γ 0 = p ∧ Isometry γ}

/-- A based ray starts at the base point and is an isometry. -/
@[simp] theorem mem_basedMinimizingRays {p : X} {γ : ℝ≥0 → X} :
    γ ∈ basedMinimizingRays p ↔ γ 0 = p ∧ Isometry γ := Iff.rfl

/-- The distance from a point on a based ray to its base point is its time parameter. -/
theorem dist_apply_of_mem_basedMinimizingRays {p : X} {γ : ℝ≥0 → X}
    (hγ : γ ∈ basedMinimizingRays p) (t : ℝ≥0) : dist (γ t) p = (t : ℝ) := by
  obtain ⟨hzero, hiso⟩ := mem_basedMinimizingRays.mp hγ
  simp [← hzero, hiso.dist_eq, NNReal.dist_eq, abs_of_nonneg t.coe_nonneg]

end TauCeti
