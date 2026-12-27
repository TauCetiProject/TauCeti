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
The final parts of a ray are rays, there are no rays in a bounded space, and the distance between
two rays at time `t` is controlled by the distance from a point of one ray to any point of the
other.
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

/-- There are no geodesic rays in a bounded space. -/
theorem not_isometry_nnreal [BoundedSpace X] (ρ : ℝ≥0 → X) : ¬ Isometry ρ := fun hρ ↦
  not_bddAbove_univ (α := ℝ≥0)
    (hρ.antilipschitzWith.isBounded_preimage (Bornology.isBounded_univ.2 ‹_›)).bddAbove

/-- A geodesic ray that starts at a later time is a geodesic ray. -/
theorem _root_.Isometry.comp_add_const {ρ : ℝ≥0 → X} (hρ : Isometry ρ) (a : ℝ≥0) :
    Isometry fun t ↦ ρ (t + a) :=
  .of_dist_eq fun s t ↦ by simp [hρ.dist_eq, NNReal.dist_eq]

/-- If the ray `ρ` at time `t` is at distance `r` from a point of the ray `σ`, then the rays are at
distance at most `2 * r + d(ρ 0, σ 0)` at time `t`. -/
theorem _root_.Isometry.dist_apply_le_two_mul_dist_add {ρ σ : ℝ≥0 → X} (hρ : Isometry ρ)
    (hσ : Isometry σ) (s t : ℝ≥0) :
    dist (ρ t) (σ t) ≤ 2 * dist (ρ t) (σ s) + dist (ρ 0) (σ 0) := by
  -- The times `s` and `t` differ by at most `d(ρ t, σ s) + d(ρ 0, σ 0)`.
  have hst : dist (σ s) (σ t) = |(s : ℝ) - t| := by rw [hσ.dist_eq, NNReal.dist_eq]
  have hs := dist_apply_of_mem_basedMinimizingRays (mem_basedMinimizingRays.2 ⟨rfl, hσ⟩) s
  have ht := dist_apply_of_mem_basedMinimizingRays (mem_basedMinimizingRays.2 ⟨rfl, hρ⟩) t
  grind [dist_triangle (ρ t) (σ s) (σ t), dist_triangle4 (ρ 0) (σ 0) (σ s) (ρ t),
    dist_triangle4 (σ 0) (ρ 0) (ρ t) (σ s), dist_comm]

end TauCeti
