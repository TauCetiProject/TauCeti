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
The final parts of a ray are rays, and there are no rays in a bounded space. The distance between two
rays `ρ` and `σ` at time `t` is bounded in terms of the distance from `ρ t` to any point of `σ` and
the distance between the origins `ρ 0` and `σ 0`.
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

section PseudoEMetricSpace

variable {X : Type*} [PseudoEMetricSpace X] {ρ σ : ℝ≥0 → X}

/-- A geodesic ray that starts at a later time is a geodesic ray. -/
theorem _root_.Isometry.comp_add_const (hρ : Isometry ρ) (a : ℝ≥0) :
    Isometry fun t ↦ ρ (t + a) :=
  hρ.comp (.of_dist_eq fun s t ↦ by simp [NNReal.dist_eq])

/-- If the ray `ρ` at time `t` is at distance `r` from a point of the ray `σ`, then the rays are at
distance at most `2 * r + d(ρ 0, σ 0)` at time `t`. -/
theorem _root_.Isometry.edist_apply_le_two_mul_edist_add (hρ : Isometry ρ) (hσ : Isometry σ)
    (s t : ℝ≥0) :
    edist (ρ t) (σ t) ≤ 2 * edist (ρ t) (σ s) + edist (ρ 0) (σ 0) := by
  -- The times `s` and `t` differ by at most `d(ρ t, σ s) + d(ρ 0, σ 0)`.
  have hst : edist s t ≤ edist (ρ t) (σ s) + edist (ρ 0) (σ 0) := by
    have h (t : ℝ≥0) : edist t 0 = t := by simp [eDist_nnDist]
    have h₁ := edist_triangle4 (ρ t) (σ s) (σ 0) (ρ 0)
    have h₂ := edist_triangle4 (σ s) (ρ t) (ρ 0) (σ 0)
    rw [hρ.edist_eq, hσ.edist_eq, h, h, edist_comm (σ 0), add_right_comm] at h₁
    rw [hρ.edist_eq, hσ.edist_eq, h, h, edist_comm (σ s), add_right_comm] at h₂
    rw [eDist_nnDist, NNReal.nnDist_eq, ENNReal.coe_max, max_le_iff, ENNReal.coe_sub,
      ENNReal.coe_sub]
    exact ⟨tsub_le_iff_right.2 h₂, tsub_le_iff_right.2 h₁⟩
  calc edist (ρ t) (σ t)
    _ ≤ edist (ρ t) (σ s) + edist (σ s) (σ t) := edist_triangle ..
    _ ≤ edist (ρ t) (σ s) + (edist (ρ t) (σ s) + edist (ρ 0) (σ 0)) := by
      rw [hσ.edist_eq]; gcongr
    _ = 2 * edist (ρ t) (σ s) + edist (ρ 0) (σ 0) := by rw [two_mul, add_assoc]

end PseudoEMetricSpace

end TauCeti
