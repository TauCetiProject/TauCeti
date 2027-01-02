/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.Truncate

/-!
# Stopping a continuous trajectory

Stopping a trajectory on the nonnegative half-line at a prescribed length gives a Moore path.
This operation is jointly continuous and recovers a Moore path from its length and trajectory.
In particular it gives a retraction useful for proving completeness of the stopped-path metric.
-/

public noncomputable section

open scoped NNReal

namespace TauCeti.MoorePath

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Stop a continuous trajectory at time `L`, retaining `L` as its length even if the
trajectory has already become constant. -/
def _root_.ContinuousMap.toMoorePath (f : C(ℝ≥0, X)) (L : ℝ≥0) : MoorePath X where
  toFun t := f (min t L)
  continuous_toFun := by fun_prop
  length := L
  apply_of_length_le' t ht := by simp [min_eq_right ht]

@[simp]
theorem _root_.ContinuousMap.toMoorePath_apply (f : C(ℝ≥0, X)) (L t : ℝ≥0) :
    f.toMoorePath L t = f (min t L) := (rfl)

@[simp]
theorem _root_.ContinuousMap.length_toMoorePath (f : C(ℝ≥0, X)) (L : ℝ≥0) :
    (f.toMoorePath L).length = L := (rfl)

@[simp]
theorem _root_.ContinuousMap.source_toMoorePath (f : C(ℝ≥0, X)) (L : ℝ≥0) :
    (f.toMoorePath L).source = f 0 := by
  simp [MoorePath.source_def]

@[simp]
theorem _root_.ContinuousMap.target_toMoorePath (f : C(ℝ≥0, X)) (L : ℝ≥0) :
    (f.toMoorePath L).target = f L := by
  simp [MoorePath.target_def]

/-- Stopping is jointly continuous in the trajectory and the stopping time. -/
@[fun_prop]
theorem _root_.Continuous.continuousMap_toMoorePath
    {f : Y → C(ℝ≥0, X)} {L : Y → ℝ≥0} (hf : Continuous f) (hL : Continuous L) :
    Continuous fun y ↦ (f y).toMoorePath (L y) := by
  rw [MoorePath.continuous_iff]
  simp only [ContinuousMap.length_toMoorePath, ContinuousMap.toMoorePath_apply]
  exact ⟨hL, by fun_prop⟩

@[simp]
theorem toMoorePath_toContinuousMap (γ : MoorePath X) :
    γ.toContinuousMap.toMoorePath γ.length = γ :=
  ext (by simp) fun t ↦ by rw [ContinuousMap.toMoorePath_apply, apply_min_length]

@[simp]
theorem _root_.ContinuousMap.toMoorePath_zero (f : C(ℝ≥0, X)) :
    f.toMoorePath 0 = refl (f 0) :=
  ext (by simp) fun t ↦ by simp

@[simp]
theorem _root_.ContinuousMap.toMoorePath_const (x : X) (L : ℝ≥0) :
    (ContinuousMap.const ℝ≥0 x).toMoorePath L = constOfLength x L :=
  ext (by simp) fun t ↦ by simp

@[simp]
theorem _root_.ContinuousMap.map_toMoorePath (g : C(X, Y)) (f : C(ℝ≥0, X)) (L : ℝ≥0) :
    (f.toMoorePath L).map g = (g.comp f).toMoorePath L :=
  ext (by simp) fun t ↦ by simp

@[simp]
theorem _root_.ContinuousMap.truncate_toMoorePath (f : C(ℝ≥0, X)) (L s : ℝ≥0) :
    (f.toMoorePath L).truncate s = f.toMoorePath (min s L) :=
  ext (by simp) fun t ↦ by simp [min_assoc]

end TauCeti.MoorePath
