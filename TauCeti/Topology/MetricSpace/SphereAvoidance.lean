/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Spheres avoiding a set

Spheres of different radii about a point are disjoint, so a countable set misses spheres of
arbitrarily small positive radius (`Set.Countable.exists_pos_lt_forall_dist_eq_notMem`). And if a
map continuous on a closed ball of a proper space sends no point of the boundary sphere into a
closed set `Z`, then by compactness it sends no point of a thin shell near this sphere into `Z`
(`ContinuousOn.exists_lt_forall_dist_lt`). Together, a disc meeting a closed set countably often
can be shrunk to one that misses it near its boundary circle.

## Main results

* `Set.Countable.exists_pos_lt_forall_dist_eq_notMem`: a countable set misses spheres of
  arbitrarily small positive radius about a given point.
* `ContinuousOn.exists_lt_forall_dist_lt`: a map sending no point of the boundary sphere of a
  closed ball into a closed set sends no point of a shell near the sphere into it.
-/

public section

open Metric Set

/-- A countable set misses spheres of arbitrarily small positive radius about a given point. -/
theorem Set.Countable.exists_pos_lt_forall_dist_eq_notMem {E : Type*} [PseudoMetricSpace E]
    {C : Set E} (hC : C.Countable) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, R < ε ∧ ∀ z, dist z x = R → z ∉ C := by
  obtain ⟨R, hR, hRC⟩ := ((hC.image (dist · x)).dense_compl ℝ).exists_between hε
  exact ⟨R, hRC.1, hRC.2, fun z hz hzC ↦ hR ⟨z, hzC, hz⟩⟩

/-- If a map continuous on the closed ball of radius `R` about `x` in a proper space sends no
point of the sphere of radius `R` into a closed set `Z`, then for some `ρ < R` it sends no point `z`
of the closed ball with `ρ ≤ dist z x` into `Z`. -/
theorem ContinuousOn.exists_lt_forall_dist_lt {E X : Type*} [PseudoMetricSpace E] [ProperSpace E]
    [TopologicalSpace X] {f : E → X} {x : E} {R : ℝ} (hf : ContinuousOn f (closedBall x R))
    {Z : Set X} (hZ : IsClosed Z) (h : ∀ z, dist z x = R → f z ∉ Z) :
    ∃ ρ < R, ∀ z ∈ closedBall x R, f z ∈ Z → dist z x < ρ := by
  obtain ⟨ρ, hρ, hsub⟩ := exists_lt_subset_ball
    (hf.preimage_isClosed_of_isClosed isClosed_closedBall hZ) fun z hz ↦
      (mem_closedBall.1 hz.1).lt_of_ne fun h' ↦ h z h' hz.2
  exact ⟨ρ, hρ, fun z hz hzZ ↦ hsub ⟨hz, hzZ⟩⟩
