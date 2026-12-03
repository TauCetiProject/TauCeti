/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp

/-! # The graph metric

`MetricSpace.graphMetric` pulls back the `ℓ¹` product metric along the graph of a function.
Its topology is `MetricSpace.graphMetric_topology`, the infimum of the original topology
and the topology induced by the function.
-/

public section

open TopologicalSpace WithLp

namespace MetricSpace

variable {X Y : Type*}

variable [MetricSpace X] [PseudoMetricSpace Y]

/-- The metric induced on the domain by the function’s graph in the `ℓ¹` product. -/
@[instance_reducible] noncomputable def graphMetric (f : X → Y) : MetricSpace X where
  toPseudoMetricSpace := PseudoMetricSpace.induced (fun x ↦ toLp 1 (x, f x)) inferInstance
  eq_of_dist_eq_zero {x y} h := by
    have hxy : dist x y ≤ dist (toLp 1 (x, f x)) (toLp 1 (y, f y)) := by
      simpa only [toLp_fst] using WithLp.dist_fst_le (toLp 1 (x, f x)) (toLp 1 (y, f y))
    exact dist_eq_zero.mp (le_antisymm (hxy.trans_eq h) dist_nonneg)

/-- The graph distance is the sum of the distances in the domain and codomain. -/
@[simp] theorem graphMetric_dist (f : X → Y) (x y : X) :
    @dist _ (graphMetric f).toDist x y = dist x y + dist (f x) (f y) := by
  have h : dist (toLp 1 (x, f x)) (toLp 1 (y, f y)) = dist x y + dist (f x) (f y) := by
    simpa only [ENNReal.toReal_one, Real.rpow_one, div_one, toLp_fst, toLp_snd] using
      WithLp.prod_dist_eq_add (p := 1) (by simp) (toLp 1 (x, f x)) (toLp 1 (y, f y))
  exact h

/-- The graph topology is the infimum of the original topology and the topology induced by `f`. -/
theorem graphMetric_topology (f : X → Y) :
    (graphMetric f).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace X) ⊓ TopologicalSpace.induced f inferInstance := by
  -- The topology field of `PseudoMetricSpace.induced` is the induced topology.
  calc
    _ = TopologicalSpace.induced (fun x ↦ toLp 1 (x, f x)) inferInstance := rfl
    _ = _ := by
      simp only [WithLp.instProdTopologicalSpace, instTopologicalSpaceProd, induced_inf,
        induced_compose, Function.comp_def, induced_fun_id]

/-- The graph metric gives a finer topology than the original topology. -/
theorem graphMetric_topology_le (f : X → Y) :
    (graphMetric f).toUniformSpace.toTopologicalSpace ≤ (inferInstance : TopologicalSpace X) :=
  (graphMetric_topology f).trans_le inf_le_left

/-- The graph topology agrees with the original topology exactly when the function is continuous. -/
theorem graphMetric_topology_eq_iff_continuous (f : X → Y) :
    (graphMetric f).toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace X) ↔
      Continuous f := by
  rw [graphMetric_topology, inf_eq_left, continuous_iff_le_induced]

/-- Where the function is continuous on a set, the graph metric induces the original subspace
topology. -/
theorem induced_graphMetric_eq_of_continuousOn {f : X → Y} {s : Set X} (hf : ContinuousOn f s) :
    TopologicalSpace.induced (Subtype.val : s → X)
      (graphMetric f).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace s) := by
  have hs : TopologicalSpace.induced (Subtype.val : s → X) inferInstance =
      (inferInstance : TopologicalSpace s) := rfl
  rw [graphMetric_topology, induced_inf, induced_compose, hs, inf_eq_left]
  exact continuous_iff_le_induced.mp hf.domRestrict

end MetricSpace
