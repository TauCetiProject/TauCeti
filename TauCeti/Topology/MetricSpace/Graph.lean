/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp

/-! # The graph metric

`TauCeti.MetricSpace.graphMetric` pulls back the `ℓ¹` product metric along the graph of a function.
Its topology is `TauCeti.MetricSpace.graphMetric_topology`, the infimum of the original topology
and the topology induced by the function.
-/

public section

open TopologicalSpace WithLp

namespace TauCeti.MetricSpace

variable {X Y : Type*}

variable [MetricSpace X] [PseudoMetricSpace Y]

/-- The metric induced on the domain by the function’s graph in the `ℓ¹` product. -/
@[instance_reducible] noncomputable def graphMetric (f : X → Y) : MetricSpace X := by
  let g := fun x ↦ toLp 1 (x, f x)
  have hcomp := @Continuous.comp X (WithLp 1 (X × Y)) X
    (TopologicalSpace.induced g inferInstance) inferInstance inferInstance g WithLp.fst
    (WithLp.continuous_fst 1 X Y) (continuous_induced_dom (f := g) (t := inferInstance))
  have h : @Continuous X X (TopologicalSpace.induced g inferInstance) inferInstance
      (fun x ↦ x) := by
    simpa only [g, Function.comp_def, toLp_fst] using hcomp
  have ht : @T0Space X (TopologicalSpace.induced g inferInstance) :=
    @t0Space_of_injective_of_continuous X X (TopologicalSpace.induced g inferInstance)
      inferInstance (fun x ↦ x) (fun _ _ hxy ↦ hxy) h inferInstance
  exact @_root_.MetricSpace.ofT0PseudoMetricSpace X (PseudoMetricSpace.induced g inferInstance) ht

/-- The graph distance is the sum of the distances in the domain and codomain. -/
@[simp] theorem graphMetric_dist (f : X → Y) (x y : X) :
    @dist _ (graphMetric f).toDist x y = dist x y + dist (f x) (f y) := by
  calc
    -- The induced metric measures distance between the graph points.
    _ = dist (toLp 1 (x, f x)) (toLp 1 (y, f y)) := rfl
    _ = _ := by
      simpa only [ENNReal.toReal_one, Real.rpow_one, div_one, toLp_fst, toLp_snd] using
        WithLp.prod_dist_eq_add (p := 1) (by simp) (toLp 1 (x, f x)) (toLp 1 (y, f y))

/-- The graph topology is the infimum of the original topology and the topology induced by `f`. -/
theorem graphMetric_topology (f : X → Y) :
    (graphMetric f).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace X) ⊓ TopologicalSpace.induced f inferInstance := by
  -- The inverse product homeomorphism is `toLp 1`.
  have hLp : (inferInstance : TopologicalSpace (X × Y)) =
      TopologicalSpace.induced (toLp 1) inferInstance :=
    (WithLp.homeomorphProd 1 X Y).symm.isInducing.eq_induced
  calc
    -- The topology of the induced metric is induced by the graph map.
    _ = TopologicalSpace.induced (fun x ↦ toLp 1 (x, f x)) inferInstance := rfl
    _ = TopologicalSpace.induced (fun x ↦ (x, f x)) inferInstance := by
      rw [hLp, induced_compose]
      rfl
    -- The ordinary product topology is the infimum of the two projection topologies.
    _ = TopologicalSpace.induced (fun x ↦ (x, f x))
        (TopologicalSpace.induced Prod.fst inferInstance ⊓
          TopologicalSpace.induced Prod.snd inferInstance) := rfl
    _ = _ := by
      simp only [induced_inf, induced_compose, Function.comp_def, induced_fun_id]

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
      (inferInstance : TopologicalSpace s) := Topology.IsInducing.subtypeVal.eq_induced.symm
  rw [graphMetric_topology, induced_inf, induced_compose, hs, inf_eq_left]
  exact continuous_iff_le_induced.mp hf.domRestrict

end TauCeti.MetricSpace
