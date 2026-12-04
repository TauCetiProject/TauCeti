/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Sets of cluster points

For a map converging along a nontrivial filter in a Hausdorff space,
`Filter.Tendsto.mapClusterPt_iff_eq` characterizes its cluster points, and
`Filter.Tendsto.setOf_mapClusterPt_eq_singleton` gives their set.
-/

public section

open Filter Set Topology

/-- A cluster point of a map converging along a nontrivial filter in a Hausdorff space is
exactly its limit. -/
theorem Filter.Tendsto.mapClusterPt_iff_eq {ι X : Type*}
    [TopologicalSpace X] [T2Space X] {u : ι → X} {f : Filter ι} [NeBot f] {p q : X}
    (h : Tendsto u f (𝓝 p)) : MapClusterPt q f u ↔ q = p := by
  constructor
  · intro hq
    have hc : ClusterPt q (𝓝 p) := hq.clusterPt.mono h
    exact eq_of_nhds_neBot hc.neBot
  · rintro rfl
    exact h.mapClusterPt

/-- If `u` converges to `p` along the nontrivial filter `f` in a Hausdorff space, then its set
of cluster points along `f` is exactly `{p}`. -/
theorem Filter.Tendsto.setOf_mapClusterPt_eq_singleton {ι X : Type*}
    [TopologicalSpace X] [T2Space X] {u : ι → X} {f : Filter ι} [NeBot f] {p : X}
    (h : Tendsto u f (𝓝 p)) : {q | MapClusterPt q f u} = {p} := by
  ext q
  exact h.mapClusterPt_iff_eq.trans mem_singleton_iff.symm
