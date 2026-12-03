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

For a map converging to a point along a nontrivial filter, the set of its cluster points is that
singleton.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- If `u` converges to `p` along the nontrivial filter `f` in a Hausdorff space, then its set
of cluster points along `f` is exactly `{p}`. -/
theorem setOf_mapClusterPt_eq_singleton_of_tendsto {ι X : Type*} [TopologicalSpace X] [T2Space X]
    {u : ι → X} {f : Filter ι} [NeBot f] {p : X} (h : Tendsto u f (𝓝 p)) :
    {q | MapClusterPt q f u} = {p} := by
  ext q
  simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · intro hq
    have hc : ClusterPt q (𝓝 p) := hq.clusterPt.mono h
    exact eq_of_nhds_neBot hc.neBot
  · rintro rfl
    exact h.mapClusterPt

end TauCeti
