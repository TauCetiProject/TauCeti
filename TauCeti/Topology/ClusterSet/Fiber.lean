/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ClusterSet

/-!
# Cluster sets in fibers

`TauCeti.clusterSetOn_subset_preimage_singleton_of_tendsto_comp` confines a cluster set to
one fiber when composing the map with a continuous projection gives a limit. It combines
`MapClusterPt.continuousAt_comp` with `Filter.Tendsto.mapClusterPt_iff_eq`.
-/

public section

open Filter Set Topology

namespace TauCeti

universe u v w

/-- If `q ∘ f` converges to `b` as `x` approaches `a` within `U`, every cluster value of `f`
along that approach lies in the fiber of the continuous map `q` over `b`. -/
theorem clusterSetOn_subset_preimage_singleton_of_tendsto_comp {X : Type u} {Y : Type v}
    {B : Type w} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B] [T2Space B]
    {U : Set X} {f : X → Y} {q : Y → B} {a : X} {b : B} (hq : Continuous q)
    (h : Tendsto (q ∘ f) (𝓝[U] a) (𝓝 b)) : clusterSetOn f U a ⊆ q ⁻¹' {b} := by
  intro y hy
  have hc := (mem_clusterSetOn_iff.1 hy).continuousAt_comp hq.continuousAt
  have : NeBot (𝓝[U] a) := (hc.clusterPt.neBot.mono inf_le_right).of_map
  exact mem_singleton_iff.2 (h.mapClusterPt_iff_eq.1 hc)

end TauCeti
