/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MapClusterPt

/-!
# Cluster points under composition

`MapClusterPt.eq_of_tendsto_comp` identifies the image of a cluster point with the limit of the
composite. It applies to maps along any filter when the outer map is continuous at the cluster
point and its target is Hausdorff.
-/

public section

open Filter Topology

universe u v w

/-- If `q ∘ f` tends to `b` in a Hausdorff space and `q` is continuous at a cluster value `y`
of `f` along the same filter, then `q y = b`. -/
theorem MapClusterPt.eq_of_tendsto_comp {ι : Type u} {Y : Type v} {B : Type w}
    [TopologicalSpace Y] [TopologicalSpace B] [T2Space B] {l : Filter ι} {f : ι → Y}
    {q : Y → B} {y : Y} {b : B} (hy : MapClusterPt y l f) (hq : ContinuousAt q y)
    (h : Tendsto (q ∘ f) l (𝓝 b)) : q y = b := by
  have : NeBot l := (hy.clusterPt.neBot.mono inf_le_right).of_map
  exact h.mapClusterPt_iff_eq.1 (hy.continuousAt_comp hq)
