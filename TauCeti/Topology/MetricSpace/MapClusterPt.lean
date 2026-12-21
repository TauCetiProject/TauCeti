/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import TauCeti.Topology.Frontier
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Bounded curves and their cluster points

In a proper pseudometric space one can recover boundedness of a continuous trajectory
from its limit set at infinity, provided this set is nonempty. This allows compactness
arguments for forward orbits to start from information about their limit points alone.
-/

public section

open Set Filter Metric
open Bornology (IsBounded)

/-- A continuous curve on a closed ray in a linear continuum has bounded image in a
proper pseudometric space exactly when its cluster set at infinity is nonempty and bounded. -/
theorem ContinuousOn.isBounded_image_Ici_iff_nonempty_isBounded_setOf_mapClusterPt
    {T X : Type*} [ConditionallyCompleteLinearOrder T] [DenselyOrdered T]
    [TopologicalSpace T] [OrderTopology T] [PseudoMetricSpace X] [ProperSpace X]
    {γ : T → X} {a : T} (hγ : ContinuousOn γ (Ici a)) :
    IsBounded (γ '' Ici a) ↔
      {x | MapClusterPt x atTop γ}.Nonempty ∧ IsBounded {x | MapClusterPt x atTop γ} := by
  constructor
  · intro hb
    have he : ∀ᶠ t in atTop, γ t ∈ closure (γ '' Ici a) :=
      (eventually_ge_atTop a).mono fun t ht ↦ subset_closure (mem_image_of_mem γ ht)
    obtain ⟨x, _, hx⟩ := hb.isCompact_closure.exists_mapClusterPt_of_frequently he.frequently
    exact ⟨⟨x, hx⟩, hb.closure.subset fun _ hy ↦
      mapClusterPt_atTop_iff_forall_mem_closure.mp hy a⟩
  · rintro ⟨⟨x, hx⟩, hb⟩
    obtain ⟨r, hr⟩ := (isBounded_iff_subset_ball x).mp hb
    -- Frequent crossings would give a cluster point on the frontier of the ball.
    have hav : ∀ᶠ t in atTop, γ t ∉ frontier (ball x r) := by
      by_contra! h
      obtain ⟨y, hy, hcy⟩ := isBounded_ball.isCompact_frontier.exists_mapClusterPt_of_frequently h
      exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr isOpen_ball) hy (hr hcy)
    obtain ⟨b, hab, havoid⟩ :=
      ((eventually_ge_atTop a).and (eventually_forall_ge_atTop.mpr hav)).exists
    -- A connected tail meeting the ball cannot leave it without crossing the frontier.
    have htail := isPreconnected_Ici.image γ (hγ.mono (Ici_subset_Ici.mpr hab))
    have hsub : γ '' Ici b ⊆ ball x r := by
      apply htail.subset_of_disjoint_frontier
      · rw [Set.disjoint_left]
        rintro _ ⟨t, ht, rfl⟩ hf
        exact havoid t ht hf
      · obtain ⟨t, ht, hmem⟩ := frequently_atTop.mp
          (mapClusterPt_iff_frequently.mp hx _ (isOpen_ball.mem_nhds (hr hx))) b
        exact ⟨γ t, mem_image_of_mem γ ht, hmem⟩
    have hinit : IsCompact (γ '' Icc a b) :=
      isCompact_Icc.image_of_continuousOn (hγ.mono Icc_subset_Ici_self)
    rw [← Icc_union_Ici_eq_Ici hab, image_union]
    exact hinit.isBounded.union (isBounded_ball.subset hsub)
