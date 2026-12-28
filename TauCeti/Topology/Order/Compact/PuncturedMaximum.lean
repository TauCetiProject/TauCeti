/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Compact
import TauCeti.Topology.Connected.Basic

/-!
# A maximum principle on sets compact away from a point

Suppose a connected open source approaches a point of the target, and its part over a closed
region is compact away from that point. A continuous function on the region whose interior
maxima on the source are locally constant is bounded by the larger of its boundary bound and
its value at the puncture.
-/

public section

open Filter Function Metric Set
open scoped Topology

/-- On a connected set compact away from `p`, a function satisfying the strong maximum
principle in the interior is bounded by the boundary and puncture values. -/
theorem IsOpen.le_max_of_isPreconnected_of_isCompact_sdiff_ball {X Y R : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Y] [LinearOrder R] [TopologicalSpace R]
    [ClosedIciTopology R] {D : Set X} (hD : IsOpen D) (hconn : IsPreconnected D)
    {f : X → Y} (hf : ContinuousOn f D) {p : Y} (hp : p ∈ closure (f '' D))
    {K : Set Y} (hK : IsClosed K)
    (hcompact : ∀ r > 0, IsCompact ((D ∩ f ⁻¹' K) \ f ⁻¹' ball p r)) {g : Y → R}
    (hg : ContinuousOn g K) {c : R} (hb : ∀ z ∈ D, f z ∈ frontier K → g (f z) ≤ c)
    (hmax : ∀ z ∈ D, f z ∈ interior K → IsLocalMax (g ∘ f) z →
      ∀ᶠ y in 𝓝 z, g (f y) = g (f z)) {x : X} (hx : x ∈ D) (hxK : f x ∈ K) :
    g (f x) ≤ max c (g p) := by
  by_contra! hcon
  have hpx : g p < g (f x) := (le_max_right _ _).trans_lt hcon
  let L (a : R) := K ∩ g ⁻¹' Ici a
  have hL (a : R) : IsClosed (L a) := hg.preimage_isClosed_of_isClosed hK isClosed_Ici
  -- The closed superlevel set through x avoids a whole ball about the puncture.
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hL (g (f x))).isOpen_compl p
    (fun h ↦ hpx.not_ge h.2)
  have houtside : f x ∉ ball p r := fun h ↦ hball h ⟨hxK, le_rfl⟩
  obtain ⟨z, hz, hbest⟩ := (hcompact r hr).exists_isMaxOn ⟨x, ⟨hx, hxK⟩, houtside⟩
    (hg.comp (hf.mono fun _ hy ↦ hy.1.1) fun _ hy ↦ hy.1.2)
  let m := g (f z)
  have hxm : g (f x) ≤ m := isMaxOn_iff.mp hbest x ⟨⟨hx, hxK⟩, houtside⟩
  have hall (y : X) (hy : y ∈ D) (hyK : f y ∈ K) : g (f y) ≤ m := by
    by_cases h : f y ∈ ball p r
    · exact (le_of_not_ge fun hge ↦ hball h ⟨hyK, hge⟩).trans hxm
    · exact isMaxOn_iff.mp hbest y ⟨⟨hy, hyK⟩, h⟩
  -- Each point at the maximum lies in the interior, so the maximum propagates across D.
  have hlocal (y : X) (hy : y ∈ D) (hym : f y ∈ L m) : ∀ᶠ w in 𝓝 y, f w ∈ L m := by
    have hmy : m ≤ g (f y) := hym.2
    have hi : f y ∈ interior K := by
      by_contra h
      have hcy : c < g (f y) := ((le_max_left _ _).trans_lt hcon).trans_le (hxm.trans hmy)
      exact hcy.not_ge (hb y hy ⟨subset_closure hym.1, h⟩)
    have hneigh := (hf.isOpen_inter_preimage hD isOpen_interior).mem_nhds ⟨hy, hi⟩
    have hm : IsLocalMax (g ∘ f) y := by
      filter_upwards [hneigh] with w hw
      exact (hall w hw.1 (interior_subset hw.2)).trans hmy
    filter_upwards [hneigh, hmax y hy hi hm] with w hw he
    exact ⟨interior_subset hw.2, hmy.trans_eq he.symm⟩
  have hsub := hconn.mapsTo_of_eventually_mem (hL m) (fun _ hy ↦ hf.continuousAt (hD.mem_nhds hy))
    (fun y hy hym ↦ Or.inl (hlocal y hy hym)) hz.1.1 (hlocal z hz.1.1 ⟨hz.1.2, le_rfl⟩)
  exact hpx.not_ge (hxm.trans (closure_minimal hsub.image_subset (hL m) hp).2)
