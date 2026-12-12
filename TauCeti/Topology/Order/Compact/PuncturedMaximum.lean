/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Connected.Clopen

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

namespace TauCeti

/-- On a connected set compact away from `p`, a function satisfying the strong maximum
principle in the interior is bounded by the boundary and puncture values. -/
theorem le_max_of_isPreconnected_of_isCompact_diff_ball {X Y : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Y] {D : Set X} (hD : IsOpen D)
    (hconn : IsPreconnected D) {f : X → Y} (hf : Continuous f) {p : Y}
    (hp : p ∈ closure (f '' D)) {K : Set Y} (hK : IsClosed K) (hpK : p ∈ K)
    (hcompact : ∀ r > 0, IsCompact ((D ∩ f ⁻¹' K) \ f ⁻¹' ball p r)) {g : Y → ℝ}
    (hg : ContinuousOn g K) {c : ℝ} (hb : ∀ z ∈ D, f z ∈ frontier K → g (f z) ≤ c)
    (hmax : ∀ z ∈ D, f z ∈ interior K → IsLocalMax (g ∘ f) z →
      ∀ᶠ y in 𝓝 z, g (f y) = g (f z)) {x : X} (hx : x ∈ D) (hxK : f x ∈ K) :
    g (f x) ≤ max c (g p) := by
  by_contra! hcon
  have hsmall := (hg p hpK).eventually (Iio_mem_nhds ((le_max_right _ _).trans_lt hcon))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hsmall
  have houtside : f x ∉ ball p r := fun h ↦ lt_irrefl _ (hball ⟨h, hxK⟩)
  have hc : ContinuousOn (g ∘ f) (f ⁻¹' K) := hg.comp hf.continuousOn (fun _ hx ↦ hx)
  obtain ⟨z, hz, hbest⟩ := (hcompact r hr).exists_isMaxOn ⟨x, ⟨hx, hxK⟩, houtside⟩
    (hc.mono fun y hy ↦ hy.1.2)
  let m := g (f z)
  have hxm : g (f x) ≤ m := isMaxOn_iff.mp hbest x ⟨⟨hx, hxK⟩, houtside⟩
  have hall (y : X) (hy : y ∈ D) (hyK : f y ∈ K) : g (f y) ≤ m := by
    by_cases hr : f y ∈ ball p r
    · exact (hball ⟨hr, hyK⟩).le.trans hxm
    · exact isMaxOn_iff.mp hbest y ⟨⟨hy, hyK⟩, hr⟩
  let L := K ∩ g ⁻¹' {m}
  have hL : IsClosed L := hg.preimage_isClosed_of_isClosed hK isClosed_singleton
  have hop : IsOpen (D ∩ f ⁻¹' L) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨hy, hyK, hym⟩
    have hym' : g (f y) = m := hym
    have hi : f y ∈ interior K := by
      by_contra h
      have hbad := hb y hy ⟨subset_closure hyK, h⟩
      linarith [le_max_left c (g p)]
    have hneigh := (hD.inter (isOpen_interior.preimage hf)).mem_nhds ⟨hy, hi⟩
    have hm : IsLocalMax (g ∘ f) y := by
      filter_upwards [hneigh] with w hw
      exact (hall w hw.1 (interior_subset hw.2)).trans_eq hym'.symm
    filter_upwards [hneigh, hmax y hy hi hm] with w hw he
    exact ⟨hw.1, interior_subset hw.2, he.trans hym'⟩
  have hsub := hconn.subset_of_closure_inter_subset hop
    ⟨z, hz.1.1, hz.1.1, hz.1.2, rfl⟩
    (fun y hy ↦ ⟨hy.2, closure_minimal inter_subset_right (hL.preimage hf) hy.1⟩)
  have hpL : p ∈ L := by
    refine closure_minimal ?_ hL hp
    rintro _ ⟨y, hy, rfl⟩
    exact (hsub hy).2
  have hpm : g p = m := hpL.2
  linarith [le_max_right c (g p)]

end TauCeti
