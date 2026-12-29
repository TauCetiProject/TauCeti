/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.TotallyDisconnected
public import TauCeti.Topology.ClusterSet

/-!
# Cluster sets in fibers

If the composite of a map with a projection tends to a point in a Hausdorff base, then each
cluster value at which the projection is continuous lies in the fiber over that point.
`MapClusterPt.eq_of_tendsto_comp` states this for an arbitrary filter, and
`TauCeti.clusterSetOn_subset_preimage_singleton_of_tendsto_comp` applies it to approach within a
subset.

`Dense.continuous_extend_and_comp_eq_of_totallyDisconnected_fibers` uses this fiber inclusion to
extend a map from a dense subset when its range has compact closure. At points outside the
subset, preconnected approach regions and totally disconnected fibers give subsingleton cluster
sets. The closure extension criterion then gives a continuous extension.
-/

public section

open Filter Set Topology

universe u v w

/-- If `q ∘ f` tends to `b` in a Hausdorff space and `q` is continuous at a cluster value `y`
of `f` along the same filter, then `q y = b`. -/
theorem MapClusterPt.eq_of_tendsto_comp {ι : Type u} {Y : Type v} {B : Type w}
    [TopologicalSpace Y] [TopologicalSpace B] [T2Space B] {l : Filter ι} {f : ι → Y}
    {q : Y → B} {y : Y} {b : B} (hy : MapClusterPt y l f) (hq : ContinuousAt q y)
    (h : Tendsto (q ∘ f) l (𝓝 b)) : q y = b := by
  have : NeBot l := (hy.clusterPt.neBot.mono inf_le_right).of_map
  exact h.mapClusterPt_iff_eq.1 (hy.continuousAt_comp hq)

namespace TauCeti

/-- If `q ∘ f` converges to `b` as `x` approaches `a` within `U`, every cluster value of `f`
along that approach lies in the fiber of the continuous map `q` over `b`. -/
theorem clusterSetOn_subset_preimage_singleton_of_tendsto_comp {X : Type u} {Y : Type v}
    {B : Type w} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B] [T2Space B]
    {U : Set X} {f : X → Y} {q : Y → B} {a : X} {b : B} (hq : Continuous q)
    (h : Tendsto (q ∘ f) (𝓝[U] a) (𝓝 b)) : clusterSetOn f U a ⊆ q ⁻¹' {b} := by
  intro y hy
  exact mem_singleton_iff.2 ((mem_clusterSetOn_iff.1 hy).eq_of_tendsto_comp hq.continuousAt h)

end TauCeti

/-- Let `f : U → Y` be a continuous map on a dense subset with compact range closure in a regular
Hausdorff space. Suppose `q : Y → B` and `b : X → B` are continuous maps into a Hausdorff space
and `q (f x) = b x` on `U`. If at each `x ∉ U` the approach regions from `U` can be chosen
preconnected and the fiber of `q` over `b x` is totally disconnected, then `Dense.extend` is
continuous and its composite with `q` equals `b`. -/
theorem Dense.continuous_extend_and_comp_eq_of_totallyDisconnected_fibers
    {X : Type u} {Y : Type v} {B : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] [T3Space Y] [T2Space B] {U : Set X} (hU : Dense U) {f : U → Y}
    (hf : Continuous f) (hcompact : IsCompact (closure (range f))) {q : Y → B} (hq : Continuous q)
    {b : X → B} (hb : Continuous b) (hrel : ∀ x : U, q (f x) = b x.val)
    (hFiber : ∀ x ∉ U, IsTotallyDisconnected (q ⁻¹' {b x}))
    (hApproach : ∀ x ∉ U, TauCeti.IsPreconnectedApproachAt U x) :
    Continuous (hU.extend f) ∧ q ∘ hU.extend f = b := by
  have hOn (x : U) : hU.extend f x.val = f x := hU.extend_eq hf x
  have hRestrict : U.domRestrict (hU.extend f) = f := by
    funext x
    rw [domRestrict_apply, hOn]
  have hWithin : ContinuousOn (hU.extend f) U := by
    rw [continuousOn_iff_continuous_domRestrict, hRestrict]
    exact hf
  have hRange : MapsTo (hU.extend f) U (closure (range f)) := by
    rw [mapsTo_iff_image_subset, ← range_domRestrict, hRestrict]
    exact subset_closure
  have hCompOn : EqOn (q ∘ hU.extend f) b U := by
    intro x hx
    rw [Function.comp_apply, hOn ⟨x, hx⟩]
    exact hrel ⟨x, hx⟩
  have hFrontier (x : X) (_ : x ∈ frontier U) :
      (TauCeti.clusterSetOn (hU.extend f) U x).Subsingleton := by
    by_cases hx : x ∈ U
    · rw [TauCeti.clusterSetOn_eq_singleton_of_continuousWithinAt hx (hWithin x hx)]
      exact subsingleton_singleton
    have ht : Tendsto (q ∘ hU.extend f) (𝓝[U] x) (𝓝 (b x)) :=
      ((hb.tendsto x).mono_left nhdsWithin_le_nhds).congr' hCompOn.symm.eventuallyEq_nhdsWithin
    exact hFiber x hx _ (TauCeti.clusterSetOn_subset_preimage_singleton_of_tendsto_comp hq ht)
      (TauCeti.isPreconnected_clusterSetOn hcompact hRange hWithin (hApproach x hx))
  obtain ⟨F, hF, hFOn⟩ :=
    TauCeti.exists_continuousOn_closure_eqOn hWithin hcompact hRange hFrontier
  have hFcont : Continuous F := by rwa [hU.closure_eq, continuousOn_univ] at hF
  have hExt : hU.extend f = F := hU.extend_unique
    (fun x : U ↦ (hFOn x.property).trans (hOn x)) hFcont
  have hcont : Continuous (hU.extend f) := hExt.symm ▸ hFcont
  exact ⟨hcont, Continuous.ext_on hU (hq.comp hcont) hb hCompOn⟩
