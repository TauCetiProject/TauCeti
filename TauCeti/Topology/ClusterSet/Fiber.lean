/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.TotallyDisconnected
public import TauCeti.Topology.ClusterSet
public import TauCeti.Topology.MapClusterPt.Composition

/-!
# Cluster sets in fibers

`TauCeti.clusterSetOn_subset_preimage_singleton_of_tendsto_comp` places the cluster set of a
map approaching within a subset in a fiber of a continuous projection when the composite
converges in a Hausdorff base. It uses `MapClusterPt.eq_of_tendsto_comp`.

`Dense.continuous_extend_and_comp_eq_of_totallyDisconnected_fibers` uses this fiber inclusion to
extend a map from a dense subset when its range has compact closure. At points outside the
subset, preconnected approach regions and totally disconnected fibers give subsingleton cluster
sets. The compact Hausdorff range closure supplies the regularity used by the closure extension
criterion. Composing with the subtype inclusion gives the extension into the Hausdorff codomain.
-/

public section

open Filter Set Topology

universe u v w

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

private theorem Dense.continuous_extend_and_comp_eq_of_compact_codomain
    {X : Type u} {Y : Type v} {B : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] [CompactSpace Y] [T2Space Y] [T2Space B] {U : Set X} (hU : Dense U)
    {f : U → Y} (hf : Continuous f) {q : Y → B} (hq : Continuous q)
    {b : X → B} (hb : Continuous b) (hrel : ∀ x : U, q (f x) = b x.val)
    (hFiber : ∀ x ∉ U, IsTotallyDisconnected (q ⁻¹' {b x}))
    (hApproach : ∀ x ∉ U, TauCeti.IsPreconnectedApproachAt U x) :
    Continuous (hU.extend f) ∧ q ∘ hU.extend f = b := by
  have hOn (x : U) : hU.extend f x.val = f x := hU.extend_eq hf x
  have hWithin : ContinuousOn (hU.extend f) U :=
    continuousOn_iff_continuous_domRestrict.2 (hf.congr fun x ↦ (hOn x).symm)
  have hRange := mapsTo_univ (hU.extend f) U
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
      (TauCeti.isPreconnected_clusterSetOn isCompact_univ hRange hWithin (hApproach x hx))
  obtain ⟨F, hF, hFOn⟩ :=
    TauCeti.exists_continuousOn_closure_eqOn hWithin isCompact_univ hRange hFrontier
  have hFcont : Continuous F := by rwa [hU.closure_eq, continuousOn_univ] at hF
  have hExt : hU.extend f = F := hU.extend_unique
    (fun x : U ↦ (hFOn x.property).trans (hOn x)) hFcont
  have hcont : Continuous (hU.extend f) := hExt.symm ▸ hFcont
  exact ⟨hcont, Continuous.ext_on hU (hq.comp hcont) hb hCompOn⟩

/-- Let `f : U → Y` be a continuous map on a dense subset with compact range closure in a
Hausdorff space. Suppose `q : Y → B` and `b : X → B` are continuous maps into a Hausdorff space
and `q (f x) = b x` on `U`. If at each `x ∉ U` the approach regions from `U` can be chosen
preconnected and the fiber of `q` over `b x` is totally disconnected, then `Dense.extend` is
continuous and its composite with `q` equals `b`. -/
theorem Dense.continuous_extend_and_comp_eq_of_totallyDisconnected_fibers
    {X : Type u} {Y : Type v} {B : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] [T2Space Y] [T2Space B] {U : Set X} (hU : Dense U) {f : U → Y}
    (hf : Continuous f) (hcompact : IsCompact (closure (range f))) {q : Y → B} (hq : Continuous q)
    {b : X → B} (hb : Continuous b) (hrel : ∀ x : U, q (f x) = b x.val)
    (hFiber : ∀ x ∉ U, IsTotallyDisconnected (q ⁻¹' {b x}))
    (hApproach : ∀ x ∉ U, TauCeti.IsPreconnectedApproachAt U x) :
    Continuous (hU.extend f) ∧ q ∘ hU.extend f = b := by
  let K := closure (range f)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
  have hMem (x : U) : f x ∈ K := subset_closure (mem_range_self x)
  let fK := K.codRestrict f hMem
  have hfK : Continuous fK := hf.codRestrict hMem
  have hFiberK (x : X) (hx : x ∉ U) :
      IsTotallyDisconnected ((q ∘ (Subtype.val : K → Y)) ⁻¹' {b x}) := by
    rw [preimage_comp]
    refine IsEmbedding.subtypeVal.isTotallyDisconnected (fun s hs ↦ ?_)
    exact hFiber x hx s (hs.trans (image_preimage_subset _ _))
  obtain ⟨hcont, hcomp⟩ := hU.continuous_extend_and_comp_eq_of_compact_codomain
    hfK (hq.comp continuous_subtypeVal) hb (fun x ↦ hrel x) hFiberK hApproach
  have hContinuous : Continuous (Subtype.val ∘ hU.extend fK) :=
    continuous_subtypeVal.comp hcont
  have hExt : hU.extend f = Subtype.val ∘ hU.extend fK :=
    hU.extend_unique (fun x ↦ congrArg Subtype.val (hU.extend_eq hfK x)) hContinuous
  rw [hExt]
  exact ⟨hContinuous, hcomp⟩
