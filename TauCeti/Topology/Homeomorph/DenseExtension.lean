/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ClusterSet

import TauCeti.Topology.ClusterSet.Fiber

/-!
# Extension over totally disconnected fibers

For a continuous map from a dense subset into a compact Hausdorff space, preconnected approach
regions make the cluster set preconnected (`TauCeti.isPreconnected_clusterSetOn`). If the map
commutes with continuous projections to a Hausdorff base,
`TauCeti.clusterSetOn_subset_preimage_singleton_of_tendsto_comp` places this cluster set in a
single fiber. A totally disconnected fiber gives at most one cluster value. Compactness gives
a limit (`TauCeti.exists_tendsto_of_clusterSetOn_subsingleton`),
and `Dense.continuous_extend` gives continuity of `Dense.extend`.

## Main results

* `Dense.continuous_extend_and_comp_eq_of_totallyDisconnected_fibers` extends a continuous
  map from a dense subset and preserves its commuting relation.
* `Dense.leftInverse_of_subtype` promotes a left inverse on dense-subset maps to a left inverse
  of their continuous extensions using `Continuous.ext_on`.
* `Homeomorph.exists_extend_of_totallyDisconnected_fibers` extends a homeomorphism by applying
  the extension criterion in both directions.
-/

public section

open Filter Set Topology

universe u v w

variable {X : Type u} {Y : Type v} {B : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] {U : Set X} {V : Set Y}

/-- Suppose `f : U → Y` is continuous on a dense subset, its composition with `q : Y → B`
agrees with a continuous map `b : X → B`, and `q` is continuous with totally disconnected
fibers. If `Y` is compact Hausdorff, `B` is Hausdorff and the approach regions of `U` at
points outside `U` can be chosen preconnected, then `Dense.extend` is continuous and its
composition with `q` equals `b`. -/
theorem Dense.continuous_extend_and_comp_eq_of_totallyDisconnected_fibers
    [CompactSpace Y] [T2Space Y] [T2Space B] (hU : Dense U) {f : U → Y} (hf : Continuous f)
    {q : Y → B} (hq : Continuous q) (hFiber : ∀ b, IsTotallyDisconnected (q ⁻¹' {b}))
    {b : X → B} (hb : Continuous b) (hrel : ∀ x : U, q (f x) = b x.val)
    (hApproach : ∀ x ∉ U, TauCeti.IsPreconnectedApproachAt U x) :
    Continuous (hU.extend f) ∧ q ∘ hU.extend f = b := by
  have hOn (x : U) : hU.extend f x.val = f x := hU.extend_eq hf x
  have hcont : Continuous (hU.extend f) := hU.continuous_extend fun x ↦ by
    by_cases hx : x ∈ U
    · refine ⟨f ⟨x, hx⟩, ?_⟩
      rw [← nhds_subtype_eq_comap]
      exact hf.continuousAt
    have hWithin : ContinuousOn (hU.extend f) U :=
      continuousOn_iff_continuous_domRestrict.mpr (hf.congr fun z ↦ (hOn z).symm)
    have hEq : b =ᶠ[𝓝[U] x] q ∘ hU.extend f :=
      eventually_nhdsWithin_of_forall fun z hz ↦
        ((congrArg q (hOn ⟨z, hz⟩)).trans (hrel ⟨z, hz⟩)).symm
    have ht : Tendsto (q ∘ hU.extend f) (𝓝[U] x) (𝓝 (b x)) :=
      (hb.tendsto x |>.mono_left nhdsWithin_le_nhds).congr' hEq
    have hsub := TauCeti.clusterSetOn_subset_preimage_singleton_of_tendsto_comp hq ht
    have hpre := TauCeti.isPreconnected_clusterSetOn isCompact_univ (mapsTo_univ _ _) hWithin
      (hApproach x hx)
    obtain ⟨y, hy⟩ := TauCeti.exists_tendsto_of_clusterSetOn_subsingleton
      isCompact_univ (mapsTo_univ _ _) (hU x) (hFiber (b x) _ hsub hpre)
    refine ⟨y, ?_⟩
    rw [show f = hU.extend f ∘ Subtype.val from funext fun z ↦ (hOn z).symm,
      ← tendsto_map'_iff, subtypeVal_map_comap]
    exact hy
  exact ⟨hcont, Continuous.ext_on hU (hq.comp hcont) hb fun z hz ↦
    (congrArg q (hOn ⟨z, hz⟩)).trans (hrel ⟨z, hz⟩)⟩

/-- If continuous `F` and `G` extend subtype maps `f` and `g`, a left inverse relation on the
dense domain of `f` gives a left inverse relation on the ambient space. -/
theorem Dense.leftInverse_of_subtype [T2Space X] (hU : Dense U) {f : U → V} {g : V → U}
    (hgf : Function.LeftInverse g f) {F : X → Y} {G : Y → X}
    (hF : Continuous F) (hG : Continuous G) (hf : ∀ x : U, F x.val = (f x).val)
    (hg : ∀ y : V, G y.val = (g y).val) : Function.LeftInverse G F := by
  refine congrFun (Continuous.ext_on hU (hG.comp hF) continuous_id fun x hx ↦ ?_)
  calc
    G (F x) = G (f ⟨x, hx⟩).val := congrArg G (hf ⟨x, hx⟩)
    _ = (g (f ⟨x, hx⟩)).val := hg _
    _ = x := congrArg Subtype.val (hgf ⟨x, hx⟩)

/-- A homeomorphism between dense subsets of compact Hausdorff spaces extends over continuous
projections with totally disconnected fibers to a common Hausdorff base, provided both subsets
have preconnected approach regions at points of their complements. -/
theorem Homeomorph.exists_extend_of_totallyDisconnected_fibers [CompactSpace X] [T2Space X]
    [CompactSpace Y] [T2Space Y] [T2Space B] (e : U ≃ₜ V) (hU : Dense U) (hV : Dense V)
    {p : X → B} {q : Y → B} (hp : Continuous p) (hq : Continuous q)
    (hpFiber : ∀ b, IsTotallyDisconnected (p ⁻¹' {b}))
    (hqFiber : ∀ b, IsTotallyDisconnected (q ⁻¹' {b}))
    (hrel : ∀ x : U, q (e x).val = p x.val)
    (hUApproach : ∀ x ∉ U, TauCeti.IsPreconnectedApproachAt U x)
    (hVApproach : ∀ y ∉ V, TauCeti.IsPreconnectedApproachAt V y) :
    ∃ E : X ≃ₜ Y, (∀ x : U, E x.val = (e x).val) ∧ q ∘ E = p := by
  have hrel' (y : V) : p (e.symm y).val = q y.val := by
    rw [← hrel (e.symm y), e.apply_symm_apply]
  have hf : Continuous (Subtype.val ∘ e) := continuous_subtypeVal.comp e.continuous
  have hg : Continuous (Subtype.val ∘ e.symm) := continuous_subtypeVal.comp e.symm.continuous
  obtain ⟨hF, hFq⟩ :=
    hU.continuous_extend_and_comp_eq_of_totallyDisconnected_fibers hf hq hqFiber hp hrel hUApproach
  obtain ⟨hG, _⟩ :=
    hV.continuous_extend_and_comp_eq_of_totallyDisconnected_fibers hg hp hpFiber hq hrel' hVApproach
  have hFOn (x : U) : hU.extend (Subtype.val ∘ e) x.val = (e x).val := hU.extend_eq hf x
  have hGOn (y : V) : hV.extend (Subtype.val ∘ e.symm) y.val = (e.symm y).val := hV.extend_eq hg y
  exact ⟨{ toFun := hU.extend (Subtype.val ∘ e)
           invFun := hV.extend (Subtype.val ∘ e.symm)
           left_inv := hU.leftInverse_of_subtype e.symm_apply_apply hF hG hFOn hGOn
           right_inv := hV.leftInverse_of_subtype e.apply_symm_apply hG hF hGOn hFOn
           continuous_toFun := hF
           continuous_invFun := hG }, hFOn, hFq⟩
