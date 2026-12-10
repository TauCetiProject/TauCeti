/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Compact preimages under maps continuous up to the frontier

Let `Ω` be an open set with compact closure, and let `u` be continuous on `closure Ω` away from a
set `C` of exceptional frontier points, sending the rest of the frontier outside a set `S`, and
tending to infinity (along the cocompact filter) at the points of `C`. Then the points of `Ω` that
`u` sends into a compact subset `K` of `S` form a compact set
(`TauCeti.isCompact_inter_preimage_of_mapsTo_frontier`): they cannot accumulate at a frontier point
outside `C`, which `u` sends outside `S`, nor at a point of `C`, near which `u` leaves `K`. So the
restriction of `u` to a map from `Ω` to `S` is proper
(`TauCeti.isProperMap_restrict_of_mapsTo_frontier`).

This is how a holomorphic map from a Jordan domain onto a strip, which sends the frontier to the
two boundary lines and the corners to the two ends, becomes a proper map of the open sets: the
form in which a branched cover of the strip enters the symmetric-product description of
holomorphic discs in Heegaard Floer homology.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Compact preimages under a map continuous up to the frontier.** Let `Ω` be an open set with
compact closure, disjoint from a set `C`, and let `u` be continuous on `closure Ω \ C`, send
`frontier Ω \ C` outside `S`, and tend to infinity at every point of `C` within
`closure Ω \ C`. Then for every compact `K ⊆ S`, the set of points of `Ω` sent into `K` is
compact. -/
theorem isCompact_inter_preimage_of_mapsTo_frontier [T2Space Y] {Ω C : Set X} {S K : Set Y}
    {u : X → Y} (hΩo : IsOpen Ω) (hΩc : IsCompact (closure Ω)) (hΩC : Disjoint Ω C)
    (hu : ContinuousOn u (closure Ω \ C)) (hfr : MapsTo u (frontier Ω \ C) Sᶜ)
    (hC : ∀ p ∈ C, Tendsto u (𝓝[closure Ω \ C] p) (cocompact Y)) (hK : IsCompact K)
    (hKS : K ⊆ S) : IsCompact (Ω ∩ u ⁻¹' K) := by
  set A := (closure Ω \ C) ∩ u ⁻¹' K
  -- `A` is the set in question: a point of `A` on the frontier would be sent outside `S`
  have hA : A = Ω ∩ u ⁻¹' K := by
    refine Subset.antisymm (fun w ⟨⟨hw, hwC⟩, hwK⟩ => ⟨?_, hwK⟩) fun w ⟨hwΩ, hwK⟩ =>
      ⟨⟨subset_closure hwΩ, hΩC.notMem_of_mem_left hwΩ⟩, hwK⟩
    by_contra hwΩ
    exact hfr ⟨⟨hw, by rwa [hΩo.interior_eq]⟩, hwC⟩ (hKS hwK)
  rw [← hA]
  refine hΩc.of_isClosed_subset (isClosed_of_closure_subset fun w hw => ?_)
    (inter_subset_left.trans sdiff_subset)
  have : (𝓝[A] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hw
  have hwΩ : w ∈ closure Ω :=
    closure_minimal (inter_subset_left.trans sdiff_subset) isClosed_closure hw
  have hAK : Tendsto u (𝓝[A] w) (𝓟 K) :=
    tendsto_principal.2 (eventually_nhdsWithin_of_forall fun _ hx => hx.2)
  by_cases hwC : w ∈ C
  · -- near a point of `C` the map leaves every compact set, so `A` does not accumulate there
    have h := tendsto_inf.2 ⟨(hC w hwC).mono_left (nhdsWithin_mono _ inter_subset_left), hAK⟩
    rw [inf_principal_eq_bot.2 hK.compl_mem_cocompact] at h
    exact (h.neBot.ne rfl).elim
  · exact ⟨⟨hwΩ, hwC⟩, hK.isClosed.mem_of_tendsto
      (((hu w ⟨hwΩ, hwC⟩).mono inter_subset_left).tendsto) (tendsto_principal.1 hAK)⟩

/-- **A map continuous up to the frontier restricts to a proper map.** Let `Ω` be an open set
with compact closure, disjoint from a set `C`, and let `u` be continuous on `closure Ω \ C`, map
`Ω` into `S` and `frontier Ω \ C` outside `S`, and tend to infinity at every point of `C` within
`closure Ω \ C`. Then `u` is a proper map from `Ω` to `S`. -/
theorem isProperMap_restrict_of_mapsTo_frontier [T2Space Y] {Ω C : Set X} {S : Set Y}
    [CompactlyCoherentSpace S] {u : X → Y} (hΩo : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩC : Disjoint Ω C) (hu : ContinuousOn u (closure Ω \ C)) (hΩS : MapsTo u Ω S)
    (hfr : MapsTo u (frontier Ω \ C) Sᶜ)
    (hC : ∀ p ∈ C, Tendsto u (𝓝[closure Ω \ C] p) (cocompact Y)) :
    IsProperMap (hΩS.restrict u Ω S) := by
  have hΩ : Ω ⊆ closure Ω \ C := fun w hw => ⟨subset_closure hw, hΩC.notMem_of_mem_left hw⟩
  refine isProperMap_iff_isCompact_preimage.2 ⟨(hu.mono hΩ).mapsToRestrict hΩS, fun K hK => ?_⟩
  rw [Subtype.isCompact_iff]
  have himg : ((↑) : Ω → X) '' (hΩS.restrict u Ω S ⁻¹' K) = Ω ∩ u ⁻¹' ((↑) '' K) := by
    ext w
    constructor
    · rintro ⟨w, hwK, rfl⟩
      exact ⟨w.property, _, hwK, rfl⟩
    · rintro ⟨hw, k, hk, hkw⟩
      refine ⟨⟨w, hw⟩, ?_, rfl⟩
      have hwk : hΩS.restrict u Ω S ⟨w, hw⟩ = k := Subtype.ext hkw.symm
      rwa [mem_preimage, hwk]
  rw [himg]
  exact isCompact_inter_preimage_of_mapsTo_frontier hΩo hΩc hΩC hu hfr hC
    (hK.image continuous_subtypeVal) (image_subset_iff.2 fun k _ => k.property)

end TauCeti
