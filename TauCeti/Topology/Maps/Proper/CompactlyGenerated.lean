/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Connected.Basic

/-!
# Closed images of closed sets under maps that are proper on a larger set

The image of a closed set on which a map is continuous is closed, provided the set lies in a set
whose intersection with every preimage of a compact set is compact. The target is a Hausdorff
compactly coherent space.

A proper map restricted to a connected component of the preimage of a set `s` is proper as a map
into `s` (`IsProperMap.codRestrict_connectedComponentIn`).
-/

public section

/-- The image of a closed set `S` on which `f` is continuous is closed, provided `S` lies in a set
`N` whose intersection with every preimage `f ⁻¹' K` of a compact set is compact. -/
theorem _root_.IsClosed.image_of_isCompact_inter_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactlyCoherentSpace Y] {f : X → Y} {S N : Set X}
    (hS : IsClosed S) (hcont : ContinuousOn f S) (hSN : S ⊆ N)
    (hprop : ∀ K : Set Y, IsCompact K → IsCompact (N ∩ f ⁻¹' K)) : IsClosed (f '' S) := by
  have hpre : ∀ K : Set Y, IsCompact K → IsCompact (S.domRestrict f ⁻¹' K) := by
    intro K hK
    rw [Subtype.isCompact_iff]
    have himg : ((↑) : S → X) '' (S.domRestrict f ⁻¹' K) = S ∩ (N ∩ f ⁻¹' K) := by
      ext z
      constructor
      · rintro ⟨⟨z, hz⟩, hzK, rfl⟩
        exact ⟨hz, hSN hz, hzK⟩
      · rintro ⟨hz, -, hzK⟩
        exact ⟨⟨z, hz⟩, hzK, rfl⟩
    rw [himg]
    exact (hprop K hK).inter_left hS
  have himgclosed := (isProperMap_iff_isCompact_preimage.2
    ⟨hcont.domRestrict, fun K hK ↦ hpre K hK⟩).isClosedMap _ isClosed_univ
  rwa [Set.image_univ, Set.range_domRestrict] at himgclosed

open Set in
/-- A proper map `f` restricted to a connected component `K` of the preimage `f⁻¹(s)` of a set `s`
is proper as a map into `s`. -/
theorem IsProperMap.codRestrict_connectedComponentIn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : IsProperMap f) (s : Set Y)
    [CompactlyCoherentSpace s] (x₀ : X) :
    IsProperMap (s.codRestrict (f ∘ Subtype.val : connectedComponentIn (f ⁻¹' s) x₀ → Y)
      fun k ↦ connectedComponentIn_subset (f ⁻¹' s) x₀ k.property) := by
  set K := connectedComponentIn (f ⁻¹' s) x₀
  have hs : ∀ k : K, (f ∘ Subtype.val) k ∈ s :=
    fun k ↦ connectedComponentIn_subset (f ⁻¹' s) x₀ k.property
  refine isProperMap_iff_isCompact_preimage.mpr ⟨(hf.continuous.comp
    continuous_subtypeVal).codRestrict hs, fun C hC ↦ ?_⟩
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  -- Over a compact subset of `s`, the points of `K` are those of its closure, since a point of
  -- `f⁻¹(s)` adherent to `K` lies in `K`.
  have heq : Subtype.val '' (s.codRestrict (f ∘ Subtype.val) hs ⁻¹' C) =
      closure K ∩ f ⁻¹' (Subtype.val '' C) := by
    ext y
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨subset_closure k.property, ⟨_, hk, rfl⟩⟩
    · rintro ⟨hyK, c, hc, hcy⟩
      have hys : y ∈ f ⁻¹' s := by
        rw [mem_preimage, ← hcy]
        exact c.property
      have hx₀ : x₀ ∈ f ⁻¹' s :=
        connectedComponentIn_nonempty_iff.mp (closure_nonempty_iff.mp ⟨y, hyK⟩)
      -- `insert y K` lies between `K` and its closure, so it is preconnected.
      have hins : IsPreconnected (insert y K) :=
        isPreconnected_connectedComponentIn.subset_closure (subset_insert y K)
          (insert_subset_iff.mpr ⟨hyK, subset_closure⟩)
      have hyK' : y ∈ K := hins.subset_connectedComponentIn
        (mem_insert_of_mem y (mem_connectedComponentIn hx₀))
        (insert_subset_iff.mpr ⟨hys, connectedComponentIn_subset _ x₀⟩) (mem_insert y K)
      refine ⟨⟨y, hyK'⟩, ?_, rfl⟩
      rw [mem_preimage, show s.codRestrict (f ∘ Subtype.val) hs ⟨y, hyK'⟩ = c from
        Subtype.ext hcy.symm]
      exact hc
  rw [heq]
  exact (hf.isCompact_preimage (hC.image continuous_subtypeVal)).inter_left isClosed_closure
