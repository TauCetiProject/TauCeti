/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The cocompact filter under proper maps, and maps that are proper on a larger set

A proper map `f : X → Y` pulls the cocompact filter of `Y` back to that of `X`
(`IsProperMap.comap_cocompact`).

The image of a closed set on which a map is continuous is closed, provided the set lies in a set
whose intersection with every preimage of a compact set is compact. The target is a Hausdorff
compactly coherent space.

For a map continuous on a set `N` whose intersection with every preimage of a compact set is
compact, a property holding near the points of `N` over `y₀` holds at the points of `N` over every
point near `y₀` (`ContinuousOn.eventually_nhds_fiber_of_isCompact_inter_preimage`): the
restriction to `N` is proper, hence closed.
-/

public section

open Filter in
/-- The cocompact filter of the source of a proper map is the pullback of the cocompact filter of
the target. In particular this holds for closed embeddings
(`Topology.IsClosedEmbedding.isProperMap`). -/
theorem IsProperMap.comap_cocompact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsProperMap f) : comap f (cocompact Y) = cocompact X :=
  (comap_cocompact_le hf.continuous).antisymm <| Tendsto.le_comap <|
    hasBasis_cocompact.tendsto_right_iff.2 fun _ hK ↦ (hf.isCompact_preimage hK).compl_mem_cocompact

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

open Filter Topology in
/-- If `f` is continuous on `N`, the points of `N` over every compact set form a compact set, and
`p` holds near every point of `N` over `y₀`, then for `y` close enough to `y₀`, `p` holds at every
point of `N` over `y`: the restriction of `f` to `N` is a proper map, hence closed
(`IsClosedMap.eventually_nhds_fiber`). -/
theorem _root_.ContinuousOn.eventually_nhds_fiber_of_isCompact_inter_preimage {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [CompactlyCoherentSpace Y] {f : X → Y}
    {N : Set X} (hf : ContinuousOn f N)
    (hprop : ∀ K : Set Y, IsCompact K → IsCompact (N ∩ f ⁻¹' K)) {p : X → Prop} (y₀ : Y)
    (H : ∀ x ∈ N, f x = y₀ → ∀ᶠ x' in 𝓝[N] x, p x') :
    ∀ᶠ y in 𝓝 y₀, ∀ x ∈ N, f x = y → p x := by
  have hp : IsProperMap (N.domRestrict f) := isProperMap_iff_isCompact_preimage.2
    ⟨hf.domRestrict, fun K hK => by
      rw [Subtype.isCompact_iff, Set.domRestrict_eq, Set.preimage_comp, Subtype.image_preimage_coe]
      exact hprop K hK⟩
  filter_upwards [hp.isClosedMap.eventually_nhds_fiber (p := fun x : N => p x) y₀ fun x hx =>
    (eventually_nhds_subtype_iff N x p).2 (H x x.property hx)] with y hy x hxN hxy
  exact hy ⟨x, hxN⟩ hxy
