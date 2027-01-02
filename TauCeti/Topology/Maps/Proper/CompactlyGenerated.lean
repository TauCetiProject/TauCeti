/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.CocompactMap
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Topology.Compactness.Compact

/-!
# Maps that are proper on a set

Let `f` be a map which is continuous on a set `N` whose intersection with every preimage `f ⁻¹' K`
of a compact set is compact. If the target is a Hausdorff compactly coherent space, then the
restriction of `f` to `N` is a proper map
(`ContinuousOn.isProperMap_domRestrict_of_isCompact_inter_preimage`), hence closed. This has two
consequences:

* the image of a closed set on which a map is continuous is closed, provided the set lies in a set
  whose intersection with every preimage of a compact set is compact
  (`IsClosed.image_of_isCompact_inter_preimage`);
* a property holding near the points of `N` over `y₀` holds at the points of `N` over every point
  near `y₀` (`ContinuousOn.eventually_nhds_fiber_of_isCompact_inter_preimage`).

If `g ∘ f` has compact intersections `C ∩ (g ∘ f) ⁻¹' L` for all compact `L`, then so do `f` on `C`
(`ContinuousOn.isCompact_inter_preimage_of_comp`) and `g` on `f '' C`
(`ContinuousOn.isCompact_image_inter_preimage_of_comp`). These hold without the assumption that the
target is compactly coherent.

A family of points `a : ι → X` with `a → ∞`, that is, such that every compact set contains `aᵢ` for
finitely many `i` only, has closed range if `X` is a `T₁` compactly coherent space
(`Filter.Tendsto.isClosed_range_of_cofinite_cocompact`).

A bundled cocompact map into a Hausdorff compactly coherent space is proper
(`CocompactMap.isProperMap`).
-/

public section

/-- If `f` is continuous on `N` and the points of `N` over every compact set form a compact set,
then the restriction of `f` to `N` is a proper map. -/
theorem _root_.ContinuousOn.isProperMap_domRestrict_of_isCompact_inter_preimage {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [CompactlyCoherentSpace Y] {f : X → Y}
    {N : Set X} (hf : ContinuousOn f N)
    (hprop : ∀ K : Set Y, IsCompact K → IsCompact (N ∩ f ⁻¹' K)) :
    IsProperMap (N.domRestrict f) :=
  isProperMap_iff_isCompact_preimage.2 ⟨hf.domRestrict, fun K hK ↦ by
    rw [Subtype.isCompact_iff, Set.domRestrict_eq, Set.preimage_comp, Subtype.image_preimage_coe]
    exact hprop K hK⟩

/-- The image of a closed set `S` on which `f` is continuous is closed, provided `S` lies in a set
`N` whose intersection with every preimage `f ⁻¹' K` of a compact set is compact. -/
theorem _root_.IsClosed.image_of_isCompact_inter_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactlyCoherentSpace Y] {f : X → Y} {S N : Set X}
    (hS : IsClosed S) (hcont : ContinuousOn f S) (hSN : S ⊆ N)
    (hprop : ∀ K : Set Y, IsCompact K → IsCompact (N ∩ f ⁻¹' K)) : IsClosed (f '' S) := by
  have himgclosed := (hcont.isProperMap_domRestrict_of_isCompact_inter_preimage fun K hK ↦ by
    rw [← Set.inter_eq_left.2 hSN, Set.inter_assoc]
    exact (hprop K hK).inter_left hS).isClosedMap _ isClosed_univ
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
  have hp := hf.isProperMap_domRestrict_of_isCompact_inter_preimage hprop
  filter_upwards [hp.isClosedMap.eventually_nhds_fiber (p := fun x : N => p x) y₀ fun x hx =>
    (eventually_nhds_subtype_iff N x p).2 (H x x.property hx)] with y hy x hxN hxy
  exact hy ⟨x, hxN⟩ hxy

open Filter Set Set.Notation in
/-- The range of a family of points that tends to infinity along the cofinite filter is closed: it
meets each compact set in a finite set. -/
theorem _root_.Filter.Tendsto.isClosed_range_of_cofinite_cocompact {ι X : Type*}
    [TopologicalSpace X] [T1Space X] [CompactlyCoherentSpace X] {a : ι → X}
    (ha : Tendsto a cofinite (cocompact X)) : IsClosed (range a) := by
  refine (CompactlyCoherentSpace.isClosed_iff _).2 fun K hK ↦ Set.Finite.isClosed ?_
  have h : (range a ∩ K).Finite :=
    ((tendsto_cofinite_cocompact_iff.1 ha K hK).image a).subset (image_preimage_eq_range_inter).ge
  refine (h.preimage Subtype.val_injective.injOn).subset fun x hx ↦ ⟨hx, x.property⟩

section Comp

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : X → Y} {g : Y → Z} {C : Set X}

/-- If `g ∘ f` is proper on `C`, in the sense that the points of `C` over every compact set form a
compact set, then so is `f`. -/
theorem _root_.ContinuousOn.isCompact_inter_preimage_of_comp [T2Space Y] (hf : ContinuousOn f C)
    (hg : Continuous g) (hgf : ∀ L : Set Z, IsCompact L → IsCompact (C ∩ (g ∘ f) ⁻¹' L))
    {K : Set Y} (hK : IsCompact K) : IsCompact (C ∩ f ⁻¹' K) := by
  -- `C ∩ f⁻¹(K)` is the part of the compact set `C ∩ (g ∘ f)⁻¹(g(K))` that `f` sends into `K`.
  have hKg : f ⁻¹' K ⊆ (g ∘ f) ⁻¹' (g '' K) := fun _ hx ↦ Set.mem_image_of_mem g hx
  have h := (hgf _ (hK.image hg)).inter_preimage (hf.mono Set.inter_subset_left) hK.isClosed
  rwa [Set.inter_assoc, Set.inter_eq_right.2 hKg] at h

/-- If `g ∘ f` is proper on `C`, in the sense that the points of `C` over every compact set form a
compact set, then `g` is proper on `f '' C`. -/
theorem _root_.ContinuousOn.isCompact_image_inter_preimage_of_comp (hf : ContinuousOn f C)
    (hgf : ∀ L : Set Z, IsCompact L → IsCompact (C ∩ (g ∘ f) ⁻¹' L)) {L : Set Z}
    (hL : IsCompact L) : IsCompact (f '' C ∩ g ⁻¹' L) := by
  rw [← Set.image_inter_preimage]
  exact (hgf L hL).image_of_continuousOn (hf.mono Set.inter_subset_left)

end Comp

/-- A cocompact map into a Hausdorff compactly coherent space, for instance a locally compact
Hausdorff space, is proper. -/
theorem _root_.CocompactMap.isProperMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [CompactlyCoherentSpace Y] (f : CocompactMap X Y) : IsProperMap f :=
  isProperMap_iff_tendsto_cocompact.2 ⟨map_continuous f, cocompact_tendsto f⟩
