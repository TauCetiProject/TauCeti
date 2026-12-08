/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Supports of functions read in a chart

For an open partial homeomorphism `e` from `M` to `H` and a function `g` on `H` with values in a
type with a zero, `e.source.indicator (g ∘ e)` is `g` read in `e` and extended by `0` off the source
of `e`. This file relates its support to that of `g`, with no separation axiom on `M` except where
noted:

* `OpenPartialHomeomorph.eq_indicator_comp_of_support_subset`: a function supported in the source
  that is `g` read in `e` on the target is this extension;
* `OpenPartialHomeomorph.notMem_tsupport_indicator_comp`: a point of the source at whose image `g`
  vanishes nearby lies outside the closed support of the extension;
* `OpenPartialHomeomorph.tsupport_indicator_comp_mono`: the closed support of the extension shrinks
  with the support of `g`;
* `OpenPartialHomeomorph.hasCompactSupport_indicator_comp`: the extension of a compactly supported
  `g` whose closed support lies in the target is compactly supported, when the closed support of
  the extension lies in the source;
* `OpenPartialHomeomorph.isCompact_symm_image_tsupport_of_hasCompactSupport`: the image under
  `e⁻¹` of the closed support of a compactly supported `g` inside the target is compact;
* `OpenPartialHomeomorph.tsupport_indicator_comp_subset_image`: for Hausdorff `M`, the extension
  of such a `g` is supported in that compact image.
-/

public section

open Filter Function Set Topology

namespace OpenPartialHomeomorph

variable {M H β : Type*} [TopologicalSpace M] [TopologicalSpace H] [Zero β]
  {e : OpenPartialHomeomorph M H}

/-- A function `u` supported in the source of `e`, which is `g` read in `e` on the target, is
`g ∘ e` on the source and `0` off it. -/
theorem eq_indicator_comp_of_support_subset {u : M → β} {g : H → β} (hu : support u ⊆ e.source)
    (hug : ∀ z ∈ e.target, u (e.symm z) = g z) : u = e.source.indicator (g ∘ e) := by
  ext x
  by_cases hx : x ∈ e.source
  · rw [indicator_of_mem hx, comp_apply, ← hug _ (e.map_source hx), e.left_inv hx]
  · rw [indicator_of_notMem hx]
    exact notMem_support.1 fun h ↦ hx (hu h)

/-- If `g` vanishes near `e x` for a point `x` of the source of `e`, then `g` read in `e` and
extended by `0` vanishes near `x`, so `x` lies outside its closed support. -/
theorem notMem_tsupport_indicator_comp {g : H → β} {x : M} (hx : x ∈ e.source)
    (hg : g =ᶠ[𝓝 (e x)] 0) : x ∉ tsupport (e.source.indicator (g ∘ e)) := by
  refine notMem_tsupport_iff_eventuallyEq.2 ?_
  filter_upwards [e.open_source.mem_nhds hx, e.continuousAt hx hg] with y hy hyg
  rw [indicator_of_mem hy, comp_apply, hyg, Pi.zero_apply, Pi.zero_apply]

/-- If the support of `g` lies in that of `g'`, then the closed support of `g` read in `e` and
extended by `0` lies in that of `g'` read in `e` and extended by `0`. -/
theorem tsupport_indicator_comp_mono {γ : Type*} [Zero γ] {g : H → β} {g' : H → γ}
    (h : support g ⊆ support g') :
    tsupport (e.source.indicator (g ∘ e)) ⊆ tsupport (e.source.indicator (g' ∘ e)) := by
  refine closure_mono fun x hx ↦ ?_
  have hxs : x ∈ e.source := by_contra fun h' ↦ hx (indicator_of_notMem h' _)
  rw [mem_support, indicator_of_mem hxs] at hx ⊢
  exact h hx

/-- The image under `e⁻¹` of the closed support of a compactly supported function `g` on `H` whose
closed support lies in the target of `e` is compact. -/
theorem isCompact_symm_image_tsupport_of_hasCompactSupport {g : H → β} (hg : HasCompactSupport g)
    (hgt : tsupport g ⊆ e.target) : IsCompact (e.symm '' tsupport g) :=
  hg.isCompact.image_of_continuousOn (e.continuousOn_symm.mono hgt)

/-- If `M` is Hausdorff and `g` has compact support inside the target of `e`, then `g` read in `e`
and extended by `0` is supported in the image under `e⁻¹` of the closed support of `g`. -/
theorem tsupport_indicator_comp_subset_image [T2Space M] {g : H → β} (hg : HasCompactSupport g)
    (hgt : tsupport g ⊆ e.target) :
    tsupport (e.source.indicator (g ∘ e)) ⊆ e.symm '' tsupport g := by
  refine closure_minimal (fun x hx ↦ ?_)
    (e.isCompact_symm_image_tsupport_of_hasCompactSupport hg hgt).isClosed
  by_cases hxs : x ∈ e.source
  · rw [mem_support, indicator_of_mem hxs] at hx
    exact ⟨e x, subset_tsupport _ hx, e.left_inv hxs⟩
  · exact absurd (indicator_of_notMem hxs _) hx

/-- `g` read in `e` and extended by `0` has compact support when `g` has compact support inside the
target of `e` and the closed support of the extension lies in the source of `e`. -/
theorem hasCompactSupport_indicator_comp {g : H → β} (hg : HasCompactSupport g)
    (hgt : tsupport g ⊆ e.target) (hs : tsupport (e.source.indicator (g ∘ e)) ⊆ e.source) :
    HasCompactSupport (e.source.indicator (g ∘ e)) := by
  refine (e.isCompact_symm_image_tsupport_of_hasCompactSupport hg hgt).of_isClosed_subset
    (isClosed_tsupport _) fun x hx ↦ ⟨e x, ?_, e.left_inv (hs hx)⟩
  -- Off the closed support of `g`, the extension vanishes near `x`.
  by_contra h
  exact notMem_tsupport_indicator_comp (hs hx) (notMem_tsupport_iff_eventuallyEq.1 h) hx

end OpenPartialHomeomorph
