/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Supports of functions read in a chart

For an open partial homeomorphism `e` from `M` to `H` and a function `g` on `H` with values in a
type with a zero, `e.source.indicator (g ∘ e)` is `g` read in `e` and extended by `0` off the source
of `e`. This file relates its support to that of `g`, with no separation axiom on `M` except where
stated:

* `OpenPartialHomeomorph.eq_indicator_comp_of_support_subset`: a function supported in the source
  that is `g` read in `e` on the target is this extension;
* `OpenPartialHomeomorph.mem_of_symm_image_tsupport_subset`: a point of the source at whose image
  `g` does not vanish lies in every set containing the image under `e⁻¹` of the closed support
  of `g`;
* `OpenPartialHomeomorph.notMem_tsupport_indicator_comp`: a point of the source at whose image `g`
  vanishes nearby lies outside the closed support of the extension;
* `OpenPartialHomeomorph.tsupport_indicator_comp_mono`: the closed support of the extension shrinks
  with the support of `g`;
* `OpenPartialHomeomorph.hasCompactSupport_indicator_comp`: the extension of a compactly supported
  `g` whose closed support lies in the target is compactly supported, when the closed support of
  the extension lies in the source;
* `OpenPartialHomeomorph.isCompact_symm_image_tsupport_of_hasCompactSupport`: the image under
  `e⁻¹` of the closed support of a compactly supported `g` inside the target is compact;
* `OpenPartialHomeomorph.tsupport_indicator_comp_subset_image`,
  `OpenPartialHomeomorph.continuous_indicator_comp`: on a Hausdorff `M`, the extension of a
  continuous `g` with compact support in the target is continuous, with closed support in the image
  of that of `g`.

Read backwards, `e.target.indicator (g ∘ e.symm)` is the sum of a function `g` supported in the
source over the fibres of any map `f` agreeing with `e` on its source
(`OpenPartialHomeomorph.finsum_mem_preimage_singleton_eq_indicator`): the only point of the fibre
above `y` where `g` can be nonzero is `e.symm y`. This is the sum of `g` over the fibres of a local
homeomorphism, localized to one of its sheets.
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

/-- If the image under `e⁻¹` of the closed support of `g` lies in `s`, then every point `x` of the
source of `e` at whose image `g` does not vanish lies in `s`. -/
theorem mem_of_symm_image_tsupport_subset {g : H → β} {s : Set M} (hg : e.symm '' tsupport g ⊆ s)
    {x : M} (hx : x ∈ e.source) (hgx : g (e x) ≠ 0) : x ∈ s :=
  e.left_inv hx ▸ hg ⟨e x, subset_tsupport _ hgx, rfl⟩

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

/-- On a Hausdorff `M`, `g` read in `e` and extended by `0` has closed support in the image under
`e.symm` of the closed support of `g`, when `g` has compact support inside the target of `e`. -/
theorem tsupport_indicator_comp_subset_image [T2Space M] {g : H → β} (hg : HasCompactSupport g)
    (hgt : tsupport g ⊆ e.target) :
    tsupport (e.source.indicator (g ∘ e)) ⊆ e.symm '' tsupport g := by
  refine closure_minimal (fun x hx ↦ ?_)
    (e.isCompact_symm_image_tsupport_of_hasCompactSupport hg hgt).isClosed
  have hxs : x ∈ e.source := by_contra fun h ↦ hx (indicator_of_notMem h _)
  rw [mem_support, indicator_of_mem hxs] at hx
  exact ⟨e x, subset_tsupport g hx, e.left_inv hxs⟩

/-- On a Hausdorff `M`, `g` read in `e` and extended by `0` is continuous when `g` is continuous
with compact support inside the target of `e`. -/
theorem continuous_indicator_comp [T2Space M] [TopologicalSpace β] {g : H → β} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgt : tsupport g ⊆ e.target) :
    Continuous (e.source.indicator (g ∘ e)) := by
  refine ContinuousOn.continuous_of_tsupport_subset ?_ e.open_source
    ((tsupport_indicator_comp_subset_image hgc hgt).trans
      (image_subset_iff.2 fun _ hz ↦ e.map_target (hgt hz)))
  exact (hg.comp_continuousOn e.continuousOn).congr fun x hx ↦ indicator_of_mem hx _

/-- Let `f` agree with `e` on its source. The sum of a function `g` supported in the source of `e`
over the fibre of `f` above `y` is `g ∘ e.symm` at `y` for `y` in the target of `e`, and `0` off
it: the only point of the fibre where `g` can be nonzero is `e.symm y`. -/
theorem finsum_mem_preimage_singleton_eq_indicator {γ : Type*} [AddCommMonoid γ] {f : M → H}
    (hfe : EqOn f e e.source) {g : M → γ} (hge : support g ⊆ e.source) (y : H) :
    ∑ᶠ z ∈ f ⁻¹' {y}, g z = e.target.indicator (g ∘ e.symm) y := by
  by_cases hy : y ∈ e.target
  · rw [indicator_of_mem hy, comp_apply]
    have hfib : f ⁻¹' {y} ∩ support g = {e.symm y} ∩ support g := by
      ext z
      refine ⟨fun ⟨hz, hgz⟩ ↦ ⟨?_, hgz⟩, fun ⟨hz, hgz⟩ ↦ ⟨?_, hgz⟩⟩
      · rw [mem_singleton_iff, ← e.left_inv (hge hgz), ← hfe (hge hgz), mem_singleton_iff.1 hz]
      · rw [mem_singleton_iff.1 hz, mem_preimage, mem_singleton_iff, hfe (e.map_target hy),
          e.right_inv hy]
    rw [← finsum_mem_inter_support, hfib, finsum_mem_inter_support, finsum_mem_singleton]
  · rw [indicator_of_notMem hy]
    refine finsum_mem_of_eqOn_zero fun z hz ↦ ?_
    by_contra hgz
    exact hy (mem_singleton_iff.1 hz ▸ hfe (hge hgz) ▸ e.map_source (hge hgz))

end OpenPartialHomeomorph
