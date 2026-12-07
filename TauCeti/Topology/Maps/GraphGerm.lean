/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousOn

/-!
# Local parametrized graph images

For maps whose images on open patches are graphs, agreement of the base sets and heights near
a common horizontal coordinate gives open neighborhoods inside the patches with the same image.
Only the horizontal components need be continuous; no injectivity or smoothness is assumed,
and the heights may take values in an arbitrary type. The base sets themselves may have boundary.

Adapted from the local-image step of Ayush Khaitan's curved-coordinate immersed tangency proof in
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/935a0daf4181cf26f072b8bbaca01f6812d1e9ea).
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

variable {E F A₁ A₂ : Type*} [TopologicalSpace E] [TopologicalSpace A₁] [TopologicalSpace A₂]
  {f₁ : A₁ → E × F} {f₂ : A₂ → E × F}
  {V₁ : Set A₁} {V₂ : Set A₂} {D₁ D₂ : Set E} {u₁ u₂ : E → F}

/-- Suppose `f₁` and `f₂` map open patches `V₁` and `V₂` onto `graphOn u₁ D₁` and
`graphOn u₂ D₂`, with continuous horizontal components. If the base sets and heights agree
near the common horizontal coordinate of marked points `a₁ ∈ V₁` and `a₂ ∈ V₂`, there are
open neighborhoods `W₁ ⊆ V₁` of `a₁` and `W₂ ⊆ V₂` of `a₂` with identical images. -/
theorem exists_open_image_eq_of_eventuallyEq_graphOn
    (h₁ : f₁ '' V₁ = graphOn u₁ D₁) (h₂ : f₂ '' V₂ = graphOn u₂ D₂)
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hc₁ : ContinuousOn (fun a ↦ (f₁ a).fst) V₁) (hc₂ : ContinuousOn (fun a ↦ (f₂ a).fst) V₂)
    {a₁ : A₁} {a₂ : A₂} (ha₁ : a₁ ∈ V₁) (ha₂ : a₂ ∈ V₂)
    (hx : (f₁ a₁).fst = (f₂ a₂).fst)
    (hD : ∀ᶠ y in 𝓝 (f₁ a₁).fst, y ∈ D₁ ↔ y ∈ D₂)
    (hu : u₁ =ᶠ[𝓝[D₁] (f₁ a₁).fst] u₂) :
    ∃ W₁ ⊆ V₁, IsOpen W₁ ∧ a₁ ∈ W₁ ∧ ∃ W₂ ⊆ V₂, IsOpen W₂ ∧ a₂ ∈ W₂ ∧ f₁ '' W₁ = f₂ '' W₂ := by
  obtain ⟨O, hO, ho, hxO⟩ := eventually_nhds_iff.mp (hD.and (eventually_nhdsWithin_iff.mp hu))
  refine ⟨V₁ ∩ f₁ ⁻¹' (Prod.fst ⁻¹' O), inter_subset_left, hc₁.isOpen_inter_preimage hV₁ ho,
    ⟨ha₁, hxO⟩, V₂ ∩ f₂ ⁻¹' (Prod.fst ⁻¹' O), inter_subset_left,
    hc₂.isOpen_inter_preimage hV₂ ho, ⟨ha₂, by simpa only [mem_preimage, ← hx] using hxO⟩, ?_⟩
  rw [image_inter_preimage, image_inter_preimage, h₁, h₂]
  ext ⟨y, z⟩
  simp only [mem_inter_iff, mem_graphOn, mem_preimage]
  constructor
  · rintro ⟨⟨hyD, hz⟩, hyO⟩
    exact ⟨⟨(hO y hyO).1.mp hyD, ((hO y hyO).2 hyD).symm.trans hz⟩, hyO⟩
  · rintro ⟨⟨hyD, hz⟩, hyO⟩
    have hyD₁ := (hO y hyO).1.mpr hyD
    exact ⟨⟨hyD₁, ((hO y hyO).2 hyD₁).trans hz⟩, hyO⟩

end TauCeti
