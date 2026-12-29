/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousOn

/-!
# Restrictions of maps that are open or embeddings

The restriction `s.domRestrict f` of a map `f : X → Y` to a subset `s ⊆ X` is an open map exactly
when, for each point `x ∈ s`, the image under `f` of every neighbourhood of `x` in `s` is a
neighbourhood of `f x` (`TauCeti.isOpenMap_domRestrict_iff`). The relatively open subsets of `s`
are the traces `t ∩ s` of open sets of `X`, so this is a pointwise test that does not mention the
subtype topology. When `f` is the projection of a cylinder to its base, it describes the sets whose
projection is open on every relatively open subset.

A restriction `s.domRestrict f` is an embedding as soon as it has a left inverse up to an
embedding: if `f` maps `s` continuously into a set `t` on which `g` is continuous, and
`s.domRestrict (g ∘ f)` is an embedding, then so is `s.domRestrict f`
(`TauCeti.isEmbedding_domRestrict_of_comp`). For instance a parametrization `f` of a piece of a
submanifold is an embedding when a chart `g` reads it as an embedding of `s`.
-/

public section

open Set Topology

namespace TauCeti

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The restriction of `f` to `s` is an open map if and only if, for every `x ∈ s` and every
neighbourhood `t` of `x`, the image `f '' (t ∩ s)` is a neighbourhood of `f x`. -/
theorem isOpenMap_domRestrict_iff {f : X → Y} {s : Set X} :
    IsOpenMap (s.domRestrict f) ↔ ∀ x ∈ s, ∀ t ∈ 𝓝 x, f '' (t ∩ s) ∈ 𝓝 (f x) := by
  refine ⟨fun h x hx t ht ↦ ?_, fun h V hV ↦ ?_⟩
  · rw [← image_domRestrict]
    exact h.image_mem_nhds (x := ⟨x, hx⟩) (continuous_subtypeVal.continuousAt.preimage_mem_nhds ht)
  · obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.1 hV
    rw [image_domRestrict, isOpen_iff_mem_nhds]
    rintro _ ⟨x, ⟨hxt, hxs⟩, rfl⟩
    exact h x hxs t (ht.mem_nhds hxt)

/-- If `f` maps `s` continuously into `t`, `g` is continuous on `t`, and the restriction of `g ∘ f`
to `s` is an embedding, then the restriction of `f` to `s` is an embedding. -/
theorem isEmbedding_domRestrict_of_comp {f : X → Y} {g : Y → Z} {s : Set X} {t : Set Y}
    (hf : ContinuousOn f s) (hst : MapsTo f s t) (hg : ContinuousOn g t)
    (h : IsEmbedding (s.domRestrict (g ∘ f))) : IsEmbedding (s.domRestrict f) :=
  IsEmbedding.subtypeVal.comp (.of_comp (hf.mapsToRestrict hst) hg.domRestrict h)

end TauCeti
