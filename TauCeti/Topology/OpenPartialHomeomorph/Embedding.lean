/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Pulling back charts along an embedding

If `f : X → Z` is a topological embedding whose range is a neighbourhood of `f x`, then `f` is an
open embedding near `x`, so a chart of `Z` at `f x` gives a chart of `X` at `x`
(`Topology.IsEmbedding.exists_openPartialHomeomorph_of_range_mem_nhds`). For an open embedding this
is `OpenPartialHomeomorph.trans`; here the range is not assumed open away from `f x`. This is how
charts of a zero set in a function space give charts of a space of maps which is identified with
only a part of the zero set.
-/

public section

open Set Topology TopologicalSpace

/-- **Charts pull back along embeddings whose range is a neighbourhood.** If `f : X → Z` is an
embedding, `range f` is a neighbourhood of `f x` and `φ` is an open partial homeomorphism of `Z`
with `f x` in its source, then there is an open partial homeomorphism of `X` with `x` in its source
that agrees with `φ ∘ f` there. -/
theorem Topology.IsEmbedding.exists_openPartialHomeomorph_of_range_mem_nhds {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Z} (hf : IsEmbedding f)
    {x : X} (hx : range f ∈ 𝓝 (f x)) (φ : OpenPartialHomeomorph Z Y) (hφ : f x ∈ φ.source) :
    ∃ ψ : OpenPartialHomeomorph X Y, x ∈ ψ.source ∧ EqOn ψ (φ ∘ f) ψ.source := by
  obtain ⟨O, hOf, hO, hxO⟩ := mem_nhds_iff.1 hx
  -- On the open set `f ⁻¹' O`, `f` is an open embedding with range `O`.
  let U : Opens X := ⟨f ⁻¹' O, hO.preimage hf.continuous⟩
  have hU : IsOpenEmbedding (f ∘ ((↑) : U → X)) := by
    refine ⟨hf.comp .subtypeVal, ?_⟩
    rw [range_comp, Subtype.range_coe]
    exact (image_preimage_eq_of_subset hOf).symm ▸ hO
  have : Nonempty U := ⟨⟨x, hxO⟩⟩
  have : Nonempty Y := ⟨φ (f x)⟩
  refine ⟨((hU.toOpenPartialHomeomorph _).trans φ).liftOpenEmbedding U.isOpenEmbedding', ?_, ?_⟩
  · exact ⟨⟨x, hxO⟩, by simpa using hφ, rfl⟩
  · rintro _ ⟨u, -, rfl⟩
    rw [OpenPartialHomeomorph.liftOpenEmbedding_apply]
    simp
