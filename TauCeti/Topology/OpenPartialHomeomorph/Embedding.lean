/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Charts along an embedding whose range is a neighbourhood

If `f : X → Z` is a topological embedding whose range is a neighbourhood of `f x`, then `f` is an
open embedding near `x`, so a chart of `Z` at `f x` gives a chart of `X` at `x`
(`Topology.IsEmbedding.exists_openPartialHomeomorph_of_range_mem_nhds`). For an open embedding this
is `OpenPartialHomeomorph.trans`; here the range is not assumed open away from `f x`. This is how
charts of a zero set in a function space give charts of a space of maps which is identified with
only a part of the zero set.

In the same way a chart of `X` at `x` gives a chart of `Z` at `f x`
(`Topology.IsEmbedding.exists_openPartialHomeomorph_apply_mem_source`). For an open embedding this
is `OpenPartialHomeomorph.liftOpenEmbedding`.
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

/-- **Charts push forward along embeddings whose range is a neighbourhood.** If `f : X → Z` is an
embedding, `range f` is a neighbourhood of `f x` and `φ` is an open partial homeomorphism of `X`
with `x` in its source, then there is an open partial homeomorphism of `Z` with `f x` in its source
whose composition with `f` agrees with `φ` where it is defined. -/
theorem Topology.IsEmbedding.exists_openPartialHomeomorph_apply_mem_source {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Z} (hf : IsEmbedding f)
    {x : X} (hx : range f ∈ 𝓝 (f x)) (φ : OpenPartialHomeomorph X Y) (hφ : x ∈ φ.source) :
    ∃ ψ : OpenPartialHomeomorph Z Y, f x ∈ ψ.source ∧ ∀ y, f y ∈ ψ.source → ψ (f y) = φ y := by
  obtain ⟨e, hxe, he⟩ := hf.exists_openPartialHomeomorph_of_range_mem_nhds hx (.refl Z) (mem_univ _)
  have he' {y : X} (hy : y ∈ e.source) : e y = f y := he hy
  refine ⟨e.symm.trans φ, ?_, fun y hy ↦ ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, ← he' hxe,
      e.left_inv hxe]
    exact ⟨e.map_source hxe, hφ⟩
  · have hy' := e.symm.map_source hy.1
    have h : e.symm (f y) = y := hf.injective ((he' hy').symm.trans (e.right_inv hy.1))
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, h]
