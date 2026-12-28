/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Topology.Maps.IsOpenMap

/-!
# Carrying a chart along a continuous injection

Let `f : X → Y` be continuous and injective near `a`, with values in a Hausdorff space, and let `φ`
be a chart of `X` at `a` with values in a locally compact space. If the image under `f` of each
neighbourhood of `a` is a neighbourhood of `f x` for all `x` near `a`, then `f` carries `φ` to a
chart of `Y` at `f a`
(`OpenPartialHomeomorph.exists_mem_source_of_continuous_of_eventually_image_mem_nhds`).

This is how a parametrization of a space of solutions by the zeros of a map between Banach spaces
gives a chart: the parameters carry a finer topology than the solutions, and what is known is that
the solutions near a given one have small parameters.

Charts at a point `a` of a subspace depend only on the subspace near `a`
(`OpenPartialHomeomorph.exists_mem_source_of_eventually_mem_iff`).
-/

public section

open Filter Set Topology

namespace OpenPartialHomeomorph

variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]

/-- **A continuous injection carries charts to charts.** Let `f` be a continuous map into a
Hausdorff space that is injective on a neighbourhood `N` of `a`, and `φ` a chart at `a` with values
in a locally compact space. If, for each neighbourhood `C` of `a`, the image `f '' C` is a
neighbourhood of `f x` for all `x` near `a`, then there is a chart at `f a` with values in the same
space. -/
theorem exists_mem_source_of_continuous_of_eventually_image_mem_nhds [T2Space Y]
    [LocallyCompactSpace E] {f : X → Y} (hf : Continuous f) {a : X} {N : Set X} (hN : N ∈ 𝓝 a)
    (hinj : InjOn f N) (h : ∀ C ∈ 𝓝 a, ∀ᶠ x in 𝓝 a, f '' C ∈ 𝓝 (f x))
    (φ : OpenPartialHomeomorph X E) (ha : a ∈ φ.source) :
    ∃ ψ : OpenPartialHomeomorph Y E, f a ∈ ψ.source := by
  have hφa := φ.map_source ha
  obtain ⟨K, hK, hKN, hKc⟩ := local_compact_nhds (inter_mem (φ.open_target.mem_nhds hφa)
    ((φ.symm.continuousAt hφa).preimage_mem_nhds ((φ.left_inv ha).symm ▸ hN)))
  -- `C` is a compact neighbourhood of `a` on which `f` is injective.
  set C := φ.symm '' K
  have hC : IsCompact C := hKc.image_of_continuousOn
    (φ.continuousOn_symm.mono fun y hy ↦ (hKN hy).1)
  have hCa : C ∈ 𝓝 a := by
    simpa only [φ.left_inv ha] using φ.symm.image_mem_nhds hφa hK
  have hCN : C ⊆ N := image_subset_iff.2 fun y hy ↦ (hKN hy).2
  obtain ⟨U, hUC, hU, haU⟩ := mem_nhds_iff.1 (inter_mem hCa (h C hCa))
  have hUC' : U ⊆ C := fun x hx ↦ (hUC hx).1
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have hF : IsOpenEmbedding (C.domRestrict f ∘ inclusion hUC') :=
    hf.continuousOn.domRestrict.isOpenEmbedding_comp_of_isCompact_image_mem_nhds
      (hinj.mono hCN).injective (.inclusion hUC' (hU.preimage continuous_subtypeVal)) fun x ↦
        ⟨univ, isCompact_univ, by simpa [range_domRestrict] using (hUC x.property).2⟩
  have : Nonempty U := ⟨⟨a, haU⟩⟩
  have : Nonempty E := ⟨φ a⟩
  exact ⟨((hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans φ).liftOpenEmbedding hF,
    by simpa using ⟨a, ha, haU, rfl⟩⟩

/-- **Charts of a subspace depend on its germ.** If two sets `s` and `t` agree near a point `a`, a
chart of the subspace `t` at `a` gives a chart of the subspace `s` at `a` with values in the same
space. -/
theorem exists_mem_source_of_eventually_mem_iff {s t : Set X} {a : X}
    (h : ∀ᶠ x in 𝓝 a, x ∈ s ↔ x ∈ t) (has : a ∈ s) (hat : a ∈ t) (φ : OpenPartialHomeomorph t E)
    (ha : ⟨a, hat⟩ ∈ φ.source) : ∃ ψ : OpenPartialHomeomorph s E, ⟨a, has⟩ ∈ ψ.source := by
  obtain ⟨U, hUst, hU, haU⟩ := mem_nhds_iff.1 h
  have hs : U ∩ t ⊆ s := fun x hx ↦ (hUst hx.1).2 hx.2
  have hi : IsOpenEmbedding (inclusion hs) := .inclusion hs <| by
    convert hU.preimage (continuous_subtypeVal (p := (· ∈ s))) using 1
    exact ext fun x ↦ ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, (hUst hx).1 x.property⟩⟩
  have hj : IsOpenEmbedding (inclusion (inter_subset_right : U ∩ t ⊆ t)) :=
    .inclusion _ <| by
      convert hU.preimage (continuous_subtypeVal (p := (· ∈ t))) using 1
      exact ext fun x ↦ ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, x.property⟩⟩
  have : Nonempty ↥(U ∩ t) := ⟨⟨a, haU, hat⟩⟩
  have : Nonempty E := ⟨φ ⟨a, hat⟩⟩
  exact ⟨((hj.toOpenPartialHomeomorph _).trans φ).liftOpenEmbedding hi,
    by simpa using ⟨⟨haU, hat⟩, ha⟩⟩

end OpenPartialHomeomorph
