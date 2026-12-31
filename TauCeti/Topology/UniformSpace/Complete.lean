/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.UniformSpace.CompleteSeparated

/-!
# Completeness of subsets and transfer between uniformities

A closed subset of a complete subset of a uniform space is complete
(`IsComplete.of_isClosed_subset`), and the closure of a complete subset is complete
(`IsComplete.closure`). In a Hausdorff space a complete set is closed, so the latter says something
new only for spaces that are not Hausdorff, such as pseudometric spaces. A map uniformly continuous
on a set, with values in a complete space, has a limit within the set at every point of its closure
(`UniformContinuousOn.exists_tendsto_nhdsWithin`).

The domain of a uniformly continuous proper map to a complete space is complete
(`IsProperMap.completeSpace_of_uniformContinuous`). This applies in particular to a uniformly
continuous closed embedding.

A continuous identity transfers limits of Cauchy sequences from a complete reference uniformity.
A countable basis for the target uniformity allows this sequential criterion to imply completeness.
-/

public section

namespace UniformSpace

open Filter
open scoped Topology

variable {X : Type*}

/-- A countably generated target uniformity is complete if the identity from a complete
reference uniformity is continuous and every target Cauchy sequence is reference Cauchy. -/
theorem completeSpace_of_continuous_cauchySeq
    (u₀ u₁ : UniformSpace X)
    [@IsCountablyGenerated _ (@uniformity X u₁)]
    (hcomplete : @CompleteSpace X u₀)
    (hcontinuous : @Continuous X X u₀.toTopologicalSpace
      u₁.toTopologicalSpace id)
    (hcauchy : ∀ u : ℕ → X, @CauchySeq X ℕ u₁ _ u →
      @CauchySeq X ℕ u₀ _ u) :
    @CompleteSpace X u₁ := by
  let : UniformSpace X := u₁
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro u hu
  have hlimit : ∃ x, Tendsto u atTop
      (@nhds X u₀.toTopologicalSpace x) := by
    let : UniformSpace X := u₀
    let : CompleteSpace X := hcomplete
    exact cauchySeq_tendsto_of_complete (hcauchy u hu)
  obtain ⟨x, hx⟩ := hlimit
  exact ⟨x, (@Continuous.tendsto X X u₀.toTopologicalSpace
    u₁.toTopologicalSpace id hcontinuous x).comp hx⟩

end UniformSpace

/-- The domain of a uniformly continuous proper map to a complete uniform space is complete. No
separation axiom is needed. -/
theorem IsProperMap.completeSpace_of_uniformContinuous {α β : Type*} [UniformSpace α]
    [UniformSpace β] [CompleteSpace β] {f : α → β} (hf : IsProperMap f)
    (hu : UniformContinuous f) : CompleteSpace α := by
  refine ⟨fun {l} hl ↦ ?_⟩
  obtain ⟨y, hy⟩ := CompleteSpace.complete (hl.map hu)
  obtain ⟨x, -, hx⟩ := hf.clusterPt_of_mapClusterPt (ClusterPt.of_le_nhds' hy (hl.map hu).1)
  exact ⟨x, le_nhds_of_cauchy_adhp hl hx⟩

namespace Topology.IsClosedEmbedding

/-- A uniformly continuous closed embedding into a complete uniform space has complete domain. -/
theorem completeSpace_of_uniformContinuous {α β : Type*} [UniformSpace α] [UniformSpace β]
    [CompleteSpace β] {ι : α → β} (hι : IsClosedEmbedding ι) (hu : UniformContinuous ι) :
    CompleteSpace α :=
  hι.isProperMap.completeSpace_of_uniformContinuous hu

end Topology.IsClosedEmbedding

/-- A closed subset of a complete subset of a uniform space is complete. -/
theorem IsComplete.of_isClosed_subset {α : Type*} [UniformSpace α] {s t : Set α}
    (ht : IsComplete t) (hs : IsClosed s) (hst : s ⊆ t) : IsComplete s := by
  intro f hf hfs
  obtain ⟨y, -, hfy⟩ := ht f hf (hfs.trans (Filter.principal_mono.2 hst))
  have := hf.1
  exact ⟨y, hs.mem_of_tendsto hfy (Filter.le_principal_iff.1 hfs), hfy⟩

/-- The closure of a complete set is complete. -/
protected theorem IsComplete.closure {α : Type*} [UniformSpace α] {s : Set α} (hs : IsComplete s) :
    IsComplete (closure s) := by
  have := hs.completeSpace_coe
  have hincl := (isUniformEmbedding_set_inclusion (subset_closure (s := s))).isUniformInducing
  refine completeSpace_coe_iff_isComplete.1 <| completeSpace_extension hincl
    ((denseRange_inclusion_iff subset_closure).2 subset_rfl) fun f hf ↦ ?_
  obtain ⟨a, ha⟩ := CompleteSpace.complete hf
  exact ⟨_, (Filter.map_mono ha).trans hincl.uniformContinuous.continuous.continuousAt⟩

open scoped Topology in
/-- A map uniformly continuous on `s`, with values in a complete space, has a limit within `s` at
every point of the closure of `s`. -/
theorem UniformContinuousOn.exists_tendsto_nhdsWithin {α β : Type*} [UniformSpace α]
    [UniformSpace β] [CompleteSpace β] {f : α → β} {s : Set α} (hf : UniformContinuousOn f s)
    {x : α} (hx : x ∈ closure s) : ∃ y, Filter.Tendsto f (𝓝[s] x) (𝓝 y) := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  exact CompleteSpace.complete
    ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hf inf_le_right)
