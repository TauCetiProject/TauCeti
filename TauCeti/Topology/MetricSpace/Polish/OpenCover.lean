/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.UniformSpace.Completion
import Mathlib.Topology.MetricSpace.Completion
import TauCeti.Topology.MetricSpace.Polish.GDelta

/-!
# Locally completely metrizable spaces

A metrizable space covered by countably many open subspaces, each completely metrizable in the
subspace topology, is completely metrizable. Consequently a metrizable Lindelöf space in which
every point has a completely metrizable open neighbourhood is completely metrizable, and it is
Polish when it is moreover second countable.

This is how Polishness is obtained for spaces that are only known locally, such as a quotient
group admitting continuous local sections over open sets with Polish ranges.

## Main results

* `TauCeti.isCompletelyMetrizableSpace_of_iUnion_eq_univ`: a countable open cover by completely
  metrizable subspaces makes a metrizable space completely metrizable.
* `TauCeti.isCompletelyMetrizableSpace_of_forall_exists_isOpen`: the same for a metrizable
  Lindelöf space in which every point has a completely metrizable open neighbourhood.
* `TauCeti.polishSpace_of_forall_exists_isOpen`: the Polish version for second countable spaces.

## Implementation notes

Embed `X` in the completion `Y` of a compatible metric. Each piece `U i` is `X ∩ V i` for an
open `V i ⊆ Y`, and, being completely metrizable, is a Gδ subset of `Y`
(`TauCeti.isGδ_of_isCompletelyMetrizableSpace`). Then
`X = (⋃ i, V i) ∩ ⋂ i, ((V i)ᶜ ∪ U i)` is a Gδ subset of the complete metric space `Y`, hence
completely metrizable (`IsGδ.isCompletelyMetrizableSpace`). The countability of the cover is what
makes the intersection countable. For metrizable spaces the conclusion holds for arbitrary open
covers, by a paracompactness argument which is not formalized here; the countable and Lindelöf forms
are the ones needed for second countable spaces.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Springer, 1995, Theorem 3.11.
-/

public section

open Set Topology TopologicalSpace

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- A metrizable space covered by countably many open subspaces, each completely metrizable in
the subspace topology, is completely metrizable. -/
theorem isCompletelyMetrizableSpace_of_iUnion_eq_univ [MetrizableSpace X] {ι : Type*}
    [Countable ι] {U : ι → Set X} (hUo : ∀ i, IsOpen (U i)) (hU : ⋃ i, U i = univ)
    (hcm : ∀ i, IsCompletelyMetrizableSpace (U i)) : IsCompletelyMetrizableSpace X := by
  let := metrizableSpaceMetric X
  let e : X → UniformSpace.Completion X := (↑)
  have he : IsEmbedding e := (UniformSpace.Completion.isUniformEmbedding_coe X).isEmbedding
  -- Each piece is the trace on `X` of an open subset of the completion.
  choose V hVo hVU using fun i ↦ he.isInducing.isOpen_iff.1 (hUo i)
  -- Each piece, being completely metrizable, is a Gδ subset of the completion.
  have hG (i : ι) : IsGδ (e '' U i) := by
    have hi : IsEmbedding (e ∘ ((↑) : U i → X)) := he.comp .subtypeVal
    have : IsCompletelyMetrizableSpace (range (e ∘ ((↑) : U i → X))) :=
      hi.toHomeomorph.symm.isClosedEmbedding.IsCompletelyMetrizableSpace
    rw [range_comp, Subtype.range_coe] at this
    exact isGδ_of_isCompletelyMetrizableSpace isClosed_closure.isGδ
  have hrange : range e = (⋃ i, V i) ∩ ⋂ i, ((V i)ᶜ ∪ e '' U i) := by
    ext y
    simp only [mem_range, mem_inter_iff, mem_iUnion, mem_iInter, mem_union, mem_compl_iff,
      mem_image]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hU.symm ▸ mem_univ x : x ∈ ⋃ i, U i)
      exact ⟨⟨i, (hVU i ▸ hi : x ∈ e ⁻¹' V i)⟩, fun j ↦ (em (e x ∈ V j)).symm.imp_right
        fun hj ↦ ⟨x, hVU j ▸ hj, rfl⟩⟩
    · rintro ⟨⟨i, hi⟩, h⟩
      obtain ⟨x, -, rfl⟩ := (h i).resolve_left (not_not_intro hi)
      exact ⟨x, rfl⟩
  have : IsCompletelyMetrizableSpace (range e) := by
    refine IsGδ.isCompletelyMetrizableSpace (hrange ▸ ?_)
    exact (isOpen_iUnion hVo).isGδ.inter
      (.iInter fun i ↦ (hVo i).isClosed_compl.isGδ.union (hG i))
  exact he.toHomeomorph.isClosedEmbedding.IsCompletelyMetrizableSpace

/-- A metrizable Lindelöf space in which every point has an open neighbourhood that is completely
metrizable in the subspace topology is completely metrizable. -/
theorem isCompletelyMetrizableSpace_of_forall_exists_isOpen [MetrizableSpace X] [LindelofSpace X]
    (h : ∀ x : X, ∃ U, IsOpen U ∧ x ∈ U ∧ IsCompletelyMetrizableSpace U) :
    IsCompletelyMetrizableSpace X := by
  choose U hUo hxU hcm using h
  obtain ⟨t, htc, ht⟩ := _root_.countable_cover_nhds fun x ↦ (hUo x).mem_nhds (hxU x)
  have := htc.to_subtype
  exact isCompletelyMetrizableSpace_of_iUnion_eq_univ (U := fun x : t ↦ U x) (fun x ↦ hUo x)
    (by rwa [iUnion_subtype]) fun x ↦ hcm x

/-- A metrizable second countable space in which every point has an open neighbourhood that is
completely metrizable in the subspace topology is Polish. -/
theorem polishSpace_of_forall_exists_isOpen [MetrizableSpace X] [SecondCountableTopology X]
    (h : ∀ x : X, ∃ U, IsOpen U ∧ x ∈ U ∧ IsCompletelyMetrizableSpace U) : PolishSpace X :=
  have := isCompletelyMetrizableSpace_of_forall_exists_isOpen h
  { }

end TauCeti
