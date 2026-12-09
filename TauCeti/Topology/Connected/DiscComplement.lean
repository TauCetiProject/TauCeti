/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Connected.Deletion
public import TauCeti.Analysis.Normed.Module.Ball.Exterior
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Complements of finitely many embedded closed discs

Inside a preconnected set, deleting finitely many closed discs with pairwise disjoint
coordinate neighborhoods preserves preconnectedness in real dimension greater than one.
The coordinates are open embeddings of a finite-dimensional real normed space, and each
disc is the image of a closed ball. The coordinate neighborhood supplies a collar around
the entire boundary of the disc; disjointness of these neighborhoods permits successive
deletions. No differentiability or orientation is needed.

The result supplies the connected open regions in which marked points and embedded discs
can move while the deleted discs stay fixed.
-/

public section

open Set Metric Topology

namespace IsPreconnected

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace X] [T2Space X] [Finite ι]

/-- Deleting finitely many closed discs in disjoint coordinate neighborhoods from a
preconnected set preserves preconnectedness in real dimension greater than one. -/
theorem sdiff_iUnion_image_closedBall {U : Set X} (hU : IsPreconnected U)
    (hdim : 1 < Module.rank ℝ E) {f : ι → E → X}
    (hf : ∀ i, IsOpenEmbedding (f i))
    (hdis : Pairwise fun i j ↦ Disjoint (range (f i)) (range (f j)))
    (hfU : ∀ i, range (f i) ⊆ U) (c : ι → E) (r : ι → ℝ) :
    IsPreconnected (U \ ⋃ i, f i '' closedBall (c i) (r i)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hc (i : ι) : IsPreconnected (range (f i) \ f i '' closedBall (c i) (r i)) := by
    rw [← image_compl_eq_range_sdiff_image (hf i).injective]
    exact (TauCeti.isPreconnected_compl_closedBall hdim (c i) (r i)).image _
      (hf i).continuous.continuousOn
  simpa only [Finset.mem_univ, iUnion_true] using
    hU.sdiff_biUnion_of_pairwise_disjoint Finset.univ
      (fun i _ ↦ ((isCompact_closedBall (c i) (r i)).image (hf i).continuous).isClosed)
      (fun i _ ↦ (hf i).isOpen_range) (fun i _ ↦ image_subset_range _ _)
      (fun i _ ↦ hfU i) (hdis.set_pairwise _) (fun i _ ↦ hc i)

end IsPreconnected

namespace IsConnected

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace X] [T2Space X] [Finite ι]

/-- The complement of finitely many closed discs with disjoint coordinate neighborhoods in
a connected set is connected, and in particular is nonempty. -/
theorem sdiff_iUnion_image_closedBall {U : Set X} (hU : IsConnected U)
    (hdim : 1 < Module.rank ℝ E) {f : ι → E → X}
    (hf : ∀ i, IsOpenEmbedding (f i))
    (hdis : Pairwise fun i j ↦ Disjoint (range (f i)) (range (f j)))
    (hfU : ∀ i, range (f i) ⊆ U) (c : ι → E) (r : ι → ℝ) :
    IsConnected (U \ ⋃ i, f i '' closedBall (c i) (r i)) := by
  refine ⟨?_, hU.isPreconnected.sdiff_iUnion_image_closedBall hdim hf hdis hfU c r⟩
  obtain ⟨x, hx⟩ := hU.nonempty
  by_cases hxD : x ∈ ⋃ i, f i '' closedBall (c i) (r i)
  · obtain ⟨i, -⟩ := mem_iUnion.mp hxD
    obtain ⟨z, hz⟩ :=
      (TauCeti.isPathConnected_compl_closedBall hdim (c i) (r i)).isConnected.nonempty
    refine ⟨f i z, hfU i (mem_range_self _), ?_⟩
    simp only [mem_iUnion, mem_image, not_exists]
    rintro j w ⟨hw, hwij⟩
    by_cases hij : i = j
    · subst j
      exact hz ((hf i).injective hwij ▸ hw)
    · exact Set.disjoint_left.mp (hdis hij) (mem_range_self _) ⟨w, hwij⟩
  · exact ⟨x, hx, hxD⟩

end IsConnected
