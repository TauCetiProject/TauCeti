/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.TypeStar

/-!
# Closed embeddings by extension with the identity

An injective self-map of a compact space can be transported along a continuous injection into
a Hausdorff space. Its extension by the identity off the image is a closed embedding whenever
the extension is continuous.
-/

public section

open Set Function Topology

namespace TauCeti

/-- For a continuous injection `j` from a compact space into a Hausdorff space and an injective
self-map `H`, the extension of `j ∘ H` along `j` by the identity is a closed embedding whenever
it is continuous. -/
theorem isClosedEmbedding_extend_comp_id {X K : Type*}
    [TopologicalSpace X] [TopologicalSpace K] [CompactSpace K] [T2Space X]
    {j : K → X} {H : K → K} (hj : Continuous j) (hji : Injective j) (hH : Injective H)
    (hcont : Continuous (extend j (j ∘ H) id)) :
    IsClosedEmbedding (extend j (j ∘ H) id) := by
  let C := range j
  let G := extend j (j ∘ H) id
  have hout : EqOn G id Cᶜ := fun x hx ↦ extend_apply' _ _ x hx
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (f := G) hcont ?_ ?_
  · have hin (y : K) : G (j y) = j (H y) := hji.extend_apply _ _ y
    rw [← injOn_univ, ← union_compl_self C, injOn_union disjoint_compl_right]
    refine ⟨hji.extend_injOn (hji.comp hH), (injOn_id _).congr hout.symm, ?_⟩
    rintro _ ⟨y, rfl⟩ x hx he
    rw [hin, hout hx] at he
    exact hx ⟨H y, he⟩
  · intro s hs
    have hC : IsCompact C := isCompact_range hj
    have hcl : EqOn G id (closure Cᶜ) := hout.closure hcont continuous_id
    have hcover : C ∪ closure Cᶜ = univ := compl_subset_iff_union.mp subset_closure
    have hsplit : s = (s ∩ C) ∪ (s ∩ closure Cᶜ) := by
      rw [← inter_union_distrib_left, hcover, inter_univ]
    have hpiece : G '' (s ∩ closure Cᶜ) = s ∩ closure Cᶜ :=
      (hcl.mono inter_subset_right).image_eq_self
    rw [hsplit, image_union, hpiece]
    exact ((hC.inter_left hs).image hcont).isClosed.union (hs.inter isClosed_closure)

end TauCeti
