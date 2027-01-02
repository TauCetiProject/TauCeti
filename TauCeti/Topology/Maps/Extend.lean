/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.TypeStar

/-!
# Closed maps agreeing off a compact set

`IsCompact.isClosedMap_of_eqOn_compl` shows that a continuous map into a Hausdorff space is
closed if it agrees with a closed map off a compact set.
`IsCompact.isClosedEmbedding_extend_comp_id` applies this to an injective self-map transported
along an injection with compact range in a Hausdorff space and extended continuously by the
identity.
-/

public section

open Set Function Topology

/-- A continuous map into a Hausdorff space is closed if it agrees with a closed map off a
compact set. -/
theorem IsCompact.isClosedMap_of_eqOn_compl {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {C : Set X} (hC : IsCompact C) {f g : X → Y}
    (hf : Continuous f) (hg : IsClosedMap g) (hfg : EqOn f g Cᶜ) : IsClosedMap f := by
  intro s hs
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  by_cases hyC : y ∈ f '' (s ∩ C)
  · exact image_mono inter_subset_left hyC
  obtain ⟨U, V, hU, hV, hCU, hyV, hUV⟩ :=
    ((hC.inter_left hs).image hf).separation_of_notMem hyC
  let T := s ∩ f ⁻¹' Uᶜ
  have hT : IsClosed T := hs.inter (hU.isClosed_compl.preimage hf)
  have hTC : T ⊆ Cᶜ := by
    rintro x ⟨hxs, hxU⟩ hxC
    exact hxU (hCU (mem_image_of_mem f ⟨hxs, hxC⟩))
  have hclosed : IsClosed (f '' T) := by
    rw [(hfg.mono hTC).image_eq]
    exact hg T hT
  have hsub : f '' s ∩ V ⊆ f '' T := calc
    f '' s ∩ V ⊆ f '' s ∩ Uᶜ := inter_subset_inter_right _ hUV.notMem_of_mem_right
    _ = f '' T := (image_inter_preimage f s Uᶜ).symm
  exact image_mono inter_subset_left (closure_minimal hsub hclosed (hV.closure_inter ⟨hy, hyV⟩))

/-- For an injection `j : K → X` with compact range in a Hausdorff space and an injective
self-map `H : K → K`, the extension of `j ∘ H` along `j` by the identity is a closed embedding
whenever it is continuous. -/
theorem IsCompact.isClosedEmbedding_extend_comp_id {X K : Type*}
    [TopologicalSpace X] [T2Space X]
    {j : K → X} {H : K → K} (hj : IsCompact (range j)) (hji : Injective j) (hH : Injective H)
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
  · exact hj.isClosedMap_of_eqOn_compl hcont IsClosedMap.id hout
