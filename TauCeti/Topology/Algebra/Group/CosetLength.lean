/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.WordLength
import TauCeti.GroupTheory.Schreier.WordLength
import Mathlib.Topology.Algebra.Group.Subgroup

/-!
# Bounding a change of orbit parameter

Suppose all cosets along a word have representatives in a compact set.
Representatives at successive steps differ by a bounded change of the
right parameter. The final right parameter therefore has length at most
a fixed multiple of the original word length.
-/

public section

open Filter Set
open scoped Topology Pointwise

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {U : Subgroup G} [PreconnectedSpace U] {B : Set U} {W : Set G}

/-- A compact bound on coset representatives gives a linear bound on
the word length of a correcting element in the subgroup. The bound
uses the Schreier generators in `W⁻¹ * (U.subtype '' B) * W`. -/
theorem exists_lift_length (hu : IsClosed (U : Set G)) (hb : IsCompact B)
    (h1 : B ∈ 𝓝 1) (hw : IsCompact W) :
    ∃ L : ℕ, 0 < L ∧ ∀ (g : G), g ∈ W → ∀ n : ℕ,
      (∀ u ∈ B ^ n, u.val * g ∈ W * (U : Set G)) →
      ∀ u ∈ B ^ n, ∃ v ∈ B ^ (L * n), u.val * g * v.val⁻¹ ∈ W := by
  have hk := hu.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((hw.inv.mul (hb.image continuous_subtypeVal)).mul hw)
  obtain ⟨L, hl, hL⟩ := IsCompact.exists_subset_pow_of_mem_nhds_one (H := U) hk h1
  refine ⟨L, hl, fun g hg n ht u hu ↦ ?_⟩
  have hrep : ∀ k < n, ∀ w ∈ (U.subtype '' B) ^ (k + 1), w * g ∈ W * (U : Set G) := by
    intro k hk w hw
    rw [← Set.image_pow] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact ht v (pow_subset_pow_right (mem_of_mem_nhds h1) hk hv)
  have hu' : u.val ∈ (U.subtype '' B) ^ n := by
    rw [← Set.image_pow]
    exact mem_image_of_mem _ hu
  obtain ⟨v, hv, hvg⟩ := U.exists_mul_inv_mem_of_pow_subset_mul hg hrep hu'
  refine ⟨v, ?_, hvg⟩
  rw [pow_mul]
  exact pow_subset_pow_left (hL.trans interior_subset) hv

end Subgroup
