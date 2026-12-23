/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Subgroup

/-!
# Finite unions of left cosets near the identity

Near the identity, a finite union of left cosets of a closed subgroup
meets only the coset of the identity.
-/

public section

open Set Topology Filter

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- A set covered by finitely many cosets of a closed subgroup lies in
that subgroup near the identity. -/
theorem eventually_mem_of_finite_cosets (H : Subgroup G)
    (hH : IsClosed (H : Set G)) {S : Set G}
    {s : Finset G} (hs : ∀ y ∈ S, ∃ x ∈ s, x⁻¹ * y ∈ H) :
    ∀ᶠ y in 𝓝 (1 : G), y ∈ S → y ∈ H := by
  have ht (x : G) : ∀ᶠ y in 𝓝 (1 : G), x⁻¹ * y ∈ H → y ∈ H := by
    by_cases hx : x ∈ H
    · exact Eventually.of_forall fun y hy ↦ by simpa using H.mul_mem hx hy
    have hg : x⁻¹ * 1 ∈ (H : Set G)ᶜ := by simpa using hx
    filter_upwards [(hH.isOpen_compl.preimage (continuous_const_mul x⁻¹)).mem_nhds hg]
      with y hy hm
    exact (hy hm).elim
  filter_upwards [(eventually_all_finset s).mpr (fun x _ ↦ ht x)] with y hy hy'
  obtain ⟨x, hx, he⟩ := hs y hy'
  exact hy x hx he

end Subgroup
