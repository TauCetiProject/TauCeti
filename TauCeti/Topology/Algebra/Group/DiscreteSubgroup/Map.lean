/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup

/-!
# Images of discrete subgroups

The image of a discrete subgroup under a homomorphism need not be discrete: a line of irrational
slope in `ℝ²` projects `ℤ²` onto a dense subgroup of `ℝ`. It is discrete when the homomorphism is
a closed map, for instance when it is proper, such as the projection modulo a compact normal
subgroup.

## Main results

* `Subgroup.discreteTopology_map_of_isClosedMap`: a closed homomorphism carries discrete subgroups
  to discrete subgroups.
-/

public section

/-- A homomorphism of topological groups that is a closed map carries discrete subgroups to
discrete subgroups. -/
theorem Subgroup.discreteTopology_map_of_isClosedMap {G G' : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [Group G'] [TopologicalSpace G']
    [SeparatelyContinuousMul G'] {f : G →* G'} (hf : IsClosedMap f) {Γ : Subgroup G}
    [DiscreteTopology Γ] : DiscreteTopology (Γ.map f) := by
  have : SeparatelyContinuousMul (Γ.map f) := (Γ.map f).toSubmonoid.separatelyContinuousMul
  -- Every subset of `Γ` is closed in `G`. So the elements of `Γ` outside the kernel have a closed
  -- image, which is the complement of `1` in `f(Γ)`.
  have hc : IsClosed (f '' ((↑) '' {γ : Γ | f γ ≠ 1})) :=
    hf _ (Γ.isClosed_of_discreteTopology.isClosedMap_subtypeVal _ (isClosed_discrete _))
  refine discreteTopology_of_isOpen_singleton_one ?_
  convert hc.isOpen_compl.preimage (continuous_subtypeVal (p := (· ∈ Γ.map f))) using 1
  ext ⟨_, γ, hγ, rfl⟩
  simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_image]
  constructor
  · rintro h ⟨_, ⟨δ, hδ, rfl⟩, h'⟩
    exact hδ (h'.trans (congrArg Subtype.val h))
  · intro h
    by_contra h'
    exact h ⟨γ, ⟨⟨γ, hγ⟩, fun h1 ↦ h' (Subtype.ext h1), rfl⟩, rfl⟩
