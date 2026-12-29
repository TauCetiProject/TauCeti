/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
import TauCeti.Algebra.Group.Action.Pointwise.Set

/-!
# Invariant open sets stable under equivariant maps

Let a group `G` act by homeomorphisms on a space `X`, and let `S t` be a family of equivariant maps
of `X`, such as a homotopy commuting with the action. If a small open set `W₀` is stable under every
`S t`, so is its saturation `G • W₀`, which is moreover open and invariant. So a point with
arbitrarily small stable open neighbourhoods has an invariant stable open neighbourhood, all of
whose points can be translated into a given neighbourhood. No uniformity along the orbit is needed,
and the orbit need not be compact.

## Main results

* `TauCeti.exists_isOpen_invariant_mapsTo`: invariant open sets stable under a family of equivariant
  maps.
-/

public section

open Set
open scoped Pointwise

namespace TauCeti

/-- **Invariant open sets stable under equivariant maps.** Let `S t`, `t ∈ T`, be equivariant maps
of `X`, and suppose that some open set `W₀ ⊆ U` contains `x₀` and is stable under them. Then there
is an open set `W` containing `x₀`, invariant and stable under them, each of whose points has a
translate in `U`. -/
theorem exists_isOpen_invariant_mapsTo {G X ι : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [ContinuousConstSMul G X] {S : ι → X → X} {T : Set ι}
    (hSG : ∀ t ∈ T, ∀ (g : G) (x : X), S t (g • x) = g • S t x) {x₀ : X} {U : Set X}
    (hU : ∃ W₀, IsOpen W₀ ∧ x₀ ∈ W₀ ∧ W₀ ⊆ U ∧ ∀ x ∈ W₀, ∀ t ∈ T, S t x ∈ W₀) :
    ∃ W, IsOpen W ∧ x₀ ∈ W ∧ (∀ (g : G) (x : X), g • x ∈ W ↔ x ∈ W) ∧
      (∀ x ∈ W, ∀ t ∈ T, S t x ∈ W) ∧ ∀ x ∈ W, ∃ g : G, g • x ∈ U := by
  obtain ⟨W₀, hW₀, hx₀, hW₀U, hW₀S⟩ := hU
  refine ⟨(univ : Set G) • W₀, hW₀.smul_left, mem_univ_smul_iff.2 ⟨1, by rwa [one_smul]⟩,
    fun g x ↦ smul_mem_univ_smul_iff g, fun x hx t ht ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨g, hg⟩ := mem_univ_smul_iff.1 hx
    exact mem_univ_smul_iff.2 ⟨g, by rw [← hSG t ht]; exact hW₀S _ hg t ht⟩
  · obtain ⟨g, hg⟩ := mem_univ_smul_iff.1 hx
    exact ⟨g, hW₀U hg⟩

end TauCeti
