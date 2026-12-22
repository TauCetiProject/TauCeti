/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.Sets.OpenCover

import Mathlib.Topology.Clopen

/-!
# Countable clopen partitions refining an open cover

Every open cover of a Lindelöf zero-dimensional space is refined by a partition into countably many
clopen sets. Such a partition is recorded as a continuous map `c` to `ℕ`, whose fibres
`c ⁻¹' {n}` are the pieces. This is the countable counterpart of Mathlib's
`TopologicalSpace.IsOpenCover.exists_finite_nonempty_disjoint_clopen_cover`, which gives a finite
partition for a compact zero-dimensional space.

Each point has a clopen neighbourhood inside a member of the cover, countably many of these cover
the space, and sending a point to the index of the first one containing it is the required map.

## Main results

* `TopologicalSpace.IsOpenCover.exists_continuous_nat_subordinate`: an open cover of a Lindelöf
  zero-dimensional space has a continuous map to `ℕ` each of whose fibres lies in a member of the
  cover.
-/

public section

open Set

namespace TopologicalSpace.IsOpenCover

/-- **Countable clopen partitions refining an open cover.** For an open cover `U` of a Lindelöf
zero-dimensional space there is a continuous map `c` to `ℕ`, that is a partition into countably
many clopen sets `c ⁻¹' {n}`, such that the fibre of `c` through each point lies in some `U i`. -/
theorem exists_continuous_nat_subordinate {ι X : Type*} [TopologicalSpace X] [LindelofSpace X]
    [ZeroDimensionalSpace X] {U : ι → Opens X} (hU : IsOpenCover U) :
    ∃ c : X → ℕ, Continuous c ∧ ∀ x, ∃ i, c ⁻¹' {c x} ⊆ U i := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ => 0, continuous_const, fun x => isEmptyElim x⟩
  -- Each point `x` has a clopen neighbourhood `V x` inside `U (r x)`; countably many cover `X`.
  choose r hr using hU.exists_mem
  choose V hV hVx hVU using fun x => exists_isClopen_mem_of_isOpen (U (r x)).isOpen (hr x)
  obtain ⟨t, htc, ht⟩ := isLindelof_univ.elim_countable_subcover V (fun x => (hV x).isOpen)
    fun x _ => mem_iUnion.2 ⟨x, hVx x⟩
  obtain ⟨e, rfl⟩ := htc.exists_eq_range <| by
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (ht (mem_univ x₀))
    exact ⟨y, hy⟩
  have hmem : ∀ x, ∃ k, x ∈ V (e k) := fun x => by
    simpa using ht (mem_univ x)
  -- The index of the first `V (e k)` containing a point is the required map.
  refine ⟨fun x => Nat.find (hmem x), continuous_discrete_rng.2 fun k => ?_,
    fun x => ⟨r (e (Nat.find (hmem x))), fun y hy => hVU _ ?_⟩⟩
  · have : (fun x => Nat.find (hmem x)) ⁻¹' {k} = V (e k) \ ⋃ j ∈ Iio k, V (e j) := by
      ext x
      simp [Nat.find_eq_iff]
    rw [this]
    exact (hV _).isOpen.sdiff ((finite_Iio k).isClosed_biUnion fun j _ => (hV _).isClosed)
  · simp only [mem_preimage, mem_singleton_iff] at hy
    rw [← hy]
    exact Nat.find_spec (hmem y)

end TopologicalSpace.IsOpenCover
