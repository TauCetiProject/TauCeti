/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Open units of a compact monoid are closed

In a compact topological monoid the units need not form an open set: in the product of countably
many copies of `ℤ_p` they do not. When they do, as for the integers of a finite product of
nonarchimedean local fields, they also form a closed set, so that being a unit is a locally
constant condition.

## Main results

* `isClosed_setOf_isUnit_of_isOpen`: in a compact regular topological monoid, the units form a
  closed set if they form an open set.
-/

public section

/-- In a compact regular topological monoid, such as a compact topological ring, the units form a
closed set if they form an open set. -/
theorem isClosed_setOf_isUnit_of_isOpen {M : Type*} [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] [CompactSpace M] [RegularSpace M] (hU : IsOpen {u : M | IsUnit u}) :
    IsClosed {u : M | IsUnit u} := by
  -- For a closed neighbourhood `K` of `1` consisting of units, `u` is a unit if and only if
  -- `u * v ∈ K` and `v * u ∈ K` for some `v`, and projections along compact spaces are closed.
  obtain ⟨K, hK, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds isUnit_one)
  have h : {u : M | IsUnit u} = Prod.fst '' {p : M × M | p.1 * p.2 ∈ K ∧ p.2 * p.1 ∈ K} := by
    ext u
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨(u.val, u⁻¹.val), by simpa using mem_of_mem_nhds hK, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨huv, hvu⟩, rfl⟩
      obtain ⟨s, hs⟩ := (hKU huv).exists_right_inv
      obtain ⟨t, ht⟩ := (hKU hvu).exists_left_inv
      exact isUnit_iff_exists_and_exists.mpr
        ⟨⟨v * s, by rw [← mul_assoc, hs]⟩, ⟨t * v, by rw [mul_assoc, ht]⟩⟩
  rw [h]
  exact isClosedMap_fst_of_compactSpace _ ((hKc.preimage continuous_mul).inter
    (hKc.preimage (continuous_snd.mul continuous_fst)))
