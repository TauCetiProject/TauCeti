/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Compact
public import TauCeti.Algebra.Order.Archimedean.Subgroup
import Mathlib.GroupTheory.ArchimedeanDensely
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

/-!
# Compact and discrete subgroups of Archimedean ordered groups

A compact set in an order topology is bounded above, and a bounded-above subgroup of an Archimedean
linearly ordered commutative group is trivial (`Subgroup.eq_bot_of_bddAbove`). So such a group,
for instance `(ℝ, +)`, has no nontrivial compact subgroup.

A discrete subgroup of such a group is cyclic (`Subgroup.isCyclic_iff_discreteTopology`), so a
nontrivial one has a least element greater than `1`, which generates it. For `(ℝ, +)` this is the
least positive element of a nontrivial discrete subgroup, such as the least positive real period
of a lattice in `ℂ`.

## Main results

* `Subgroup.eq_bot_of_isCompact` and `AddSubgroup.eq_bot_of_isCompact`: a compact subgroup of an
  Archimedean linearly ordered commutative group is trivial.
* `Subgroup.exists_isLeast_one_lt_of_discreteTopology` and
  `AddSubgroup.exists_isLeast_pos_of_discreteTopology`: a nontrivial discrete subgroup has a least
  element greater than `1` (a least positive element).
-/

public section

namespace Subgroup

variable {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G] [MulArchimedean G]
  [TopologicalSpace G] [ClosedIciTopology G]

/-- **A compact subgroup of an Archimedean ordered group is trivial**, being bounded above. -/
@[to_additive /-- **A compact additive subgroup of an Archimedean ordered group is trivial**, being
bounded above. For instance, `(ℝ, +)` has no nontrivial compact subgroup. -/]
theorem eq_bot_of_isCompact {H : Subgroup G} (hH : IsCompact (H : Set G)) : H = ⊥ :=
  eq_bot_of_bddAbove hH.bddAbove

end Subgroup

namespace Subgroup

variable {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G] [MulArchimedean G]
  [TopologicalSpace G] [OrderTopology G]

/-- **A nontrivial discrete subgroup of an Archimedean ordered group has a least element greater
than `1`**; by `Subgroup.zpowers_eq_of_isLeast_mem_and_one_lt` it generates the subgroup. -/
@[to_additive /-- **A nontrivial discrete additive subgroup of an Archimedean ordered group has a
least positive element**; by `AddSubgroup.zmultiples_eq_of_isLeast_mem_and_pos` it generates the
subgroup. -/]
theorem exists_isLeast_one_lt_of_discreteTopology {H : Subgroup G} [DiscreteTopology H]
    (hH : H ≠ ⊥) : ∃ a, IsLeast {g : G | g ∈ H ∧ 1 < g} a := by
  obtain ⟨a, rfl⟩ :=
    H.isCyclic_iff_exists_zpowers_eq.mp (isCyclic_iff_discreteTopology.mpr ‹_›)
  have ha : a ≠ 1 := by rintro rfl; simp at hH
  exact ⟨|a|ₘ, isLeast_of_closure_iff_eq_mabs.mpr ⟨rfl, one_lt_mabs.mpr ha⟩⟩

end Subgroup
