/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.Algebra.Group.Subgroup
public import TauCeti.Topology.Algebra.GroupAction.Stabilizer.Neighbourhood
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Topology of stabilizers

Discreteness of the stabilizer passes to each point of the same orbit.
This applies in particular to the action on the quotient by a discrete subgroup.

If only elements of the stabilizer of `x` can translate a neighbourhood of `x` to meet itself,
nearby stabilizers lie in the stabilizer of `x`
(`TauCeti.MulAction.eventually_stabilizer_le_of_mem_nhds`).

For a continuous action on a compact Hausdorff space, the union of all stabilizers is closed
(`TauCeti.isClosed_setOf_exists_smul_eq_self`): the elements without fixed points form an open set.
-/

public section

open Set Topology Filter MulAction

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- Stabilizers along an orbit are conjugate. Separate continuity makes conjugation
by a fixed element a homeomorphism, so the stabilizers are discrete together. -/
theorem discreteTopology_stabilizer_of_mem_orbit {X : Type*} [MulAction G X]
    {x y : X} [DiscreteTopology (stabilizer G x)] (hy : y ∈ orbit G x) :
    DiscreteTopology (stabilizer G y) := by
  obtain ⟨g, rfl⟩ := hy
  exact discreteTopology_of_conjAct_smul_eq (H := stabilizer G x) (g := g)
    (stabilizer_smul_eq_stabilizer_map_conj g x).symm

/-- Stabilizers at different points of a transitive action are conjugate,
so discreteness at one point suffices. -/
theorem discreteTopology_stabilizer_of_isPretransitive {X : Type*}
    [MulAction G X] [IsPretransitive G X] (x : X) [DiscreteTopology (stabilizer G x)]
    (y : X) : DiscreteTopology (stabilizer G y) :=
  discreteTopology_stabilizer_of_mem_orbit (x := x) (exists_smul_eq G x y)

/-- Every point on a quotient by a discrete subgroup has a discrete stabilizer. -/
instance _root_.Subgroup.discreteTopology_stabilizer_quotient (Γ : Subgroup G) [DiscreteTopology Γ]
    (y : G ⧸ Γ) : DiscreteTopology (stabilizer G y) := by
  have : DiscreteTopology (stabilizer G (QuotientGroup.mk (1 : G) : G ⧸ Γ)) := by
    rw [stabilizer_quotient]
    infer_instance
  exact discreteTopology_stabilizer_of_isPretransitive (QuotientGroup.mk (1 : G)) y

/-- For a continuous action on a compact Hausdorff space, the elements with a fixed point form a
closed set. -/
theorem isClosed_setOf_exists_smul_eq_self {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    [SMul M X] [ContinuousSMul M X] [CompactSpace X] [T2Space X] :
    IsClosed {g : M | ∃ x : X, g • x = x} := by
  have h : IsClosed {p : M × X | p.1 • p.2 = p.2} := isClosed_eq continuous_smul continuous_snd
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext
  simp

end TauCeti
