/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Compactness.Lindelof
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Discrete stabilizers along an orbit

Discreteness of the stabilizer passes to each point of the same orbit.
This applies in particular to the action on the quotient by a discrete subgroup.
-/

public section

open Set Topology Filter MulAction

namespace TauCeti

/-- A discrete stabilizer in a second countable group is countable. -/
theorem countable_stabilizer_of_discrete {G X : Type*} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] [MulAction G X] (x : X) [DiscreteTopology (stabilizer G x)] :
    Countable (stabilizer G x) := by
  have : SecondCountableTopology (stabilizer G x) :=
    inferInstanceAs (SecondCountableTopology (stabilizer G x : Set G))
  exact countable_of_Lindelof_of_discrete

/-- Each orbit map of a continuous action is continuous. -/
theorem continuous_smul_const {G X : Type*} [SMul G X] [TopologicalSpace G]
    [TopologicalSpace X] [ContinuousSMul G X] (x : X) :
    Continuous (fun g : G ↦ g • x) :=
  continuous_id.smul continuous_const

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

end TauCeti
