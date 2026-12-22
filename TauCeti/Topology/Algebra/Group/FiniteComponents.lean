/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.Topology.Algebra.Group.Connected
public import TauCeti.Topology.ConnectedComponents

/-!
# Open subgroups of groups with finitely many connected components

In a space with finitely many connected components every component is open, although the space need
not be locally connected. For a topological group `G` with finitely many components this makes the
identity component the smallest open subgroup. Every open subgroup has finite index, and has
finitely many components itself.

## Main declarations

* `IsClopen.finite_connectedComponents`: a clopen subspace of a space with finitely many
  components has finitely many components.
* `OpenSubgroup.identityComponent`: the identity component as an open subgroup.
* `OpenSubgroup.identityComponent_le`: it is contained in every open subgroup.
* `OpenSubgroup.finiteIndex_of_finite_connectedComponents`: open subgroups have finite index.
-/

public section

open Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [Finite (ConnectedComponents X)]

/-- A clopen subspace of a space with finitely many connected components has finitely many
connected components. -/
theorem _root_.IsClopen.finite_connectedComponents {s : Set X} (hs : IsClopen s) :
    Finite (ConnectedComponents s) := by
  refine Finite.of_injective
    (continuous_subtypeVal : Continuous (Subtype.val : s → X)).connectedComponentsMap ?_
  intro a b h
  obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
  obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
  have hab : a.val ∈ connectedComponent b.val := ConnectedComponents.coe_eq_coe'.mp h
  exact ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mpr
    (isPreconnected_connectedComponent.subset_connectedComponentIn mem_connectedComponent
      (hs.connectedComponent_subset b.property) hab)

end TauCeti

namespace OpenSubgroup

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Finite (ConnectedComponents G)]

/-- The identity component of a topological group with finitely many connected components, as an
open subgroup. -/
def identityComponent : OpenSubgroup G where
  toSubgroup := Subgroup.connectedComponentOfOne G
  isOpen' := by
    -- A finite space of components is discrete, so every component is open.
    exact ConnectedComponents.discreteTopology_iff.mp inferInstance 1

/-- The subgroup underlying the open identity component is the identity component. -/
@[simp]
theorem toSubgroup_identityComponent :
    (identityComponent G : Subgroup G) = Subgroup.connectedComponentOfOne G := (rfl)

/-- Membership in the open identity component is membership in the component of `1`. -/
@[simp]
theorem mem_identityComponent {g : G} :
    g ∈ identityComponent G ↔ g ∈ Subgroup.connectedComponentOfOne G := Iff.rfl

variable {G}

/-- The identity component is contained in every open subgroup. -/
theorem identityComponent_le (U : OpenSubgroup G) : identityComponent G ≤ U :=
  Subgroup.connectedComponentOfOne_le_of_isOpen U.isOpen

/-- An open subgroup of a topological group with finitely many connected components has finite
index. -/
theorem finiteIndex_of_finite_connectedComponents (U : OpenSubgroup G) :
    (U : Subgroup G).FiniteIndex := by
  have hc : Continuous (QuotientGroup.mk : G → G ⧸ (U : Subgroup G)) := continuous_quotient_mk'
  have : Finite (G ⧸ (U : Subgroup G)) := by
    refine Finite.of_surjective hc.connectedComponentsLift fun q ↦ ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨g, hc.connectedComponentsLift_apply_coe g⟩
  exact Subgroup.finiteIndex_of_finite_quotient

/-- An open subgroup of a topological group with finitely many connected components has finitely
many connected components. -/
instance instFiniteConnectedComponents (U : OpenSubgroup G) :
    Finite (ConnectedComponents U) :=
  U.isClopen.finite_connectedComponents

end OpenSubgroup
