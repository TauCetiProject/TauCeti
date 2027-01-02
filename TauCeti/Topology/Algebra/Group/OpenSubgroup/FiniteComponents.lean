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

* `OpenSubgroup.connectedComponentOfOne`: the identity component as an open subgroup.
* `OpenSubgroup.connectedComponentOfOne_le`: it is contained in every open subgroup.
* `OpenSubgroup.finiteIndex_of_finite_connectedComponents`: open subgroups have finite index.
* `Subgroup.finiteIndex_connectedComponentOfOne`: the identity component has finite index.
* `Subgroup.finiteIndex_comap_ambientConnectedComponentOfOne`: the preimage of the identity
  component of a subgroup under a continuous homomorphism from a group with finitely many components
  has finite index.
* `OpenSubgroup.instFiniteConnectedComponents`: open subgroups have finitely many components.

Each has an additive version for `OpenAddSubgroup`, such as
`OpenAddSubgroup.connectedComponentOfZero`.
-/

public section

open Topology

namespace OpenSubgroup

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Finite (ConnectedComponents G)]

/-- The identity component of a topological group with finitely many connected components, as an
open subgroup. -/
@[to_additive /-- The identity component of an additive topological group with finitely many
connected components, as an open additive subgroup. -/]
def connectedComponentOfOne : OpenSubgroup G where
  toSubgroup := Subgroup.connectedComponentOfOne G
  isOpen' := by
    -- A finite space of components is discrete, so every component is open.
    exact ConnectedComponents.discreteTopology_iff.mp inferInstance 1

/-- The subgroup underlying the open identity component is the identity component. -/
@[to_additive (attr := simp) /-- The additive subgroup underlying the open identity component is
the identity component. -/]
theorem toSubgroup_connectedComponentOfOne :
    (connectedComponentOfOne G : Subgroup G) = Subgroup.connectedComponentOfOne G := (rfl)

/-- Membership in the open identity component is membership in the component of `1`. -/
@[to_additive (attr := simp) /-- Membership in the open identity component is membership in the
component of `0`. -/]
theorem mem_connectedComponentOfOne {g : G} :
    g ∈ connectedComponentOfOne G ↔ g ∈ Subgroup.connectedComponentOfOne G := Iff.rfl

variable {G}

/-- The identity component is contained in every open subgroup. -/
@[to_additive /-- The identity component is contained in every open additive subgroup. -/]
theorem connectedComponentOfOne_le (U : OpenSubgroup G) : connectedComponentOfOne G ≤ U :=
  Subgroup.connectedComponentOfOne_le_of_isOpen U.isOpen

/-- An open subgroup of a topological group with finitely many connected components has finite
index. -/
@[to_additive /-- An open additive subgroup of an additive topological group with finitely many
connected components has finite index. -/]
instance finiteIndex_of_finite_connectedComponents (U : OpenSubgroup G) :
    (U : Subgroup G).FiniteIndex := by
  have hc : Continuous (QuotientGroup.mk : G → G ⧸ (U : Subgroup G)) := continuous_quotient_mk'
  have : Finite (G ⧸ (U : Subgroup G)) := by
    refine Finite.of_surjective hc.connectedComponentsLift fun q ↦ ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨g, hc.connectedComponentsLift_apply_coe g⟩
  exact Subgroup.finiteIndex_of_finite_quotient

/-- The identity component of a topological group with finitely many connected components has
finite index. -/
@[to_additive /-- The identity component of an additive topological group with finitely many
connected components has finite index. -/]
instance _root_.Subgroup.finiteIndex_connectedComponentOfOne :
    (Subgroup.connectedComponentOfOne G).FiniteIndex :=
  finiteIndex_of_finite_connectedComponents (connectedComponentOfOne G)

/-- Let `f : A → G` be a continuous homomorphism with values in a subgroup `H`, where `A` has
finitely many connected components. Then the preimage of the identity component of `H` has finite
index. The multiplication of `A` need not be continuous. -/
@[to_additive /-- Let `f : A → G` be a continuous homomorphism with values in an additive subgroup
`H`, where `A` has finitely many connected components. Then the preimage of the identity component
of `H` has finite index. The addition of `A` need not be continuous. -/]
theorem _root_.Subgroup.finiteIndex_comap_ambientConnectedComponentOfOne {A G : Type*} [Group A]
    [TopologicalSpace A] [Finite (ConnectedComponents A)] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Subgroup G} {f : A →* G} (hf : Continuous f) (hH : ∀ a, f a ∈ H) :
    (H.ambientConnectedComponentOfOne.comap f).FiniteIndex := by
  -- The coset of `a` only depends on the connected component of `a`.
  have h (a b : A) (hab : (a : ConnectedComponents A) = b) :
      (a : A ⧸ H.ambientConnectedComponentOfOne.comap f) = b := by
    have hb : b ∈ connectedComponent a := by
      rw [ConnectedComponents.coe_eq_coe.1 hab]
      exact mem_connectedComponent
    have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_connectedComponent (x := a))
    refine QuotientGroup.eq.2 ?_
    rw [Subgroup.mem_comap, map_mul, map_inv]
    exact Subgroup.mem_ambientConnectedComponentOfOne_of_continuous
      (f := fun x : connectedComponent a ↦ (f a)⁻¹ * f x)
      (continuous_const.mul (hf.comp continuous_subtypeVal))
      (fun x ↦ H.mul_mem (H.inv_mem (hH a)) (hH x))
      (x₀ := ⟨a, mem_connectedComponent⟩) (inv_mul_cancel _) ⟨b, hb⟩
  have : Finite (A ⧸ H.ambientConnectedComponentOfOne.comap f) := by
    refine Finite.of_surjective (fun c : ConnectedComponents A ↦
      ((Function.surjInv ConnectedComponents.surjective_coe c : A) :
        A ⧸ H.ambientConnectedComponentOfOne.comap f)) fun q ↦ ?_
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨a, h _ _ (Function.surjInv_eq ConnectedComponents.surjective_coe _)⟩
  exact Subgroup.finiteIndex_of_finite_quotient

/-- An open subgroup of a topological group with finitely many connected components has finitely
many connected components. -/
@[to_additive /-- An open additive subgroup of an additive topological group with finitely many
connected components has finitely many connected components. -/]
instance instFiniteConnectedComponents (U : OpenSubgroup G) :
    Finite (ConnectedComponents U) :=
  U.isClopen.finite_connectedComponents

end OpenSubgroup
