/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Minimal
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Orbit spaces of minimal actions

Every nonempty open set in the orbit space of a minimal group action contains every orbit.
In particular, a dense subgroup acts by translations with indiscrete orbit space.
-/

public section

open Set

namespace TauCeti

/-- A minimal group action has indiscrete orbit space. -/
@[to_additive indiscreteTopology_addOrbitRelQuotient_of_isMinimal
  /-- A minimal additive group action has indiscrete orbit space. -/]
theorem indiscreteTopology_orbitRelQuotient_of_isMinimal (M X : Type*) [Group M]
    [TopologicalSpace X] [MulAction M X] [MulAction.IsMinimal M X] :
    IndiscreteTopology (MulAction.orbitRel.Quotient M X) := by
  let π : X → MulAction.orbitRel.Quotient M X := Quotient.mk _
  refine ⟨top_unique fun U hU ↦ (TopologicalSpace.isOpen_top_iff U).2 ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · exact .inl rfl
  refine .inr (eq_univ_of_forall fun y ↦ ?_)
  obtain ⟨x, rfl⟩ := Quotient.exists_rep y
  obtain ⟨z, rfl⟩ := Quotient.exists_rep u
  have ho : IsOpen (π ⁻¹' U) := hU.preimage continuous_quot_mk
  obtain ⟨g, hg⟩ := ho.exists_smul_mem M x ⟨z, hu⟩
  simpa only [mem_preimage, π, MulAction.orbitRel.Quotient.quotient_smul_eq] using hg

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The orbit space of a dense subgroup acting by left translations is indiscrete. -/
@[to_additive indiscreteTopology_addOrbitRelQuotient_of_dense
  /-- The orbit space of a dense additive subgroup acting by translations is indiscrete. -/]
theorem indiscreteTopology_orbitRelQuotient_of_dense [SeparatelyContinuousMul G]
    {H : Subgroup G} (hd : Dense (H : Set G)) :
    IndiscreteTopology (MulAction.orbitRel.Quotient H G) := by
  have : MulAction.IsMinimal H G := by
    refine ⟨fun x ↦ ?_⟩
    have hr : DenseRange (· * x) := (Equiv.mulRight x).surjective.denseRange
    refine Dense.mono ?_ (hr.dense_image SeparatelyContinuousMul.continuous_mul_const hd)
    rintro _ ⟨g, hg, he⟩
    exact ⟨⟨g, hg⟩, he⟩
  exact indiscreteTopology_orbitRelQuotient_of_isMinimal H G

end TauCeti
