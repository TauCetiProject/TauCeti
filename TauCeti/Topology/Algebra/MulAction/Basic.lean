/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Continuous actions and orbits

A continuous action restricts to a continuous action on each orbit. For a σ-compact
subgroup with Baire orbit, the orbit map sends identity neighborhoods
to neighborhoods in the orbit.

For a faithful continuous action on a Hausdorff space, `T2Space.of_faithfulSMul`
shows that the scalars are Hausdorff as well.
-/

public section

/-- A faithful continuous action on a Hausdorff space separates the scalars. -/
theorem T2Space.of_faithfulSMul (M X : Type*) [TopologicalSpace M] [TopologicalSpace X]
    [T2Space X] [SMul M X] [FaithfulSMul M X] [ContinuousSMul M X] : T2Space M :=
  .of_injective_continuous (smul_left_injective' (M := M) (α := X))
    (continuous_pi fun _ ↦ continuous_id.smul continuous_const)

namespace MulAction

instance continuousSMul_orbit {M X : Type*} [Monoid M] [TopologicalSpace M]
    [TopologicalSpace X] [MulAction M X] [ContinuousSMul M X] (x : X) :
    ContinuousSMul M (orbit M x) :=
  Topology.IsInducing.subtypeVal.continuousSMul (M := M) continuous_id
    fun {_ _} ↦ orbit.coe_smul

open Filter Set Topology

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {H : Subgroup G} [SigmaCompactSpace H] {x : X}

/-- Inside a Baire orbit, elements near the identity move the base point
over a neighborhood in the orbit. -/
theorem image_smul_mem_nhdsWithin_orbit [BaireSpace (orbit H x)]
    {V : Set G} (hv : V ∈ 𝓝 (1 : G)) :
    (fun g : G ↦ g • x) '' (V ∩ H) ∈ 𝓝[orbit H x] x := by
  let z : orbit H x := ⟨x, mem_orbit_self x⟩
  have hv' : (Subtype.val : H → G) ⁻¹' V ∈ 𝓝 (1 : H) :=
    continuous_subtypeVal.continuousAt hv
  have hi := (isOpenMap_smul_of_sigmaCompact (G := H) z).image_mem_nhds hv'
  rw [one_smul] at hi
  rw [nhdsWithin_eq_map_subtypeVal (mem_orbit_self x), Filter.mem_map]
  apply mem_of_superset hi
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g.val, ⟨hg, g.property⟩, rfl⟩

end MulAction
