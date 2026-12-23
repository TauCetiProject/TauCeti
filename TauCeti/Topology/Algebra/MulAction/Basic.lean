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
# Continuous actions, orbits and their closures

A continuous action restricts to a continuous action on each orbit
(`MulAction.continuousSMul_orbit`). For an action by continuous maps, the closure of an orbit
contains the closure of the orbit of each of its elements
(`MulAction.closure_orbit_subset_closure_orbit`). For a σ-compact subgroup with Baire orbit, the
orbit map sends identity neighborhoods to neighborhoods in the orbit
(`MulAction.image_smul_mem_nhdsWithin_orbit`).
-/

public section

namespace MulAction

instance continuousSMul_orbit {M X : Type*} [Monoid M] [TopologicalSpace M]
    [TopologicalSpace X] [MulAction M X] [ContinuousSMul M X] (x : X) :
    ContinuousSMul M (orbit M x) :=
  Topology.IsInducing.subtypeVal.continuousSMul (M := M) continuous_id
    fun {_ _} ↦ orbit.coe_smul

/-- For a monoid acting by continuous maps, if `y` lies in the closure of the orbit of `x`, then so
does the closure of the orbit of `y`. -/
@[to_additive /-- For an additive monoid acting by continuous maps, if `y` lies in the closure of
the orbit of `x`, then so does the closure of the orbit of `y`. -/]
theorem closure_orbit_subset_closure_orbit {M X : Type*} [Monoid M] [TopologicalSpace X]
    [MulAction M X] [ContinuousConstSMul M X] {x y : X} (h : y ∈ closure (orbit M x)) :
    closure (orbit M y) ⊆ closure (orbit M x) :=
  closure_minimal (Set.range_subset_iff.2 fun c ↦
    smul_closure_orbit_subset c x (Set.smul_mem_smul_set h)) isClosed_closure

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
