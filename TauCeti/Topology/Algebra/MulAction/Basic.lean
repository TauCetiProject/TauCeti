/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Perfect
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Topology of individual orbits

A continuous action restricts to a continuous action on each orbit. For a σ-compact
subgroup with Baire orbit, the orbit map sends identity neighborhoods
to neighborhoods in the orbit.

If an orbit in a T1 space accumulates at `x`, infinitely many elements of the acting type move the
base point into any given neighbourhood of `x` (`AccPt.infinite_setOf_smul_mem`).

Every action on the one-point space is continuous (`PUnit.continuousSMul`), so a point is a
`G`-space for every topological monoid `G`.
-/

public section

universe u in
/-- Every action on the one-point space is continuous. -/
instance PUnit.continuousSMul {M : Type*} [TopologicalSpace M] [SMul M PUnit.{u + 1}] :
    ContinuousSMul M PUnit.{u + 1} :=
  ⟨continuous_of_const fun _ _ ↦ Subsingleton.elim _ _⟩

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

open Filter Topology

/-- If the orbit of a point `y` of a T1 space accumulates at `x`, infinitely many scalars move `y`
into a given neighbourhood of `x`. -/
@[to_additive /-- If the additive orbit of a point `y` of a T1 space accumulates at `x`, infinitely
many elements of the acting type move `y` into a given neighbourhood of `x`. -/]
theorem AccPt.infinite_setOf_smul_mem {M X : Type*} [SMul M X] [TopologicalSpace X] [T1Space X]
    {x y : X} {V : Set X} (hy : AccPt x (𝓟 (MulAction.orbit M y))) (hV : V ∈ 𝓝 x) :
    {m : M | m • y ∈ V}.Infinite := by
  refine fun hfin ↦ (hfin.image (· • y)).not_infinite ?_
  refine (Set.Infinite.of_accPt (hy.nhds_inter hV)).mono ?_
  rintro z ⟨hzV, hz⟩
  obtain ⟨m, rfl⟩ := MulAction.mem_orbit_iff.1 hz
  exact ⟨m, hzV, rfl⟩
