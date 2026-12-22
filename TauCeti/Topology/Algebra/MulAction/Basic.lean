/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Perfect

/-!
# Topology of individual orbits

A continuous action restricts to a continuous action on each orbit.

If an orbit in a T1 space accumulates at `x`, infinitely many elements of the acting type move the
base point into any given neighbourhood of `x` (`TauCeti.infinite_setOf_smul_mem_of_accPt`).
-/

public section

namespace MulAction

instance continuousSMul_orbit {M X : Type*} [Monoid M] [TopologicalSpace M]
    [TopologicalSpace X] [MulAction M X] [ContinuousSMul M X] (x : X) :
    ContinuousSMul M (orbit M x) :=
  Topology.IsInducing.subtypeVal.continuousSMul (M := M) continuous_id
    fun {_ _} ↦ orbit.coe_smul

end MulAction

namespace TauCeti

open Filter Topology

/-- If the orbit of a point `y` of a T1 space accumulates at `x`, infinitely many scalars move `y`
into a given neighbourhood of `x`. -/
@[to_additive /-- If the additive orbit of a point `y` of a T1 space accumulates at `x`, infinitely
many elements of the acting type move `y` into a given neighbourhood of `x`. -/]
theorem infinite_setOf_smul_mem_of_accPt {M X : Type*} [SMul M X] [TopologicalSpace X] [T1Space X]
    {x y : X} {V : Set X} (hy : AccPt x (𝓟 (MulAction.orbit M y))) (hV : V ∈ 𝓝 x) :
    {m : M | m • y ∈ V}.Infinite := by
  refine fun hfin ↦ (hfin.image (· • y)).not_infinite ?_
  refine (Set.Infinite.of_accPt (hy.nhds_inter hV)).mono ?_
  rintro z ⟨hzV, hz⟩
  obtain ⟨m, rfl⟩ := MulAction.mem_orbit_iff.1 hz
  exact ⟨m, hzV, rfl⟩

end TauCeti
