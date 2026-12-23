/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Topology.Algebra.MulAction

/-!
# Continuous actions, orbits and their closures

A continuous action restricts to a continuous action on each orbit
(`MulAction.continuousSMul_orbit`). For an action by continuous maps, the closure of an orbit
contains the closure of the orbit of each of its elements
(`MulAction.closure_orbit_subset_closure_orbit`).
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

end MulAction
