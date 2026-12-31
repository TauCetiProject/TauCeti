/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Separation.Basic

/-!
# Discreteness of a group from finiteness of returns to a neighbourhood

A `T₁` topological group acting on a topological space is discrete as soon as, for some point `x`
whose orbit map is continuous at `1`, only finitely many group elements move `x` into some
neighbourhood of `x`. No element of the group is assumed to act by a continuous map.

The criteria `TauCeti.discreteTopology_of_disjoint_smul` and
`TauCeti.discreteTopology_of_locallyFinite_smul` have hypotheses on the translates of a set instead.

## Main results

* `TauCeti.discreteTopology_of_finite_setOf_smul_mem`: the criterion.
-/

public section

open Topology

namespace TauCeti

/-- **A criterion for discreteness**: a `T₁` topological group is discrete if it acts on a
topological space with an orbit map at a point `x` which is continuous at `1`, and only finitely
many of its elements move `x` into some neighbourhood `U` of `x`. -/
theorem discreteTopology_of_finite_setOf_smul_mem {Γ X : Type*} [Group Γ] [TopologicalSpace Γ]
    [SeparatelyContinuousMul Γ] [T1Space Γ] [TopologicalSpace X] [MulAction Γ X] {x : X} {U : Set X}
    (hcont : ContinuousAt (fun γ : Γ ↦ γ • x) 1) (hU : U ∈ 𝓝 x)
    (h : {γ : Γ | γ • x ∈ U}.Finite) : DiscreteTopology Γ :=
  discreteTopology_of_isOpen_singleton_one <|
    isOpen_singleton_of_finite_mem_nhds 1 (hcont.preimage_mem_nhds (by rwa [one_smul])) h

end TauCeti
