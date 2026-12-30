/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.TypeStar
import TauCeti.Topology.Connected.Basic

/-!
# Graph reachability from a locally finite closed cover

A preconnected union of locally finite closed sets gives finite chains of overlapping members.
This file carries such chains to walks in a graph whenever each overlap gives graph reachability.
-/

public section

open Set

/-- In a preconnected union of locally finite closed sets, suppose each overlap gives reachability
between the vertices assigned to those sets. Then the vertices assigned to any two nonempty members
are reachable. -/
theorem IsPreconnected.reachable_of_iUnion_of_isClosed
    {I X V : Type*} [TopologicalSpace X] {G : SimpleGraph V} {U : I → Set X}
    (hc : IsPreconnected (⋃ i, U i)) (f : I → V) (hf : LocallyFinite U)
    (hclosed : ∀ i, IsClosed (U i))
    (hreach : ∀ i j, (U i ∩ U j).Nonempty → G.Reachable (f i) (f j))
    {i j : I} (hi : (U i).Nonempty) (hj : (U j).Nonempty) :
    G.Reachable (f i) (f j) := by
  rw [SimpleGraph.reachable_eq_reflTransGen] at hreach ⊢
  exact Relation.ReflTransGen.lift' f hreach i j
    (hc.transGen_of_iUnion_of_isClosed hf hclosed i j hi hj).to_reflTransGen
