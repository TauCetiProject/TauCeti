/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Constructions
import TauCeti.Topology.Constructions.Pi

/-!
# Singleton Gδ sets in products

A singleton in a product of nontrivial spaces is a Gδ set only if the index type is countable.
Each open neighbourhood of a given point contains all points agreeing with it on some finite
set of coordinates.
-/

public section

open Set

/-- A Gδ singleton in a product of nontrivial topological spaces forces the index type to be
countable. -/
theorem IsGδ.countable_index_of_singleton_pi {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, Nontrivial (X i)] {x : ∀ i, X i}
    (hx : IsGδ ({x} : Set (∀ i, X i))) : Countable ι := by
  classical
  obtain ⟨U, hU, hEq⟩ := hx.eq_iInter_nat
  have hxU (n : ℕ) : x ∈ U n := mem_iInter.1 (hEq ▸ mem_singleton x) n
  choose s hs using fun n =>
    TauCeti.exists_finset_forall_mem_of_mem_nhds ((hU n).mem_nhds (hxU n))
  refine countable_univ_iff.1 ((countable_iUnion fun n => (s n).countable_toSet).mono fun i _ => ?_)
  by_contra hi
  obtain ⟨y, hy⟩ := exists_ne (x i)
  have hmem : Function.update x i y ∈ ({x} : Set (∀ i, X i)) := by
    rw [hEq, mem_iInter]
    intro n
    exact hs n _ fun j hj => Function.update_of_ne
      (by rintro rfl; exact hi (mem_iUnion.2 ⟨n, hj⟩)) y x
  exact hy (by simpa using congrFun (mem_singleton_iff.1 hmem) i)
