/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.PiLex
public import Mathlib.Topology.MetricSpace.PiNat

/-!
# The lexicographic order on sequence spaces

A point `x` of a product `∀ n, E n` indexed by `ℕ`, such as Cantor space `ℕ → Bool` or Baire space
`ℕ → ℕ`, is lexicographically smaller than `y`, `toLex x < toLex y`, when the two agree before
some index `i` and `x i < y i`. This file relates this order to the cylinders `PiNat.cylinder x n`,
the sets of points agreeing with `x` before `n`, which form a basis of the product topology when
every factor is discrete.

* The open rays of the lexicographic order are open in the product topology
  (`PiNat.isOpen_setOf_toLex_lt`, `PiNat.isOpen_setOf_lt_toLex`): whether `x < y` is decided by
  the coordinates up to the first one where they differ.
* Cylinders are order-convex (`PiNat.mem_cylinder_of_toLex_lt_of_toLex_lt`): a point
  lexicographically between two points of the same cylinder lies in it.

Together these let the lexicographic order on a subspace of Cantor space recover its topology, as
in the proof of Sierpiński's characterization of the rationals.
-/

public section

open Set

namespace PiNat

variable {E : ℕ → Type*}

/-- A point lexicographically between two points of a cylinder lies in that cylinder. -/
theorem mem_cylinder_of_toLex_lt_of_toLex_lt [∀ n, Preorder (E n)] {x y z : ∀ n, E n} {n : ℕ}
    (hxy : toLex x < toLex y) (hyz : toLex y < toLex z) (hz : z ∈ cylinder x n) :
    y ∈ cylinder x n := by
  obtain ⟨i, hi, hxyi⟩ := hxy
  obtain ⟨k, hk, hyzk⟩ := hyz
  simp only [Pi.toLex_apply] at hi hxyi hk hyzk
  rw [mem_cylinder_iff] at hz ⊢
  -- The points `x` and `y` first differ at `i`; it suffices to show that `n ≤ i`.
  suffices n ≤ i from fun j hj => (hi j (by omega)).symm
  by_contra! hin
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact lt_irrefl (x i) (by rwa [hk i hik, hz i hin] at hxyi)
  · exact lt_irrefl (x i) (hxyi.trans (by rwa [hz i hin] at hyzk))
  · exact lt_irrefl (x k) (by rwa [← hi k hki, hz k (hki.trans hin)] at hyzk)

variable [∀ n, TopologicalSpace (E n)] [∀ n, DiscreteTopology (E n)] [∀ n, LT (E n)]

/-- In a product of discrete spaces indexed by `ℕ`, the points lexicographically above a given
point form an open set. -/
theorem isOpen_setOf_toLex_lt (x : ∀ n, E n) : IsOpen {y : ∀ n, E n | toLex x < toLex y} := by
  refine isOpen_iff_forall_mem_open.2 fun y ⟨i, hi, hxy⟩ => ⟨cylinder y (i + 1),
    fun z hz => ⟨i, fun j hj => ?_, ?_⟩, isOpen_cylinder (E := E) y _, self_mem_cylinder y _⟩
  · rw [mem_cylinder_iff] at hz
    simpa [hz j (by omega)] using hi j hj
  · rw [mem_cylinder_iff] at hz
    simpa [hz i (by omega)] using hxy

/-- In a product of discrete spaces indexed by `ℕ`, the points lexicographically below a given
point form an open set. -/
theorem isOpen_setOf_lt_toLex (x : ∀ n, E n) : IsOpen {y : ∀ n, E n | toLex y < toLex x} := by
  refine isOpen_iff_forall_mem_open.2 fun y ⟨i, hi, hyx⟩ => ⟨cylinder y (i + 1),
    fun z hz => ⟨i, fun j hj => ?_, ?_⟩, isOpen_cylinder (E := E) y _, self_mem_cylinder y _⟩
  · rw [mem_cylinder_iff] at hz
    simpa [hz j (by omega)] using hi j hj
  · rw [mem_cylinder_iff] at hz
    simpa [hz i (by omega)] using hyx

end PiNat
