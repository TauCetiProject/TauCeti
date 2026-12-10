/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Group.OrderIso
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Topology.Order.Lattice

/-!
# The smallest and the largest coordinate

For a nonempty finite type `ι` and a linear order `α`, `TauCeti.minCoord a` and
`TauCeti.maxCoord a` are the smallest and the largest coordinate of `a : ι → α`. Translating every
coordinate by `c` translates both by `c` (`TauCeti.minCoord_add`, `TauCeti.maxCoord_add`), and
subtracting the smallest coordinate lands on a point with nonnegative coordinates, one of which
vanishes (`TauCeti.sub_minCoord_nonneg`, `TauCeti.exists_sub_minCoord_eq_zero`). Both are
continuous. They are the depth coordinates of the diagonal collars of the quadrant
(`TauCeti.euclideanQuadrantBoundaryProdHomeomorph`) and of the corner ball
(`TauCeti.exists_isCollar_of_homeomorph_cornerBall`).
-/

public section

open Finset

namespace TauCeti

variable {ι α : Type*} [Fintype ι] [Nonempty ι]

section LinearOrder

variable [LinearOrder α]

/-- The smallest coordinate of `a : ι → α`. -/
noncomputable def minCoord (a : ι → α) : α :=
  univ.inf' univ_nonempty a

/-- The largest coordinate of `a : ι → α`. -/
noncomputable def maxCoord (a : ι → α) : α :=
  univ.sup' univ_nonempty a

theorem minCoord_le (a : ι → α) (i : ι) : minCoord a ≤ a i :=
  inf'_le a (mem_univ i)

theorem le_maxCoord (a : ι → α) (i : ι) : a i ≤ maxCoord a :=
  le_sup' a (mem_univ i)

theorem le_minCoord_iff {a : ι → α} {b : α} : b ≤ minCoord a ↔ ∀ i, b ≤ a i := by
  simp [minCoord]

theorem maxCoord_lt_iff {a : ι → α} {b : α} : maxCoord a < b ↔ ∀ i, a i < b := by
  simp [maxCoord]

theorem exists_eq_minCoord (a : ι → α) : ∃ i, a i = minCoord a :=
  let ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty a
  ⟨i, hi.symm⟩

/-- A lower bound of the coordinates that is one of them is the smallest coordinate. -/
theorem minCoord_eq_of_forall_le {a : ι → α} {b : α} (h : ∀ i, b ≤ a i) {i : ι} (hi : a i = b) :
    minCoord a = b :=
  le_antisymm (hi ▸ minCoord_le a i) (le_minCoord_iff.2 h)

end LinearOrder

section OrderedGroup

variable [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

theorem minCoord_add (a : ι → α) (c : α) : minCoord (fun i ↦ a i + c) = minCoord a + c :=
  (map_finset_inf' (OrderIso.addRight c) univ_nonempty a).symm

theorem maxCoord_add (a : ι → α) (c : α) : maxCoord (fun i ↦ a i + c) = maxCoord a + c :=
  (map_finset_sup' (OrderIso.addRight c) univ_nonempty a).symm

theorem minCoord_sub (a : ι → α) (c : α) : minCoord (fun i ↦ a i - c) = minCoord a - c := by
  simpa [sub_eq_add_neg] using minCoord_add a (-c)

theorem maxCoord_sub (a : ι → α) (c : α) : maxCoord (fun i ↦ a i - c) = maxCoord a - c := by
  simpa [sub_eq_add_neg] using maxCoord_add a (-c)

/-- Subtracting the smallest coordinate leaves nonnegative coordinates. -/
theorem sub_minCoord_nonneg (a : ι → α) (i : ι) : 0 ≤ a i - minCoord a :=
  sub_nonneg.2 (minCoord_le a i)

omit [IsOrderedAddMonoid α] in
/-- Subtracting the smallest coordinate makes some coordinate vanish. -/
theorem exists_sub_minCoord_eq_zero (a : ι → α) : ∃ i, a i - minCoord a = 0 :=
  let ⟨i, hi⟩ := exists_eq_minCoord a
  ⟨i, sub_eq_zero.2 hi⟩

end OrderedGroup

section Topology

variable [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]

@[fun_prop]
theorem continuous_minCoord : Continuous (minCoord : (ι → α) → α) :=
  Continuous.finset_inf'_apply univ_nonempty fun i _ ↦ continuous_apply i

@[fun_prop]
theorem continuous_maxCoord : Continuous (maxCoord : (ι → α) → α) :=
  Continuous.finset_sup'_apply univ_nonempty fun i _ ↦ continuous_apply i

end Topology

end TauCeti
