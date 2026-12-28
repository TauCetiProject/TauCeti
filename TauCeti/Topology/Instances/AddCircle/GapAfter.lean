/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Real

import TauCeti.Topology.Instances.AddCircle.Coe

/-!
# The arcs cut out of a circle by finitely many points

Let `S` be a set of points of the circle `AddCircle p` of period `p > 0`, and move from a point `x`
in the positive direction. `AddCircle.gapAfter S x` is the infimum of the times `t > 0` at which `S`
is reached, that is, with `x + t ∈ S`. The starting point does not count as reached at time `0`, but
it is reached again after a full turn, so if `x` is the only point of `S` the gap after `x` is the
whole period.

If `S` is finite and nonempty, the infimum is attained, and `AddCircle.gapAfter S x` is the distance
from `x`, in the positive direction, to the next point of `S`. The open arcs that run from each
`y ∈ S` to the next point of `S`, the images of `(0, gapAfter S y)` under `t ↦ y + t`, are then
pairwise disjoint and cover exactly the complement of `S`.

## Main definitions

* `AddCircle.gapAfter S x`: the infimum of the positive times at which `S` is reached from `x`,
  moving in the positive direction.

## Main statements

* `AddCircle.le_gapAfter_iff`: for a nonempty `S`, the lower bounds of `gapAfter S x` are the lower
  bounds of the positive times at which `S` is reached from `x`.
* `AddCircle.isLeast_gapAfter`: for a finite nonempty `S`, the infimum is attained.
* `AddCircle.gapAfter_image_add_left`: gaps are invariant under rotations of the circle.
* `AddCircle.gapAfter_image_coe_of_isLeast`, `AddCircle.gapAfter_image_coe_of_isGreatest`: the gaps
  of a set given by real representatives in one period `[a, a + p)`, as differences of these.
* `AddCircle.pairwiseDisjoint_image_Ioo_gapAfter`, `AddCircle.iUnion_image_Ioo_gapAfter`: the arcs
  between consecutive points of a finite nonempty `S` partition the complement of `S`.
-/

public section

open Set
open scoped Pointwise

namespace AddCircle

variable {p : ℝ} {S : Set (AddCircle p)} {x : AddCircle p} {t : ℝ}

/-- The gap of the set `S` after the point `x` of the circle, in the positive direction: the infimum
of the `t > 0` with `x + t ∈ S`. When this infimum is attained, as it is for finite nonempty `S`
(`AddCircle.isLeast_gapAfter`), it is the distance from `x` to the next point of `S`. For empty `S`
it is `0`. -/
noncomputable def gapAfter (S : Set (AddCircle p)) (x : AddCircle p) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ x + (t : AddCircle p) ∈ S}

theorem gapAfter_def (S : Set (AddCircle p)) (x : AddCircle p) :
    gapAfter S x = sInf {t : ℝ | 0 < t ∧ x + (t : AddCircle p) ∈ S} := (rfl)

/-- There is no next point of the empty set, and the gap takes the junk value `0`. -/
@[simp]
theorem gapAfter_empty (x : AddCircle p) : gapAfter ∅ x = 0 := by
  simp [gapAfter_def]

/-- A least positive time at which `S` is reached from `x` is the gap after `x`. -/
theorem _root_.IsLeast.gapAfter_eq (h : IsLeast {t : ℝ | 0 < t ∧ x + (t : AddCircle p) ∈ S} t) :
    gapAfter S x = t :=
  h.csInf_eq

theorem gapAfter_nonneg (S : Set (AddCircle p)) (x : AddCircle p) : 0 ≤ gapAfter S x :=
  Real.sInf_nonneg fun _ ht ↦ ht.1.le

/-- The gap is at most every positive time at which `S` is reached. -/
theorem gapAfter_le (ht : 0 < t) (h : x + (t : AddCircle p) ∈ S) : gapAfter S x ≤ t :=
  csInf_le ⟨0, fun _ hs ↦ hs.1.le⟩ ⟨ht, h⟩

/-- No point of `S` lies on the open arc after `x` of length `gapAfter S x`. -/
theorem add_coe_notMem_of_lt_gapAfter (ht : 0 < t) (h : t < gapAfter S x) :
    x + (t : AddCircle p) ∉ S :=
  fun hmem ↦ (gapAfter_le ht hmem).not_gt h

/-- Gaps are invariant under the rotation by `y`. The simp lemma fires before its arguments are
simplified, since `simp` rewrites the image `(y + ·) '' S` to a preimage. -/
@[simp↓]
theorem gapAfter_image_add_left (S : Set (AddCircle p)) (x y : AddCircle p) :
    gapAfter ((y + ·) '' S) (y + x) = gapAfter S x := by
  simp [gapAfter_def, add_assoc]

/-- Let `S` be represented by a set `A` of real numbers in one period `[a, a + p)`. The gap after
the point represented by `y ≥ a` is `z - y`, where `z` is the least element of `A` above `y`. -/
theorem gapAfter_image_coe_of_isLeast {A : Set ℝ} {a y z : ℝ} (hA : A ⊆ Ico a (a + p))
    (hy : a ≤ y) (hz : IsLeast (A ∩ Ioi y) z) :
    gapAfter (((↑) : ℝ → AddCircle p) '' A) (y : AddCircle p) = z - y := by
  refine IsLeast.gapAfter_eq ⟨⟨sub_pos.2 hz.1.2, ?_⟩, fun t ⟨ht, hmem⟩ ↦ ?_⟩
  · rw [← coe_add, add_sub_cancel]
    exact mem_image_of_mem _ hz.1.1
  · by_contra! h
    -- Before time `z - y` the real number `y + t` is still in the period `[a, a + p)`.
    rw [← coe_add, (injOn_coe_Ico p a).mem_image_iff hA
      ⟨by linarith, by linarith [(hA hz.1.1).2]⟩] at hmem
    linarith [hz.2 ⟨hmem, lt_add_of_pos_right y ht⟩]

/-- Let `S` be represented by a set `A` of real numbers in one period `[a, a + p)`. The gap after
the point represented by the greatest element `y` of `A` wraps round to the least element `w` of
`A`, one period later: it is `w + p - y`. -/
theorem gapAfter_image_coe_of_isGreatest {A : Set ℝ} {a w y : ℝ} (hA : A ⊆ Ico a (a + p))
    (hw : IsLeast A w) (hy : IsGreatest A y) :
    gapAfter (((↑) : ℝ → AddCircle p) '' A) (y : AddCircle p) = w + p - y := by
  -- The set `A` also lies in the period `[w, w + p)`, which `y + t` leaves at time `w + p - y`.
  have hA' : A ⊆ Ico w (w + p) := fun v hv ↦
    ⟨hw.2 hv, by linarith [(hA hv).2, (hA hw.1).1]⟩
  refine IsLeast.gapAfter_eq ⟨⟨sub_pos.2 (hA' hy.1).2, ?_⟩, fun t ⟨ht, hmem⟩ ↦ ?_⟩
  · rw [← coe_add, add_sub_cancel, coe_add_period]
    exact mem_image_of_mem _ hw.1
  · by_contra! h
    rw [← coe_add, (injOn_coe_Ico p w).mem_image_iff hA'
      ⟨by linarith [hw.2 hy.1], by linarith⟩] at hmem
    linarith [hy.2 hmem]

/-- The open arcs after two distinct points `y` of `S`, the images of `(0, gapAfter S y)` under
`t ↦ y + t`, are disjoint. -/
theorem pairwiseDisjoint_image_Ioo_gapAfter (S : Set (AddCircle p)) :
    S.PairwiseDisjoint fun y ↦ (fun t : ℝ ↦ y + (t : AddCircle p)) '' Ioo 0 (gapAfter S y) := by
  -- If `y + s = z + t` with `s < t`, then `y = z + (t - s)` lies inside the arc after `z`.
  have key {y z : AddCircle p} (hy : y ∈ S) {s t : ℝ} (hs : 0 < s) (ht : t < gapAfter S z)
      (h : y + (s : AddCircle p) = z + (t : AddCircle p)) : t ≤ s := by
    by_contra! hst
    refine add_coe_notMem_of_lt_gapAfter (sub_pos.2 hst) ((sub_lt_self t hs).trans ht) ?_
    rwa [coe_sub, ← add_sub_assoc, ← h, add_sub_cancel_right]
  refine fun y hy z hz hyz ↦ Set.disjoint_left.2 ?_
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
  obtain rfl : s = t := (key hz ht.1 hs.2 h).antisymm (key hy hs.1 ht.2 h.symm)
  exact hyz (add_right_cancel h).symm

variable [hp : Fact (0 < p)]

/-- For a nonempty `S`, a real number is at most the gap after `x` exactly when it is at most every
positive time at which `S` is reached from `x`. -/
theorem le_gapAfter_iff (hne : S.Nonempty) {r : ℝ} :
    r ≤ gapAfter S x ↔ ∀ t : ℝ, 0 < t → x + (t : AddCircle p) ∈ S → r ≤ t := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨t₀, ht₀, rfl⟩ := exists_mem_Ioc_add_coe_eq x y
  exact ⟨fun h t ht hmem ↦ h.trans (gapAfter_le ht hmem),
    fun h ↦ le_csInf ⟨t₀, ht₀.1, hy⟩ fun t ht ↦ h t ht.1 ht.2⟩

/-- For a finite nonempty `S`, the next point of `S` after `x` exists: the infimum defining
`gapAfter S x` is attained. -/
theorem isLeast_gapAfter (hS : S.Finite) (hne : S.Nonempty) (x : AddCircle p) :
    IsLeast {t : ℝ | 0 < t ∧ x + (t : AddCircle p) ∈ S} (gapAfter S x) := by
  -- Up to time `p` every point of the circle is reached exactly once.
  set A : Set ℝ := {t | 0 < t ∧ x + (t : AddCircle p) ∈ S}
  have hfin : (A ∩ Ioc 0 p).Finite :=
    hS.of_injOn (f := fun t : ℝ ↦ x + (t : AddCircle p)) (fun _ ht ↦ ht.1.2) fun s hs t ht hst ↦
      (coe_eq_coe_iff_of_mem_Ioc (a := 0) (by simpa using hs.2) (by simpa using ht.2)).1
        (add_left_cancel hst)
  obtain ⟨y, hy⟩ := hne
  obtain ⟨t₀, ht₀, rfl⟩ := exists_mem_Ioc_add_coe_eq x y
  have hmem : t₀ ∈ A ∩ Ioc 0 p := ⟨⟨ht₀.1, hy⟩, ht₀⟩
  obtain ⟨m, hm, hmin⟩ := hfin.exists_minimal ⟨t₀, hmem⟩
  have hleast : IsLeast A m := minimal_iff_isLeast.1
    ⟨hm.1, fun t ht htm ↦ hmin ⟨ht, ht.1, htm.trans hm.2.2⟩ htm⟩
  rwa [hleast.gapAfter_eq]

theorem gapAfter_pos (hS : S.Finite) (hne : S.Nonempty) (x : AddCircle p) : 0 < gapAfter S x :=
  (isLeast_gapAfter hS hne x).1.1

/-- The point at distance `gapAfter S x` from `x` belongs to `S`. -/
theorem add_coe_gapAfter_mem (hS : S.Finite) (hne : S.Nonempty) (x : AddCircle p) :
    x + (gapAfter S x : AddCircle p) ∈ S :=
  (isLeast_gapAfter hS hne x).1.2

/-- Every point of the circle is reached within one turn, so a gap is at most the period. -/
theorem gapAfter_le_period (S : Set (AddCircle p)) (x : AddCircle p) : gapAfter S x ≤ p := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simpa using hp.out.le
  obtain ⟨t, ht, rfl⟩ := exists_mem_Ioc_add_coe_eq x y
  exact (gapAfter_le ht.1 hy).trans ht.2

/-- When `x` is the only point of `S`, the next point of `S` after `x` is `x` itself, a full turn
later. -/
@[simp]
theorem gapAfter_singleton_self (x : AddCircle p) : gapAfter {x} x = p := by
  refine IsLeast.gapAfter_eq ⟨⟨hp.out, by simp⟩, fun t ht ↦ ?_⟩
  by_contra! hlt
  have h0 : (t : AddCircle p) = 0 := by simpa using ht.2
  exact ht.1.ne' ((coe_eq_zero_iff_of_mem_Ico ⟨ht.1.le, hlt⟩).1 h0)

/-- **The arcs between consecutive points.** The open arcs from each point of a finite nonempty
set `S` to the next point of `S` cover exactly the complement of `S`. -/
theorem iUnion_image_Ioo_gapAfter (hS : S.Finite) (hne : S.Nonempty) :
    ⋃ y ∈ S, (fun t : ℝ ↦ y + (t : AddCircle p)) '' Ioo 0 (gapAfter S y) = Sᶜ := by
  ext z
  simp only [mem_iUnion₂, mem_image, mem_compl_iff]
  constructor
  · rintro ⟨y, -, t, ht, rfl⟩
    exact add_coe_notMem_of_lt_gapAfter ht.1 ht.2
  · intro hz
    -- Move from `z` in the negative direction to the last point `z - s` of `S` before `z`.
    obtain ⟨⟨hs, hmem⟩, hle⟩ := isLeast_gapAfter hS.neg hne.neg (-z)
    set s := gapAfter (-S) (-z)
    rw [Set.mem_neg, neg_add, neg_neg, ← sub_eq_add_neg] at hmem
    refine ⟨z - s, hmem, s, ⟨hs, ?_⟩, sub_add_cancel _ _⟩
    -- The next point of `S` after `z - s` is not before `z` by the choice of `s`, nor is it `z`.
    obtain ⟨hpos, hnext⟩ := (isLeast_gapAfter hS hne (z - s)).1
    set u := gapAfter S (z - s)
    by_contra! hus
    rcases hus.eq_or_lt with h | h
    · rw [h, sub_add_cancel] at hnext
      exact hz hnext
    · refine (sub_lt_self s hpos).not_ge (hle ⟨sub_pos.2 h, ?_⟩)
      rwa [Set.mem_neg, neg_add, neg_neg, ← sub_eq_add_neg, coe_sub, ← sub_add]

end AddCircle
