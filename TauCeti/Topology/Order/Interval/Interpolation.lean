/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.Data.Nat.Order.Lemmas
import Mathlib.Order.Interval.Set.OrderIso

/-!
# Interpolating decreasing sequences by an order isomorphism

Two strictly decreasing sequences with the same initial value and the same limit cut
an interval into corresponding half-open pieces. Order isomorphisms matching the endpoints
glue to an order isomorphism of the whole line, fixed outside the interval. Over an ordered
field one can take the affine interpolant on each piece. For radial coordinates this allows
infinitely many changes of scale accumulating at the origin.
-/

public section

open Filter Set Topology

variable {α : Type*} [LinearOrder α] [TopologicalSpace α]
  {x y : ℕ → α} {a : α}

/-- A point above the limit and at most the initial value lies in a consecutive band. -/
theorem Filter.Tendsto.exists_mem_Ioc_succ [ClosedIciTopology α]
    (hx : Tendsto x atTop (𝓝 a)) {t : α}
    (ht : t ∈ Ioc a (x 0)) : ∃ n, t ∈ Ioc (x (n + 1)) (x n) := by
  obtain ⟨n, hn, hn'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun n ↦ x n < t) ht.2.not_gt (hx.eventually_lt_const ht.1).exists
  exact ⟨n, hn', not_lt.mp hn⟩

namespace StrictAnti

/-- Glue changes of coordinates on consecutive intervals between decreasing sequences.
The two sequences must have the same initial value and limit. -/
theorem exists_orderIso_eqOn_Ioc [OrderClosedTopology α] (hx : StrictAnti x) (hy : StrictAnti y)
    (lx : Tendsto x atTop (𝓝 a)) (ly : Tendsto y atTop (𝓝 a)) (h₀ : x 0 = y 0)
    (e : ℕ → α ≃o α) (hl : ∀ n, e n (x (n + 1)) = y (n + 1))
    (hr : ∀ n, e n (x n) = y n) :
    ∃ h : α ≃o α, EqOn h id (Ioo a (x 0))ᶜ ∧
      ∀ n, EqOn h (e n) (Ioc (x (n + 1)) (x n)) := by
  have index {s t : α} {i j : ℕ} (hs : s ∈ Ioc (x (i + 1)) (x i))
      (ht : t ∈ Ioc (x (j + 1)) (x j)) (hst : s ≤ t) : j ≤ i :=
    Nat.le_of_lt_succ (hx.lt_iff_gt.mp (hs.1.trans_le (hst.trans ht.2)))
  have hex (t : α) : ∃ z, (t ∉ Ioc a (x 0) → z = t) ∧
      ∀ n, t ∈ Ioc (x (n + 1)) (x n) → z = e n t := by
    by_cases ht : t ∈ Ioc a (x 0)
    · obtain ⟨i, hi⟩ := lx.exists_mem_Ioc_succ ht
      refine ⟨e i t, fun h ↦ (h ht).elim, fun j hj ↦ ?_⟩
      rw [le_antisymm (index hj hi le_rfl) (index hi hj le_rfl)]
    · exact ⟨t, fun _ ↦ rfl, fun n hn ↦ (ht ⟨(hx.lt_of_tendsto lx _).trans hn.1,
        hn.2.trans (hx.antitone (Nat.zero_le n))⟩).elim⟩
  choose f hf he using hex
  have image (n : ℕ) : f '' Ioc (x (n + 1)) (x n) = Ioc (y (n + 1)) (y n) := by
    have heq : EqOn f (e n) (Ioc (x (n + 1)) (x n)) := fun t ht ↦ he t n ht
    rw [heq.image_eq, OrderIso.image_Ioc, hl, hr]
  have him (n : ℕ) : MapsTo f (Ioc (x (n + 1)) (x n)) (Ioc (y (n + 1)) (y n)) :=
    mapsTo_iff_image_subset.mpr (image n).subset
  have hmono : StrictMono f := by
    intro s t hst
    by_cases hs : s ∈ Ioc a (x 0) <;> by_cases ht : t ∈ Ioc a (x 0)
    · obtain ⟨i, hi⟩ := lx.exists_mem_Ioc_succ hs
      obtain ⟨j, hj⟩ := lx.exists_mem_Ioc_succ ht
      rcases (index hi hj hst.le).eq_or_lt with rfl | hji
      · rw [he s _ hi, he t _ hj]
        exact (e _).strictMono hst
      · exact ((him i hi).2.trans (hy.antitone hji)).trans_lt (him j hj).1
    · obtain ⟨i, hi⟩ := lx.exists_mem_Ioc_succ hs
      rw [hf t ht]
      exact ((him i hi).2.trans (hy.antitone (Nat.zero_le i))).trans_lt
        (h₀.symm.trans_lt (lt_of_not_ge fun h ↦ ht ⟨hs.1.trans hst, h⟩))
    · obtain ⟨j, hj⟩ := lx.exists_mem_Ioc_succ ht
      rw [hf s hs]
      exact (le_of_not_gt fun h ↦ hs ⟨h, hst.le.trans ht.2⟩).trans_lt
        ((hy.lt_of_tendsto ly _).trans (him j hj).1)
    · rwa [hf s hs, hf t ht]
  have hsurj : Function.Surjective f := by
    intro t
    by_cases ht : t ∈ Ioc a (x 0)
    · rw [h₀] at ht
      obtain ⟨i, hi⟩ := ly.exists_mem_Ioc_succ ht
      rw [← image i] at hi
      exact image_subset_range _ _ hi
    · exact ⟨t, hf t ht⟩
  refine ⟨hmono.orderIsoOfSurjective f hsurj, ?_, fun n t ht ↦ he t n ht⟩
  intro t ht
  by_cases h : t = x 0
  · subst t
    exact (he _ 0 ⟨hx (Nat.lt_succ_self 0), le_rfl⟩).trans ((hr 0).trans h₀.symm)
  · exact hf t fun hm ↦ ht ⟨hm.1, hm.2.lt_of_ne h⟩

/-- Piecewise affine interpolation of two strictly decreasing sequences with a common
initial value and limit. The interpolant fixes both endpoints and everything outside. -/
theorem exists_orderIso_interpolate {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [TopologicalSpace K] [OrderClosedTopology K] {u v : ℕ → K} {b : K}
    (hu : StrictAnti u) (hv : StrictAnti v) (lu : Tendsto u atTop (𝓝 b))
    (lv : Tendsto v atTop (𝓝 b)) (h₀ : u 0 = v 0) :
    ∃ h : K ≃o K, EqOn h id (Ioo b (u 0))ᶜ ∧ (∀ n, h (u n) = v n) ∧
      ∀ n, ∀ t ∈ Icc (u (n + 1)) (u n),
        h t = (t - u (n + 1)) * ((v n - v (n + 1)) / (u n - u (n + 1))) + v (n + 1) := by
  let m (n : ℕ) := (v n - v (n + 1)) / (u n - u (n + 1))
  have du (n : ℕ) := sub_pos.mpr (hu (Nat.lt_succ_self n))
  have hm (n : ℕ) : 0 < m n := div_pos (sub_pos.mpr (hv (Nat.lt_succ_self n))) (du n)
  let e (n : ℕ) := ((OrderIso.subRight (u (n + 1))).trans
    (OrderIso.mulRight₀ (m n) (hm n))).trans (OrderIso.addRight (v (n + 1)))
  have he (n : ℕ) (t : K) : e n t = (t - u (n + 1)) * m n + v (n + 1) := by
    simp [e]
  have hl (n : ℕ) : e n (u (n + 1)) = v (n + 1) := by simp [he]
  have hr (n : ℕ) : e n (u n) = v n := by
    rw [he, mul_div_cancel₀ _ (du n).ne', sub_add_cancel]
  obtain ⟨h, hfix, hpiece⟩ := hu.exists_orderIso_eqOn_Ioc hv lu lv h₀ e hl hr
  have hgrid (n : ℕ) : h (u n) = v n :=
    (hpiece n ⟨hu (Nat.lt_succ_self n), le_rfl⟩).trans (hr n)
  refine ⟨h, hfix, hgrid, fun n t ht ↦ ?_⟩
  apply Eq.trans _ (he n t)
  rcases ht.1.eq_or_lt with rfl | hlt
  · exact (hgrid _).trans (hl n).symm
  · exact hpiece n ⟨hlt, ht.2⟩

end StrictAnti
