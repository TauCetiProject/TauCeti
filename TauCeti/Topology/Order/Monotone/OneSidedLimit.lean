/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.LeftRightLim

/-!
# One-sided limits of monotone functions

A monotone or antitone function from a linearly ordered space into a complete linear order has a
limit on each side of every point `x`, given by the indexed supremum or infimum of its values on
that side. These are the `⨆`/`⨅` forms of Mathlib's `Monotone.tendsto_nhdsLT`,
`Monotone.tendsto_nhdsGT`, `Antitone.tendsto_nhdsLT` and `Antitone.tendsto_nhdsGT`, which state
the limit as `sSup`/`sInf` of an image.

For a monotone function `f` into a conditionally complete linear order, an upper bound of `f` on a
nonempty set `s` also bounds the left limit `Function.leftLim f` at the least upper bound of `s`.
Dually, a lower bound on `s` bounds the right limit at the greatest lower bound of `s`.

If a function monotone on `(x, ∞)` is bounded below there by `b` and does not tend to `b` at `x`
from the right, then it is bounded below on `(x, ∞)` by some `c > b`, and dually on `(-∞, x)`.

## Main results

* `Monotone.tendsto_nhdsLT_biSup`, `Monotone.tendsto_nhdsGT_biInf`
* `Antitone.tendsto_nhdsLT_biInf`, `Antitone.tendsto_nhdsGT_biSup`
* `Monotone.leftLim_le_of_isLUB`, `Monotone.le_rightLim_of_isGLB`
* `MonotoneOn.exists_gt_forall_le_of_not_tendsto_nhdsGT`,
  `MonotoneOn.exists_lt_forall_ge_of_not_tendsto_nhdsLT`
-/

public section

open Filter Set Topology

variable {α β : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β] {f : α → β}

/-- A monotone function tends to the supremum of its values to the left of `x` as its argument
tends to `x` from the left. -/
theorem Monotone.tendsto_nhdsLT_biSup (hf : Monotone f) (x : α) :
    Tendsto f (𝓝[<] x) (𝓝 (⨆ y < x, f y)) := by
  have h := hf.tendsto_nhdsLT x
  rwa [sSup_image] at h

/-- A monotone function tends to the infimum of its values to the right of `x` as its argument
tends to `x` from the right. -/
theorem Monotone.tendsto_nhdsGT_biInf (hf : Monotone f) (x : α) :
    Tendsto f (𝓝[>] x) (𝓝 (⨅ y > x, f y)) := by
  have h := hf.tendsto_nhdsGT x
  rwa [sInf_image] at h

/-- If a monotone function is bounded above by `c` on a nonempty set, then its left limit at the
least upper bound of this set is at most `c`. -/
@[to_dual le_rightLim_of_isGLB /-- If a monotone function is bounded below by `c` on a nonempty set,
then its right limit at the greatest lower bound of this set is at least `c`. -/]
theorem Monotone.leftLim_le_of_isLUB {X Y : Type*} [LinearOrder X]
    [ConditionallyCompleteLinearOrder Y] [TopologicalSpace Y] [OrderTopology Y] {f : X → Y}
    (hf : Monotone f) {s : Set X} {a : X} (ha : IsLUB s a) (hs : s.Nonempty) {c : Y}
    (hc : ∀ x ∈ s, f x ≤ c) : f.leftLim a ≤ c := by
  let : TopologicalSpace X := Preorder.topology X
  have : OrderTopology X := ⟨rfl⟩
  by_cases has : a ∈ s
  · exact (hf.leftLim_le le_rfl).trans (hc a has)
  have : (𝓝[s] a).NeBot := ha.nhdsWithin_neBot hs
  have hsub : s ⊆ Iio a := fun x hx ↦ (ha.1 hx).lt_of_ne (ne_of_mem_of_not_mem hx has)
  exact le_of_tendsto ((hf.tendsto_leftLim a).mono_left (nhdsWithin_mono a hsub))
    (eventually_mem_nhdsWithin.mono hc)

/-- If a function monotone on `(x, ∞)` is bounded below there by `b` but does not tend to `b` at `x`
from the right, then it is bounded below on `(x, ∞)` by some `c > b`. -/
@[to_dual exists_lt_forall_ge_of_not_tendsto_nhdsLT /-- If a function monotone on `(-∞, x)` is
bounded above there by `b` but does not tend to `b` at `x` from the left, then it is bounded above
on `(-∞, x)` by some `c < b`. -/]
theorem MonotoneOn.exists_gt_forall_le_of_not_tendsto_nhdsGT {Y : Type*}
    [ConditionallyCompleteLinearOrder Y] [TopologicalSpace Y] [OrderTopology Y] {f : α → Y}
    {x : α} {b : Y} (hf : MonotoneOn f (Ioi x)) (hb : ∀ y, x < y → b ≤ f y)
    (h : ¬Tendsto f (𝓝[>] x) (𝓝 b)) : ∃ c, b < c ∧ ∀ y, x < y → c ≤ f y := by
  have hne : (Ioi x).Nonempty := by
    by_contra! hempty
    simp [hempty] at h
  have hbdd : BddBelow (f '' Ioi x) := ⟨b, forall_mem_image.2 hb⟩
  refine ⟨sInf (f '' Ioi x), (le_csInf (hne.image f) (forall_mem_image.2 hb)).lt_of_ne ?_,
    fun y hy ↦ csInf_le hbdd (mem_image_of_mem f hy)⟩
  rintro rfl
  exact h (hf.tendsto_nhdsGT hbdd)

/-- An antitone function tends to the infimum of its values to the left of `x` as its argument
tends to `x` from the left. -/
theorem Antitone.tendsto_nhdsLT_biInf (hf : Antitone f) (x : α) :
    Tendsto f (𝓝[<] x) (𝓝 (⨅ y < x, f y)) := by
  have h := hf.tendsto_nhdsLT x
  rwa [sInf_image] at h

/-- An antitone function tends to the supremum of its values to the right of `x` as its argument
tends to `x` from the right. -/
theorem Antitone.tendsto_nhdsGT_biSup (hf : Antitone f) (x : α) :
    Tendsto f (𝓝[>] x) (𝓝 (⨆ y > x, f y)) := by
  have h := hf.tendsto_nhdsGT x
  rwa [sSup_image] at h
