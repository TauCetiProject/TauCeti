/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import TauCeti.Combinatorics.SetFamily.VCDimSet
public import TauCeti.Statistics.Learning.Online.LittlestoneDim

/-!
# Threshold classifiers

The thresholds on a type `α` with a strict order are the classifiers `x ↦ decide (x < a)`, one
for each `a : α`. The sets where they are `true` are the initial segments `Set.Iio a`.

In a nontrivial linear order the thresholds have VC dimension `1`. For `x < y`, the thresholds at
`x` and at `y` shatter `{x}`, for example those at `a = 0` and `a = 1` on `ℕ`. For `a < b`, no
threshold is `false` at `a` and `true` at `b`, so no set of two points is shattered. But the
thresholds at `2 ^ d` points shatter a binary search tree of depth `d`, so on an infinite linear
order, for example `ℕ` or `ℝ`, their Littlestone dimension is `⊤`.

## Main definitions

* `TauCeti.thresholds α`: the class of the classifiers `x ↦ decide (x < a)` on `α`.

## Main statements

* `TauCeti.image_thresholds_eq_range_Iio`: the sets where the thresholds are `true` are the
  initial segments.
* `TauCeti.vcDimSet_thresholds`: in a nontrivial linear order the thresholds have VC
  dimension `1`.
* `TauCeti.exists_isShatteredTree_range_thresholds`: the thresholds at the points of an order
  embedding `Fin (2 ^ d) ↪o α` shatter a tree of depth `d`.
* `TauCeti.exists_isShatteredTree_image_thresholds`,
  `TauCeti.exists_isShatteredTree_thresholds_Ioc`: the same for the thresholds at the points of
  a finite set of size at least `2 ^ d`, and at the points of `Set.Ioc k (k + 2 ^ d)` in `ℕ`.
* `TauCeti.littlestoneDim_thresholds`: in an infinite linear order the thresholds have
  Littlestone dimension `⊤`.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014), Example 21.4.
-/

public section

namespace TauCeti

open Set

variable {α : Type*}

/-- The threshold classifiers `x ↦ decide (x < a)` on `α`, one for each `a : α`. -/
def thresholds (α : Type*) [LT α] [DecidableLT α] : Set (α → Bool) :=
  range fun a x ↦ decide (x < a)

/-- The defining equation of `TauCeti.thresholds`. -/
theorem thresholds_def (α : Type*) [LT α] [DecidableLT α] :
    thresholds α = range fun a x ↦ decide (x < a) := by
  rw [thresholds]

/-- The members of `TauCeti.thresholds α` are the classifiers `x ↦ decide (x < a)`. -/
@[simp, grind =]
theorem mem_thresholds [LT α] [DecidableLT α] {h : α → Bool} :
    h ∈ thresholds α ↔ ∃ a, (fun x ↦ decide (x < a)) = h := by
  rw [thresholds_def, mem_range]

/-- The sets on which the thresholds are `true` are the initial segments `Set.Iio a`. -/
@[simp]
theorem image_thresholds_eq_range_Iio [Preorder α] [DecidableLT α] :
    (fun h : α → Bool ↦ {x | h x = true}) '' thresholds α = range Iio := by
  rw [thresholds_def, ← range_comp]
  congr 1
  funext a
  ext x
  simp

/-- In a nontrivial linear order the thresholds have VC dimension `1`: the family of the sets
where they are `true` is `Set.range Set.Iio`. -/
theorem vcDimSet_thresholds [LinearOrder α] [Nontrivial α] :
    ((fun h : α → Bool ↦ {x | h x = true}) '' thresholds α).vcDimSet = 1 := by
  rw [image_thresholds_eq_range_Iio, vcDimSet_range_Iio]

/-- The thresholds at the points of an order embedding `e : Fin (2 ^ d) ↪o α` shatter a tree of
depth `d`. -/
theorem exists_isShatteredTree_range_thresholds [LinearOrder α] {d : ℕ} (e : Fin (2 ^ d) ↪o α) :
    ∃ t, (range fun i x ↦ decide (x < e i)).IsShatteredTree d t := by
  induction d with
  | zero => exact ⟨fun _ ↦ e 0, isShatteredTree_zero_iff.2 (range_nonempty _)⟩
  | succ d ih =>
    -- The root carries the largest point of the lower half: the label `false` keeps the
    -- thresholds of the lower half, the label `true` those of the upper half.
    have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
    refine exists_isShatteredTree_succ_iff.2 ⟨e ⟨2 ^ d - 1, by omega⟩, fun b ↦ ?_⟩
    cases b with
    | false =>
      obtain ⟨t, ht⟩ := ih (OrderEmbedding.ofStrictMono (fun i ↦ e ⟨i, by omega⟩)
        fun i j hij ↦ e.strictMono (Fin.lt_def.2 (Fin.lt_def.1 hij)))
      refine ⟨t, ht.mono (range_subset_iff.2 fun i ↦ mem_sep (mem_range_self _) ?_)⟩
      exact decide_eq_false (not_lt.2 (e.le_iff_le.2 (Fin.mk_le_mk.2 (by omega))))
    | true =>
      obtain ⟨t, ht⟩ := ih (OrderEmbedding.ofStrictMono (fun i ↦ e ⟨2 ^ d + i, by omega⟩)
        fun i j hij ↦ e.strictMono (Fin.mk_lt_mk.2 (Nat.add_lt_add_left hij _)))
      refine ⟨t, ht.mono (range_subset_iff.2 fun i ↦ mem_sep (mem_range_self _) ?_)⟩
      exact decide_eq_true (e.lt_iff_lt.2 (Fin.mk_lt_mk.2 (by omega)))

/-- The thresholds at the points of a finite set `s` with `2 ^ d ≤ s.card` shatter a tree of
depth `d`. -/
theorem exists_isShatteredTree_image_thresholds [LinearOrder α] {d : ℕ} {s : Finset α}
    (hs : 2 ^ d ≤ s.card) :
    ∃ t, ((fun a x ↦ decide (x < a)) '' (s : Set α)).IsShatteredTree d t := by
  obtain ⟨t, ht⟩ :=
    exists_isShatteredTree_range_thresholds ((Fin.castLEOrderEmb hs).trans (s.orderEmbOfFin rfl))
  exact ⟨t, ht.mono (range_subset_iff.2 fun i ↦ mem_image_of_mem _ (s.orderEmbOfFin_mem rfl _))⟩

/-- The thresholds `x ↦ decide (x < a)` on `ℕ` with `k < a ≤ k + 2 ^ d` shatter a tree of
depth `d`. -/
theorem exists_isShatteredTree_thresholds_Ioc (d k : ℕ) :
    ∃ t, ((fun a x ↦ decide (x < a)) '' Ioc k (k + 2 ^ d)).IsShatteredTree d t := by
  simpa using exists_isShatteredTree_image_thresholds (s := Finset.Ioc k (k + 2 ^ d)) (by simp)

/-- In an infinite linear order the thresholds have Littlestone dimension `⊤`. -/
@[simp]
theorem littlestoneDim_thresholds [LinearOrder α] [Infinite α] :
    (thresholds α).littlestoneDim = ⊤ :=
  -- The thresholds shatter a binary search tree of every depth.
  littlestoneDim_eq_top_iff.2 fun d ↦
    let ⟨_, hs⟩ := Infinite.exists_subset_card_eq α (2 ^ d)
    let ⟨t, ht⟩ := exists_isShatteredTree_image_thresholds hs.ge
    ⟨t, ht.mono ((image_subset_range _ _).trans (thresholds_def α).ge)⟩

end TauCeti
