/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import TauCeti.Combinatorics.SetFamily.VCDimSet
public import TauCeti.Statistics.Learning.Online.StandardOptimalLearner

/-!
# Threshold classifiers

The thresholds on a type `α` with a strict order are the classifiers `x ↦ decide (x < a)`, one
for each `a : α`. The sets where they are `true` are the initial segments `Set.Iio a`.

In a nontrivial linear order the thresholds have VC dimension `1`. For `x < y`, the thresholds at
`x` and at `y` shatter `{x}`, for example those at `a = 0` and `a = 1` on `ℕ`. For `a < b`, no
threshold is `false` at `a` and `true` at `b`, so no set of two points is shattered. But the
thresholds form a chain for the pointwise order, and the thresholds at `2 ^ d` points shatter a
binary search tree of depth `d`, so on an infinite linear order, for example `ℕ` or `ℝ`, their
Littlestone dimension is `⊤`. By Littlestone's theorem, every online learner then has mistake
bound `⊤` on them.

The restrictions of the thresholds on `ℕ` to `Fin N`, that is to `{0, …, N - 1}`, form a finite
class of `N + 1` members. For `N ≠ 0` its VC dimension is `1`, and its Littlestone dimension is
`⌊log₂ (N + 1)⌋`, so it attains the bound `Set.littlestoneDim_le_log_ncard`.

## Main definitions

* `TauCeti.thresholds α`: the class of the classifiers `x ↦ decide (x < a)` on `α`.

## Main statements

* `TauCeti.image_thresholds_eq_range_Iio`: the sets where the thresholds are `true` are the
  initial segments.
* `TauCeti.vcDimSet_thresholds`: in a nontrivial linear order the thresholds have VC
  dimension `1`.
* `TauCeti.strictMono_decide_lt`, `TauCeti.isChain_thresholds`: a larger threshold point gives a
  larger classifier, so in a linear order the thresholds form a chain.
* `TauCeti.infinite_thresholds`: on an infinite linear order there are infinitely many
  thresholds.
* `TauCeti.exists_isShatteredTree_range_thresholds`: the thresholds at the points of an order
  embedding `Fin (2 ^ d) ↪o α` shatter a tree of depth `d`.
* `TauCeti.exists_isShatteredTree_image_thresholds`,
  `TauCeti.exists_isShatteredTree_thresholds_Ioc`: the same for the thresholds at the points of
  a finite set of size at least `2 ^ d`, and at the points of `Set.Ioc k (k + 2 ^ d)` in `ℕ`.
* `TauCeti.littlestoneDim_thresholds`: in an infinite linear order the thresholds have
  Littlestone dimension `⊤`.
* `TauCeti.mistakeBound_thresholds`: in an infinite linear order every learner has mistake bound
  `⊤` on the thresholds.
* `TauCeti.ncard_image_comp_val_thresholds`, `TauCeti.vcDimSet_image_comp_val_thresholds`,
  `TauCeti.littlestoneDim_image_comp_val_thresholds`: the restrictions of the thresholds on `ℕ`
  to `Fin N` form a class of `N + 1` members, of VC dimension `1` for `N ≠ 0` and of Littlestone
  dimension `⌊log₂ (N + 1)⌋`.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014), Example 21.4, and Example 21.2 for the bound
  `⌊log₂ |H|⌋`, and Theorem 21.9 for the gap between the two dimensions.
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

/-- A larger threshold point gives a larger classifier: for `a < b`, the threshold at `b` is
`true` wherever the threshold at `a` is, and also at `a`. -/
theorem strictMono_decide_lt [Preorder α] [DecidableLT α] :
    StrictMono fun (a : α) (x : α) ↦ decide (x < a) := fun a b hab ↦
  Pi.lt_def.2 ⟨fun x ↦ Bool.le_iff_imp.2 fun hx ↦
    decide_eq_true ((of_decide_eq_true hx).trans hab), a, by simp [hab]⟩

/-- On an infinite linear order there are infinitely many thresholds. -/
theorem infinite_thresholds [LinearOrder α] [Infinite α] :
    (thresholds α).Infinite :=
  thresholds_def α ▸ infinite_range_of_injective strictMono_decide_lt.injective

/-- In a linear order the thresholds form a chain for the pointwise order. -/
theorem isChain_thresholds [LinearOrder α] : IsChain (· ≤ ·) (thresholds α) :=
  thresholds_def α ▸ strictMono_decide_lt.monotone.isChain_range

/-- The thresholds at the points of an order embedding `e : Fin (2 ^ d) ↪o α` shatter a tree of
depth `d`. -/
theorem exists_isShatteredTree_range_thresholds [LinearOrder α] {d : ℕ} (e : Fin (2 ^ d) ↪o α) :
    ∃ t, (range fun i x ↦ decide (x < e i)).IsShatteredTree d t :=
  have : Nonempty α := ⟨e 0⟩
  exists_isShatteredTree_of_le_littlestoneDim (range_nonempty _)
    (natCast_le_littlestoneDim_of_strictMono _ (strictMono_decide_lt.comp e.strictMono)
      mem_range_self)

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

/-- In an infinite linear order the thresholds have Littlestone dimension `⊤`: they form an
infinite chain. -/
@[simp]
theorem littlestoneDim_thresholds [LinearOrder α] [Infinite α] :
    (thresholds α).littlestoneDim = ⊤ :=
  littlestoneDim_eq_top_of_isChain isChain_thresholds infinite_thresholds

/-- In an infinite linear order every learner has mistake bound `⊤` on the thresholds, although
their VC dimension is `1`: no learner has a finite mistake bound on them. -/
@[simp]
theorem mistakeBound_thresholds [LinearOrder α] [Infinite α] (A : Learner α) :
    mistakeBound A (thresholds α) = ⊤ :=
  top_le_iff.1 (littlestoneDim_thresholds (α := α) ▸ littlestoneDim_le_mistakeBound _ A)

/-! ### Thresholds restricted to `{0, …, N - 1}` -/

/-- The restrictions to `Fin N` of the thresholds on `ℕ` are the thresholds at the points
`a ≤ N`: the threshold at any `a ≥ N` is `true` on all of `Fin N`. -/
theorem image_comp_val_thresholds (N : ℕ) :
    (fun h : ℕ → Bool ↦ h ∘ Fin.val) '' thresholds ℕ =
      (fun a (x : Fin N) ↦ decide ((x : ℕ) < a)) '' Iic N := by
  ext h
  simp only [mem_image, mem_thresholds, mem_Iic]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨min a N, min_le_right _ _, funext fun x ↦ by simp [x.isLt]⟩
  · rintro ⟨a, -, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, rfl⟩

/-- The thresholds on `ℕ` have `N + 1` different restrictions to `Fin N`, one for each
`a ≤ N`. -/
@[simp]
theorem ncard_image_comp_val_thresholds (N : ℕ) :
    ((fun h : ℕ → Bool ↦ h ∘ Fin.val) '' thresholds ℕ : Set (Fin N → Bool)).ncard = N + 1 := by
  rw [image_comp_val_thresholds, InjOn.ncard_image, ← Finset.coe_Iic, ncard_coe_finset,
    Nat.card_Iic]
  -- For `a < b ≤ N`, the restrictions of the thresholds at `a` and `b` differ at `a`.
  intro a ha b hb hab
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · simpa [h] using congrFun hab ⟨a, h.trans_le hb⟩
  · simpa [h] using congrFun hab ⟨b, h.trans_le ha⟩

/-- The restrictions to `Fin N` of the thresholds on `ℕ` form a chain for the pointwise order. -/
theorem isChain_image_comp_val_thresholds (N : ℕ) :
    IsChain (· ≤ ·) ((fun h : ℕ → Bool ↦ h ∘ Fin.val) '' thresholds ℕ : Set (Fin N → Bool)) :=
  Monotone.isChain_image (f := fun h : ℕ → Bool ↦ h ∘ (Fin.val : Fin N → ℕ)) (fun _ _ h x ↦ h x)
    isChain_thresholds

/-- For `N ≠ 0`, the restrictions to `Fin N` of the thresholds on `ℕ` have VC dimension `1`. The
hypothesis excludes `Fin 0`, on which the only finite set is `∅`, so that no family of sets in it
has VC dimension `1`. -/
theorem vcDimSet_image_comp_val_thresholds {N : ℕ} (hN : N ≠ 0) :
    ((fun h : Fin N → Bool ↦ {x | h x = true}) ''
      ((fun h : ℕ → Bool ↦ h ∘ Fin.val) '' thresholds ℕ)).vcDimSet = 1 := by
  refine vcDimSet_eq_one_of_isChain (Monotone.isChain_image
    (f := fun h : Fin N → Bool ↦ {x | h x = true})
    (fun _ _ h x hx ↦ Bool.eq_true_of_true_le (hx.symm.trans_le (h x)))
    (isChain_image_comp_val_thresholds N)) ?_
  -- The thresholds at `0` and at `N` restrict to the empty set and to all of `Fin N`.
  refine ⟨_, mem_image_of_mem _ (mem_image_of_mem _ ⟨0, rfl⟩), _,
    mem_image_of_mem _ (mem_image_of_mem _ ⟨N, rfl⟩), fun h ↦ ?_⟩
  simpa using (Set.ext_iff.1 h ⟨0, Nat.pos_of_ne_zero hN⟩).2

/-- The restrictions to `Fin N` of the thresholds on `ℕ` have Littlestone dimension
`⌊log₂ (N + 1)⌋`. Since they form a class of `N + 1` members, this attains the bound
`Set.littlestoneDim_le_log_ncard`. -/
@[simp]
theorem littlestoneDim_image_comp_val_thresholds (N : ℕ) :
    ((fun h : ℕ → Bool ↦ h ∘ Fin.val) '' thresholds ℕ : Set (Fin N → Bool)).littlestoneDim =
      Nat.log 2 (N + 1) := by
  rw [littlestoneDim_eq_log_ncard_of_isChain (isChain_image_comp_val_thresholds N) (toFinite _),
    ncard_image_comp_val_thresholds]

end TauCeti
