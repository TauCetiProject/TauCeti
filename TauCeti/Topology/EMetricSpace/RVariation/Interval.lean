/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.EMetricSpace.RVariation.Basic

import Mathlib.Analysis.MeanInequalities

/-!
# Variation on adjacent intervals

The power of the variation is superadditive across adjacent intervals, by concatenating the two
partitions as in Mathlib's `eVariationOn.add_le_union`. The variation itself is subadditive
for exponents at least one, by splitting crossing increments and applying Minkowski's inequality.
-/

public section

open Set
open scoped ENNReal NNReal

namespace TauCeti

variable {α E : Type*} [LinearOrder α] {p : ℝ≥0}

/-- Raising the variation to its exponent removes the outer root from the partition sums. -/
theorem rEVariationOn_rpow_eq_iSup [EDist E] (hp : 0 < p) (f : α → E) (s : Set α) :
    rEVariationOn (p : ℝ≥0∞) f s ^ (p : ℝ) =
      ⨆ q : ℕ × {u : ℕ → α // Monotone u ∧ ∀ i, u i ∈ s},
        ∑ i ∈ Finset.range q.1, edist (f (q.2.val (i + 1))) (f (q.2.val i)) ^ (p : ℝ) := by
  have hp' : 0 < (p : ℝ) := hp
  have hp₀ : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
  rw [rEVariationOn_of_ne_zero_of_ne_top hp₀ ENNReal.coe_ne_top, ENNReal.iSup_rpow_of_pos hp']
  simp [← ENNReal.rpow_mul, hp'.ne']

/-- Across adjacent intervals, the sum of the variations raised to the exponent is bounded
by the corresponding power of the variation on the whole interval. -/
theorem rEVariationOn.rpow_Icc_add_rpow_Icc_le [EDist E] (hp : 0 < p) (f : α → E)
    {a b c : α} (hab : a ≤ b) (hbc : b ≤ c) :
    rEVariationOn (p : ℝ≥0∞) f (Icc a b) ^ (p : ℝ) +
      rEVariationOn (p : ℝ≥0∞) f (Icc b c) ^ (p : ℝ) ≤
        rEVariationOn (p : ℝ≥0∞) f (Icc a c) ^ (p : ℝ) := by
  simp only [rEVariationOn_rpow_eq_iSup hp]
  have : Nonempty {u : ℕ → α // Monotone u ∧ ∀ i, u i ∈ Icc a b} :=
    ⟨⟨fun _ ↦ b, monotone_const, fun _ ↦ right_mem_Icc.mpr hab⟩⟩
  have : Nonempty {u : ℕ → α // Monotone u ∧ ∀ i, u i ∈ Icc b c} :=
    ⟨⟨fun _ ↦ b, monotone_const, fun _ ↦ left_mem_Icc.mpr hbc⟩⟩
  apply ENNReal.iSup_add_iSup_le
  rintro ⟨n, ⟨u, hu, hus⟩⟩ ⟨m, ⟨v, hv, hvs⟩⟩
  let w : ℕ → α := fun i ↦ if i ≤ n then u i else v (i - (n + 1))
  have hw : Monotone w := by
    intro i j hij
    by_cases hj : j ≤ n
    · simpa [w, hj, hij.trans hj] using hu hij
    by_cases hi : i ≤ n
    · simpa [w, hi, hj] using (hus i).2.trans (hvs (j - (n + 1))).1
    · simpa [w, hi, hj] using hv (Nat.sub_le_sub_right hij (n + 1))
  have hws (i : ℕ) : w i ∈ Icc a c := by
    by_cases hi : i ≤ n
    · simpa [w, hi] using Icc_subset_Icc_right hbc (hus i)
    · simpa [w, hi] using Icc_subset_Icc_left hab (hvs (i - (n + 1)))
  let g (i : ℕ) := edist (f (w (i + 1))) (f (w i)) ^ (p : ℝ)
  have h₁ : ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ (p : ℝ) =
      ∑ i ∈ Finset.range n, g i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    simp only [g, w, ite_eq_left hi'.le, ite_eq_left (Nat.succ_le_of_lt hi')]
  have h₂ : ∑ i ∈ Finset.range m, edist (f (v (i + 1))) (f (v i)) ^ (p : ℝ) =
      ∑ i ∈ Finset.range m, g (n + 1 + i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : ¬ n + 1 + i ≤ n := by omega
    have hi' : ¬ n + 1 + i + 1 ≤ n := by omega
    have hshift : n + 1 + i + 1 - (n + 1) = i + 1 := by omega
    simp only [g, w, ite_eq_right hi, ite_eq_right hi', Nat.add_sub_cancel_left, hshift]
  rw [h₁, h₂]
  refine le_iSup_of_le (n + 1 + m, ⟨w, hw, hws⟩) ?_
  rw [Finset.sum_range_add, Finset.sum_range_succ _ n]
  exact add_le_add (le_self_add (b := g n)) le_rfl

/-- The variation on a singleton vanishes at every exponent. -/
@[simp]
theorem rEVariationOn_singleton [PseudoEMetricSpace E] (r : ℝ≥0∞) (f : α → E) (a : α) :
    rEVariationOn r f {a} = 0 := by
  rcases eq_or_ne r 0 with rfl | hr₀
  · rw [rEVariationOn_zero]
    refine iSup_eq_bot.2 fun ⟨u, _, hu⟩ ↦ ?_
    simp [fun i ↦ mem_singleton_iff.mp (hu i)]
  rcases eq_or_ne r ⊤ with rfl | hrt
  · rw [rEVariationOn_top]
    refine iSup_eq_bot.2 fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ?_
    simp [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy]
  apply le_antisymm _ bot_le
  rw [rEVariationOn_le_iff hr₀ hrt]
  intro n u _ hu
  have h := ENNReal.toReal_pos hr₀ hrt
  simp [fun i ↦ mem_singleton_iff.mp (hu i), ENNReal.zero_rpow_of_pos h,
    ENNReal.zero_rpow_of_pos (inv_pos.mpr h)]

variable [PseudoEMetricSpace E]

/-- For exponents at least one, the variation on `[a, c]` is at most the sum of the variations
on `[a, b]` and `[b, c]`, allowing empty intervals. -/
theorem rEVariationOn.Icc_le_add_Icc (hp : 1 ≤ p) (f : α → E) (a b c : α) :
    rEVariationOn (p : ℝ≥0∞) f (Icc a c) ≤
      rEVariationOn (p : ℝ≥0∞) f (Icc a b) + rEVariationOn (p : ℝ≥0∞) f (Icc b c) := by
  by_cases hab : a ≤ b
  swap
  · exact (rEVariationOn.mono _ _ (Icc_subset_Icc_left (le_of_not_ge hab))).trans le_add_self
  by_cases hbc : b ≤ c
  swap
  · exact (rEVariationOn.mono _ _ (Icc_subset_Icc_right (le_of_not_ge hbc))).trans le_self_add
  have hp' : (1 : ℝ) ≤ p := hp
  have hp₀ : (p : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le hp).ne'
  rw [rEVariationOn_le_iff hp₀ ENNReal.coe_ne_top]
  intro n u hu hus
  let l (i : ℕ) := min (u i) b
  let r (i : ℕ) := max (u i) b
  have hl : Monotone l := fun _ _ hij ↦ min_le_min_right _ (hu hij)
  have hr : Monotone r := fun _ _ hij ↦ max_le_max_right _ (hu hij)
  have hls (i : ℕ) : l i ∈ Icc a b := ⟨le_min (hus i).1 hab, min_le_right _ _⟩
  have hrs (i : ℕ) : r i ∈ Icc b c := ⟨le_max_right _ _, max_le (hus i).2 hbc⟩
  have hsplit (i : ℕ) : edist (f (u (i + 1))) (f (u i)) ≤
      edist (f (l (i + 1))) (f (l i)) + edist (f (r (i + 1))) (f (r i)) := by
    by_cases hhigh : u (i + 1) ≤ b
    · simp [l, r, hhigh, (hu (Nat.le_succ i)).trans hhigh]
    by_cases hlow : b ≤ u i
    · simp [l, r, hlow, hlow.trans (hu (Nat.le_succ i))]
    simpa [l, r, min_eq_right (le_of_not_ge hhigh), max_eq_left (le_of_not_ge hhigh),
      min_eq_left (le_of_not_ge hlow), max_eq_right (le_of_not_ge hlow), add_comm] using
      edist_triangle (f (u (i + 1))) (f b) (f (u i))
  simp only [ENNReal.coe_toReal, ← one_div]
  refine le_trans ?_ ((ENNReal.Lp_add_le (Finset.range n)
      (fun i ↦ edist (f (l (i + 1))) (f (l i)))
      (fun i ↦ edist (f (r (i + 1))) (f (r i))) hp').trans ?_)
  · gcongr with i _
    exact hsplit i
  · simpa only [one_div, ENNReal.coe_toReal] using
      add_le_add (rEVariationOn.sum_le hp₀ ENNReal.coe_ne_top f n hl hls)
        (rEVariationOn.sum_le hp₀ ENNReal.coe_ne_top f n hr hrs)

end TauCeti
