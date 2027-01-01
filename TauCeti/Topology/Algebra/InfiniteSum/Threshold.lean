/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TauCeti.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Counting summands above a threshold

For a summable family in the unit interval, rounding each term to zero or one
changes the sum by at most a multiple of the sum of the quadratic defects.
Any selection of the indices tied at the threshold is allowed.
-/

public section

/-- Count all entries strictly above `t` and any entries equal to `t`.
Each entry `x` contributes at most `x * (1 - x) / min t (1 - t)` to the error. -/
theorem HasSum.finite_and_abs_ncard_sub_le_of_threshold {ι : Type*}
    {f : ι → ℝ} {v D t : ℝ} {s : Set ι} (hf : HasSum f v)
    (hd : HasSum (fun i ↦ f i * (1 - f i)) D) (h : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hin : ∀ i ∈ s, t ≤ f i) (hout : ∀ i ∉ s, f i ≤ t) :
    s.Finite ∧ |(s.ncard : ℝ) - v| ≤ D / min t (1 - t) := by
  have hs := (hf.finite_and_ncard_nsmul_le ht.1 hin fun i _ ↦ (h i).1).1
  refine ⟨hs, ?_⟩
  have hcount : HasSum (s.indicator fun _ ↦ (1 : ℝ)) (s.ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card s hs]
    simpa using (hasSum_subtype_iff_indicator.mp (hs.toFinset.hasSum (fun _ ↦ (1 : ℝ))))
  rw [← Real.norm_eq_abs]
  apply (hcount.sub hf).norm_le_of_bounded (hd.div_const _)
  intro i
  obtain ⟨h0, h1⟩ := h i
  rw [Real.norm_eq_abs, le_div_iff₀ (lt_min ht.1 (sub_pos.mpr ht.2))]
  by_cases hi : i ∈ s
  · rw [Set.indicator_of_mem hi, abs_of_nonneg (sub_nonneg.mpr h1), mul_comm]
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hin i hi)) (sub_nonneg.mpr h1)
  · rw [Set.indicator_of_notMem hi, zero_sub, abs_neg, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (sub_le_sub_left (hout i hi) 1)) h0
