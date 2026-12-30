/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Holder

import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.Topology.MetricSpace.Holder

/-!
# Dyadic sums of smooth pieces are Hölder

For `0 < α < 1`, a series of pieces bounded by `a 2^{-jα}` and Lipschitz with constants
`b 2^{j(1-α)}` is `α`-Hölder with constant `C (a + b)`
(`TauCeti.exists_holderWith_tsum_of_rpow_mul_le`). This is the dyadic summation behind the Hölder
regularity of Littlewood–Paley series. The scalar estimate is
`TauCeti.exists_tsum_le_mul_rpow_of_rpow_mul_le`.
-/

public section

open Set
open scoped NNReal

namespace TauCeti

/-- **Dyadic sums of smooth pieces are Hölder.** For `0 < α < 1` there is `C` such that, if the
functions `fⱼ`, `j ∈ ℕ`, satisfy `‖fⱼ‖_∞ ≤ a 2^{-jα}` and are Lipschitz with constants
`b 2^{j(1-α)}`, then `∑ⱼ fⱼ` is `α`-Hölder with constant `C (a + b)`. This is how the
Littlewood–Paley pieces of a Hölder–Zygmund distribution reassemble into a Hölder function. -/
theorem exists_holderWith_tsum_of_rpow_mul_le {X Y : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup Y] [CompleteSpace Y] {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ≥0, ∀ (f : ℕ → X → Y) (a b : ℝ≥0),
      (∀ (j : ℕ) x, 2 ^ ((α : ℝ) * j) * ‖f j x‖ ≤ a) →
      (∀ (j : ℕ) x y, 2 ^ ((α : ℝ) * j) * dist (f j x) (f j y) ≤ b * 2 ^ j * dist x y) →
      HolderWith (C * (a + b)) α fun x ↦ ∑' j, f j x := by
  obtain ⟨C, hC0, hC⟩ := exists_tsum_le_mul_rpow_of_rpow_mul_le (α := α) hα0 hα1
  refine ⟨(2 * C).toNNReal, fun f a b ha hb ↦ ?_⟩
  -- Each `f · x` is summable: its terms satisfy both bounds with `b = a` and `d = 1`.
  have hsum : ∀ x, Summable fun j ↦ f j x := fun x ↦
    (hC (fun j ↦ ‖f j x‖) a.coe_nonneg a.coe_nonneg zero_le_one (fun _ ↦ norm_nonneg _)
      (ha · x) fun j ↦ (ha j x).trans (by
        rw [mul_one]
        exact le_mul_of_one_le_right a.coe_nonneg (one_le_pow₀ one_le_two))).1.of_norm
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  -- The increments `dist (f j x) (f j y)` satisfy both bounds with `2 a`, `b` and `d = dist x y`.
  obtain ⟨hgs, hg⟩ := hC (fun j ↦ dist (f j x) (f j y)) (a := 2 * a) (by positivity)
    b.coe_nonneg dist_nonneg (fun _ ↦ dist_nonneg) (fun j ↦ by
      have := dist_le_norm_add_norm (f j x) (f j y)
      nlinarith [ha j x, ha j y, Real.rpow_nonneg zero_le_two ((α : ℝ) * j)])
    (hb · x y)
  calc dist (∑' j, f j x) (∑' j, f j y) ≤ ∑' j, dist (f j x) (f j y) := by
        rw [dist_eq_norm]
        have hsub : HasSum (fun j ↦ f j x - f j y) ((∑' j, f j x) - ∑' j, f j y) :=
          (hsum x).hasSum.sub (hsum y).hasSum
        exact hsub.norm_le_of_bounded hgs.hasSum fun j ↦ (dist_eq_norm _ _).ge
    _ ≤ C * (2 * a + b) * dist x y ^ (α : ℝ) := hg
    _ ≤ ((2 * C).toNNReal * (a + b) : ℝ≥0) * dist x y ^ (α : ℝ) := by
        rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), NNReal.coe_add]
        exact mul_le_mul_of_nonneg_right (by nlinarith [a.coe_nonneg, b.coe_nonneg])
          (by positivity)

end TauCeti
