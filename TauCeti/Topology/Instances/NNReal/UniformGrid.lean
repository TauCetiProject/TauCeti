/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Finite grids in nonnegative real intervals

Every compact nonnegative real interval admits a monotone grid with prescribed positive
cell count and mesh at most the interval length divided by that count. These grids allow
pathwise variation estimates to be applied on intervals with arbitrary endpoints.

The uniform grids `j / (k + 1) * t`, `j ≤ k + 1`, of `[0, t]` have mesh `t / (k + 1)` tending to
zero (`TauCeti.exists_uniform_grids`), as used in the partition proofs of Itô's formula.
-/

public section

namespace NNReal

/-- A compact nonnegative real interval has a monotone grid with `n` cells, the prescribed
endpoints, and mesh at most its length divided by `n`. Degenerate intervals are allowed. -/
theorem exists_monotone_grid (S T : ℝ≥0) (hST : S ≤ T) (n : ℕ) (hn : 0 < n) :
    ∃ u : ℕ → ℝ≥0, Monotone u ∧ u 0 = S ∧ u n = T ∧
      ∀ i, dist (u (i + 1)) (u i) ≤ ((T - S : ℝ≥0) : ℝ) / n := by
  let u (i : ℕ) : ℝ≥0 := S + i * (T - S) / n
  have hu : Monotone u := by
    intro i j hij
    dsimp [u]
    gcongr
  refine ⟨u, hu, by simp [u], ?_, ?_⟩
  · have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [u, mul_div_cancel_left₀ _ hn']
    exact add_tsub_cancel_of_le hST
  · intro i
    rw [NNReal.dist_eq]
    simp only [u, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
    push_cast
    have he : ((S : ℝ) + (i + 1 : ℝ) * (T - S : ℝ≥0) / n) -
        (S + i * (T - S : ℝ≥0) / n) = (T - S : ℝ≥0) / n := by ring
    rw [he, abs_of_nonneg (by positivity)]

end NNReal

namespace TauCeti

open Set Filter
open scoped NNReal Topology

/-- The uniform grids `j / (k + 1) * t`, `j ≤ k + 1`, of `[0, t]` in nonnegative time are
monotone partitions of `[0, t]` whose mesh `t / (k + 1)` tends to zero. -/
theorem exists_uniform_grids (t : ℝ≥0) : ∃ (grid : ℕ → ℕ → ℝ≥0) (δ : ℕ → ℝ),
    (∀ k, MonotoneOn (grid k) (Iic (k + 1))) ∧ (∀ k, grid k 0 = 0) ∧
    (∀ k, grid k (k + 1) = t) ∧ (∀ k j, j < k + 1 → (grid k (j + 1) : ℝ) - grid k j ≤ δ k) ∧
    Tendsto δ atTop (𝓝 0) := by
  refine ⟨fun k j ↦ j / (k + 1) * t, fun k ↦ t * (1 / ((k : ℝ) + 1)), fun k i _ j _ hij ↦ ?_,
    fun k ↦ by simp, fun k ↦ ?_, fun k j _ ↦ ?_, ?_⟩
  · dsimp only
    gcongr
  · simp only [Nat.cast_add, Nat.cast_one]
    rw [div_self (by positivity), one_mul]
  · simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add,
      NNReal.coe_one, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by field_simp; ring)
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t : ℝ)

end TauCeti
