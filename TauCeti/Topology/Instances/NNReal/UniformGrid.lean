/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Finite grids in nonnegative real intervals

Every compact nonnegative real interval admits a monotone grid with prescribed positive
cell count and mesh at most the interval length divided by that count. These grids allow
pathwise variation estimates to be applied on intervals with arbitrary endpoints.

Rounding times up to the grid of mesh `1 / (m + 1)` gives maps that converge pointwise to
the identity and are eventually strictly increasing on every finite set of times, so time changes
can be interpolated through grid points.
-/

public section

open Filter Set
open scoped Topology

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

/-- For `t : ℝ≥0`, rounding `t` up to the grid of mesh `1 / (m + 1)`,
`⌈(m + 1) t⌉₊ / (m + 1)`, tends to `t` as `m → ∞`. This is the `ℝ≥0` counterpart, along the grid
sizes `m + 1`, of Mathlib's `tendsto_nat_ceil_mul_div_atTop`, which is stated for fields. -/
theorem tendsto_natCeil_mul_div_atTop (t : ℝ≥0) :
    Tendsto (fun m : ℕ ↦ (⌈((m + 1 : ℕ) : ℝ≥0) * t⌉₊ : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0))
      atTop (𝓝 t) := by
  -- `ℝ≥0` is `Nonneg ℝ` and `NNReal.toReal` is `Nonneg.val`, so `Nonneg.nat_ceil_coe` applies.
  have ceil_cast (a : ℝ≥0) : ⌈(a : ℝ)⌉₊ = ⌈a⌉₊ := Nonneg.nat_ceil_coe a
  -- Pass through `ℝ`: Mathlib's `tendsto_nat_ceil_mul_div_atTop` requires a field.
  apply NNReal.tendsto_coe.1
  simp only [NNReal.coe_div, NNReal.coe_natCast, ← ceil_cast]
  have h := (tendsto_nat_ceil_mul_div_atTop (R := ℝ) (a := (t : ℝ)) t.coe_nonneg).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  push_cast
  simp only [Function.comp_def] at h
  apply h.congr'
  filter_upwards with m
  rw [Nat.cast_add, Nat.cast_one, mul_comm (t : ℝ) ((m : ℝ) + 1)]

/-- On every finite set `I`, rounding times up to the grid of mesh `1 / (m + 1)` is eventually
strictly increasing, allowing time changes to be interpolated through grid points. -/
theorem _root_.Finset.eventually_strictMonoOn_natCeil_mul_div (I : Finset ℝ≥0) :
    ∀ᶠ m : ℕ in atTop, StrictMonoOn
      (fun t ↦ (⌈((m + 1 : ℕ) : ℝ≥0) * t⌉₊ : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)) I := by
  filter_upwards [(eventually_all_finset I).2 fun a _ ↦ (eventually_all_finset I).2 fun b _ ↦
    Filter.eventually_imp_distrib_left.2 fun hab ↦
      (tendsto_natCeil_mul_div_atTop a).eventually_lt
        (tendsto_natCeil_mul_div_atTop b) hab] with m hm
  exact fun a ha b hb hab ↦ hm a ha b hb hab

end NNReal
