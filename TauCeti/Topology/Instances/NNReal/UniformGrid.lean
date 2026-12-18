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

Rounding times up to the grid of mesh `1 / (m + 1)` with `NNReal.ceilGrid` gives maps that
lie above their argument, are zero at zero and compare with rounding down by
`NNReal.ceilGrid_le_iff`. They are at most `m + 1` when their argument is, converge pointwise
to the identity and are eventually strictly increasing on every finite set of times, so time
changes can be interpolated through grid points.
The floor-grid index is below `(m + 1)²` exactly before the same horizon.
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

/-- `ceilGrid m t` is the least point of the grid of mesh `1 / (m + 1)` at or above `t`. -/
noncomputable def ceilGrid (m : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  (⌈((m + 1 : ℕ) : ℝ≥0) * t⌉₊ : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)

/-- The defining formula for `ceilGrid`. -/
theorem ceilGrid_def (m : ℕ) (t : ℝ≥0) :
    ceilGrid m t = (⌈((m + 1 : ℕ) : ℝ≥0) * t⌉₊ : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0) := ceilGrid.eq_1 m t

/-- Rounding zero up to any grid gives zero. -/
@[simp] theorem ceilGrid_zero (m : ℕ) : ceilGrid m 0 = 0 := by simp [ceilGrid_def]

/-- Multiplying `ceilGrid m t` by the grid count gives its ceiling numerator. -/
theorem mul_ceilGrid (m : ℕ) (t : ℝ≥0) :
    ((m + 1 : ℕ) : ℝ≥0) * ceilGrid m t = (⌈((m + 1 : ℕ) : ℝ≥0) * t⌉₊ : ℝ≥0) := by
  rw [ceilGrid_def, mul_div_cancel₀ _ (by positivity : 0 < ((m + 1 : ℕ) : ℝ≥0)).ne']

/-- Rounding a nonnegative real up to the grid of mesh `1 / (m + 1)` gives a grid point
at or after the original time. -/
theorem le_ceilGrid (m : ℕ) (t : ℝ≥0) : t ≤ ceilGrid m t := by
  rw [ceilGrid_def, le_div_iff₀' (by positivity)]
  exact Nat.le_ceil _

/-- Rounding up to the grid lands at or below `w` exactly when `u` is at most `w` rounded
down to the grid. -/
theorem ceilGrid_le_iff (m : ℕ) {u w : ℝ≥0} :
    ceilGrid m u ≤ w ↔ u ≤ (⌊((m + 1 : ℕ) : ℝ≥0) * w⌋₊ : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0) := by
  rw [le_div_iff₀' (by positivity), ← Nat.ceil_le, Nat.le_floor_iff (by positivity),
    ← mul_ceilGrid, mul_le_mul_iff_right₀ (by positivity)]

/-- Rounding a time up to the grid of mesh `1 / (m + 1)` is at most `m + 1` when the
original time is. -/
theorem ceilGrid_le_of_le {m : ℕ} {t : ℝ≥0} (ht : t ≤ ((m + 1 : ℕ) : ℝ≥0)) :
    ceilGrid m t ≤ ((m + 1 : ℕ) : ℝ≥0) := by
  rw [ceilGrid_def, div_le_iff₀' (by positivity)]
  calc
    _ ≤ (((m + 1) ^ 2 : ℕ) : ℝ≥0) := by
      exact_mod_cast Nat.ceil_le.2 (by
        rw [pow_two, Nat.cast_mul]
        gcongr)
    _ = ((m + 1 : ℕ) : ℝ≥0) * ((m + 1 : ℕ) : ℝ≥0) := by rw [Nat.cast_pow, pow_two]

/-- The floor-grid index is below `(m + 1)²` exactly when the time is below `m + 1`. -/
theorem natFloor_mul_lt_sq_iff (m : ℕ) (t : ℝ≥0) :
    ⌊((m + 1 : ℕ) : ℝ≥0) * t⌋₊ < (m + 1) ^ 2 ↔
      t < ((m + 1 : ℕ) : ℝ≥0) := by
  rw [Nat.floor_lt (by positivity), Nat.cast_pow, pow_two,
    mul_lt_mul_iff_right₀ (by positivity)]

/-- For `t : ℝ≥0`, rounding `t` up to the grid of mesh `1 / (m + 1)`,
`⌈(m + 1) t⌉₊ / (m + 1)`, tends to `t` as `m → ∞`. This is the `ℝ≥0` counterpart, along the grid
sizes `m + 1`, of Mathlib's `tendsto_nat_ceil_mul_div_atTop`, which is stated for fields. -/
theorem tendsto_ceilGrid_atTop (t : ℝ≥0) :
    Tendsto (fun m : ℕ ↦ ceilGrid m t) atTop (𝓝 t) := by
  -- `ℝ≥0` is `Nonneg ℝ` and `NNReal.toReal` is `Nonneg.val`, so `Nonneg.nat_ceil_coe` applies.
  have ceil_cast (a : ℝ≥0) : ⌈(a : ℝ)⌉₊ = ⌈a⌉₊ := Nonneg.nat_ceil_coe a
  -- Pass through `ℝ`: Mathlib's `tendsto_nat_ceil_mul_div_atTop` requires a field.
  apply NNReal.tendsto_coe.1
  simp only [ceilGrid_def, NNReal.coe_div, NNReal.coe_natCast, ← ceil_cast]
  have h := (tendsto_nat_ceil_mul_div_atTop (R := ℝ) (a := (t : ℝ)) t.coe_nonneg).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  push_cast
  simp only [Function.comp_def] at h
  apply h.congr'
  filter_upwards with m
  rw [Nat.cast_add, Nat.cast_one, mul_comm (t : ℝ) ((m : ℝ) + 1)]

/-- On every finite set `I`, rounding times up to the grid of mesh `1 / (m + 1)` is eventually
strictly increasing, allowing time changes to be interpolated through grid points. -/
theorem _root_.Finset.eventually_strictMonoOn_ceilGrid (I : Finset ℝ≥0) :
    ∀ᶠ m : ℕ in atTop, StrictMonoOn (ceilGrid m) I := by
  filter_upwards [(eventually_all_finset I).2 fun a _ ↦ (eventually_all_finset I).2 fun b _ ↦
    Filter.eventually_imp_distrib_left.2 fun hab ↦
      (tendsto_ceilGrid_atTop a).eventually_lt
        (tendsto_ceilGrid_atTop b) hab] with m hm
  exact fun a ha b hb hab ↦ hm a ha b hb hab

end NNReal
