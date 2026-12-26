/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Order.Interval.Set.Subdivision
import TauCeti.Topology.Instances.NNReal
import TauCeti.Topology.MetricSpace.Pseudo.Constructions

/-!
# Finite grids in nonnegative real intervals

Every compact nonnegative real interval admits a monotone grid with prescribed positive
cell count and mesh at most the interval length divided by that count. These grids allow
pathwise variation estimates to be applied on intervals with arbitrary endpoints.

Rounding times up to the grid of mesh `1 / (m + 1)` with `NNReal.ceilGrid` gives maps that
lie above their argument, are zero at zero and compare with rounding down by
`NNReal.ceilGrid_le_iff`. They are at most `m + 1` when their argument is and converge pointwise
to the identity.
The floor-grid index is below `(m + 1)²` exactly before the same horizon.

The distance between consecutive grid points `(i + 1) / n` and `i / n` is `1 / n`
(`NNReal.dist_add_one_div_div`).

For every `t ∈ (0, 1]`, there is a sequence of grid indices that are eventually below `n`, such
that `i n / n` approaches `t` from below and `(i n + 1) / n` approaches `t` from above, with `t`
eventually between them (`NNReal.exists_tendsto_grid_div`).

On a nondecreasing grid, a bound on the cell lengths bounds the distances between consecutive
points (`NNReal.dist_succ_le_of_monotoneOn`). Refining a grid by the midpoints of its cells with
`NNReal.midpointRefinement` keeps it nondecreasing and halves the bound on its cell lengths.

The increments of a function continuous on `[0, 1]` over the grid of points `i / n` are uniformly
small for large `n` (`ContinuousOn.eventually_forall_dist_div_lt`).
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

/-- The distance between consecutive grid points `(i + 1) / n` and `i / n` is `1 / n`. -/
theorem dist_add_one_div_div (i n : ℕ) :
    dist ((i + 1 : ℝ≥0) / n) (i / n) = (n : ℝ)⁻¹ := by
  rw [NNReal.dist_eq]
  have h : ((i : ℝ) + 1) / (n : ℝ) - (i : ℝ) / (n : ℝ) = (n : ℝ)⁻¹ := by
    rw [← _root_.sub_div, add_sub_cancel_left, one_div]
  push_cast
  rw [h, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]

/-- For a time `t ∈ (0, 1]` there is a sequence of grid indices, eventually below `n`, whose grid
points `i n / n` approach `t` from below and `(i n + 1) / n` approach `t` from above. -/
theorem exists_tendsto_grid_div {t : ℝ≥0} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ i : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, i n < n) ∧
      Tendsto (fun n ↦ (i n : ℝ≥0) / (n : ℝ≥0)) atTop (𝓝[<] t) ∧
      Tendsto (fun n ↦ ((i n : ℝ≥0) + 1) / (n : ℝ≥0)) atTop (𝓝[≥] t) := by
  have hcell : ∀ n : ℕ, 1 ≤ n →
      ∃ j < n, t ∈ Ioc ((j : ℝ≥0) / (n : ℝ≥0)) (((j + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0)) := by
    intro n hn
    have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hτ0 : (((0 : ℕ) : ℝ≥0) / (n : ℝ≥0)) = 0 := by simp
    have hτn : (((n : ℕ) : ℝ≥0) / (n : ℝ≥0)) = 1 := div_self hn0
    have ht : t ∈ Ioc (((0 : ℕ) : ℝ≥0) / (n : ℝ≥0)) (((n : ℕ) : ℝ≥0) / (n : ℝ≥0)) := by
      simpa only [hτ0, hτn] using (show t ∈ Ioc (0 : ℝ≥0) 1 from ⟨ht0, ht1⟩)
    simpa using TauCeti.exists_lt_mem_Ioc_of_mem_Ioc
      (τ := fun j ↦ (j : ℝ≥0) / (n : ℝ≥0)) ht
  choose! i hi using hcell
  have hmem : ∀ᶠ n : ℕ in atTop,
      t ∈ Ioc ((i n : ℝ≥0) / (n : ℝ≥0)) (((i n : ℝ≥0) + 1) / (n : ℝ≥0)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hupper : ((i n : ℝ≥0) + 1) / (n : ℝ≥0) =
        (((i n + 1 : ℕ) : ℝ≥0)) / (n : ℝ≥0) := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [hupper]
    exact (hi n hn).2
  have hdist_both : ∀ᶠ n : ℕ in atTop,
      dist ((i n : ℝ≥0) / (n : ℝ≥0)) t ≤ (n : ℝ)⁻¹ ∧
      dist (((i n : ℝ≥0) + 1) / (n : ℝ≥0)) t ≤ (n : ℝ)⁻¹ := by
    filter_upwards [hmem] with n hmem_n
    have hmesh : dist ((i n : ℝ≥0) / (n : ℝ≥0)) (((i n : ℝ≥0) + 1) / (n : ℝ≥0)) =
        (n : ℝ)⁻¹ := (dist_comm _ _).trans (NNReal.dist_add_one_div_div (i n) n)
    have ht_uIcc : t ∈ Set.uIcc ((i n : ℝ≥0) / (n : ℝ≥0)) (((i n : ℝ≥0) + 1) / (n : ℝ≥0)) :=
      Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self hmem_n)
    exact ⟨(NNReal.dist_le_of_mem_uIcc Set.left_mem_uIcc ht_uIcc).trans_eq hmesh,
      (NNReal.dist_le_of_mem_uIcc Set.right_mem_uIcc ht_uIcc).trans_eq hmesh⟩
  have ha_tendsto : Tendsto (fun n ↦ (i n : ℝ≥0) / (n : ℝ≥0)) atTop (𝓝 t) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      (hdist_both.mono fun _ h ↦ h.1) (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hb_tendsto : Tendsto (fun n ↦ ((i n : ℝ≥0) + 1) / (n : ℝ≥0)) atTop (𝓝 t) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      (hdist_both.mono fun _ h ↦ h.2) (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨i, eventually_atTop.2 ⟨1, fun n hn ↦ (hi n hn).1⟩,
    tendsto_nhdsWithin_iff.2 ⟨ha_tendsto, hmem.mono fun _ h ↦ h.1⟩,
    tendsto_nhdsWithin_iff.2 ⟨hb_tendsto, hmem.mono fun _ h ↦ h.2⟩⟩

/-- On a nondecreasing grid, a bound on the cell lengths bounds the distances between consecutive
grid points. -/
theorem dist_succ_le_of_monotoneOn {t : ℕ → ℝ≥0} {n : ℕ} {δ : ℝ}
    (ht : MonotoneOn t (Iic n)) (hmesh : ∀ i < n, (t (i + 1) : ℝ) - t i ≤ δ) {i : ℕ}
    (hi : i < n) : dist (t (i + 1)) (t i) ≤ δ :=
  (dist_comm _ _).trans_le ((NNReal.dist_eq_sub_of_le
    (ht (mem_Iic.2 hi.le) (mem_Iic.2 hi) (Nat.le_succ i))).trans_le (hmesh i hi))

/-- The refinement of a grid `t` by the midpoints of its cells: it lists the grid points and the
midpoints alternately, with `t i` at index `2 * i` and `(t i + t (i + 1)) / 2` at index
`2 * i + 1`. -/
noncomputable def midpointRefinement (t : ℕ → ℝ≥0) (j : ℕ) : ℝ≥0 :=
  (t (j / 2) + t ((j + 1) / 2)) / 2

/-- The even points of the midpoint refinement are the points of the original grid. -/
@[simp] theorem midpointRefinement_two_mul (t : ℕ → ℝ≥0) (i : ℕ) :
    midpointRefinement t (2 * i) = t i := by
  simp only [midpointRefinement, show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega,
    ← two_mul]
  exact mul_div_cancel_left₀ _ two_ne_zero

/-- The odd points of the midpoint refinement are the midpoints of the cells of the original
grid. -/
@[simp] theorem midpointRefinement_two_mul_add_one (t : ℕ → ℝ≥0) (i : ℕ) :
    midpointRefinement t (2 * i + 1) = (t i + t (i + 1)) / 2 := by
  simp only [midpointRefinement, show (2 * i + 1) / 2 = i by omega,
    show (2 * i + 1 + 1) / 2 = i + 1 by omega]

/-- The midpoint refinement starts at the start point of the original grid. -/
@[simp] theorem midpointRefinement_zero (t : ℕ → ℝ≥0) : midpointRefinement t 0 = t 0 := by
  simpa using midpointRefinement_two_mul t 0

/-- The midpoint refinement of a grid nondecreasing up to index `n` is nondecreasing up to index
`2 * n`. -/
theorem monotoneOn_midpointRefinement {t : ℕ → ℝ≥0} {n : ℕ}
    (ht : MonotoneOn t (Iic n)) : MonotoneOn (midpointRefinement t) (Iic (2 * n)) :=
  fun j hj j' hj' hjj' ↦ by
    simp only [mem_Iic] at hj hj'
    exact div_le_div_of_nonneg_right (add_le_add
      (ht (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega))
      (ht (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega))) zero_le_two

/-- If the first `n` cells of a grid have length at most `δ`, then the first `2 * n` cells of its
midpoint refinement have length at most `δ / 2`. -/
theorem midpointRefinement_succ_sub_le {t : ℕ → ℝ≥0} {n : ℕ} {δ : ℝ}
    (hmesh : ∀ i < n, (t (i + 1) : ℝ) - t i ≤ δ) {j : ℕ} (hj : j < 2 * n) :
    (midpointRefinement t (j + 1) : ℝ) - midpointRefinement t j ≤ δ / 2 := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
  · have := hmesh i (by omega)
    rw [midpointRefinement_two_mul_add_one, midpointRefinement_two_mul]
    push_cast
    linarith
  · have := hmesh i (by omega)
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, midpointRefinement_two_mul,
      midpointRefinement_two_mul_add_one]
    push_cast
    linarith

end NNReal

open scoped NNReal in
/-- If `f` is continuous on `[0, 1]`, then for every `ε > 0` its increments over the `n` intervals
`[i / n, (i + 1) / n]`, `i < n`, are all smaller than `ε` once `n` is large. -/
theorem ContinuousOn.eventually_forall_dist_div_lt {E : Type*} [PseudoMetricSpace E]
    {f : ℝ≥0 → E} (hf : ContinuousOn f (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i < n, dist (f ((i + 1) / n)) (f (i / n)) < ε := by
  -- `f` is uniformly continuous on `[0, 1]`, and the mesh `1 / n` tends to `0`.
  obtain ⟨δ, hδ, hosc⟩ :=
    Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hf) ε hε
  filter_upwards [(tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hδ] with n hn i hi
  have hi' : (i + 1 : ℝ≥0) ≤ n := by exact_mod_cast hi
  have hdist : dist ((i + 1 : ℝ≥0) / n) (i / n) = (n : ℝ)⁻¹ :=
    NNReal.dist_add_one_div_div i n
  exact hosc _ ⟨zero_le, div_le_one_of_le₀ hi' zero_le⟩ _
    ⟨zero_le, div_le_one_of_le₀ (le_self_add.trans hi') zero_le⟩ (hdist.trans_lt hn)
