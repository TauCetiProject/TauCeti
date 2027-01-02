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
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.Topology.MetricSpace.Pseudo.Constructions
import TauCeti.Topology.Order.GridCell

/-!
# Finite grids in nonnegative real intervals

The uniform grid of `[a, b]` with `n` cells has the points `a + i (b - a) / n`
(`NNReal.uniformGrid`). It is monotone, runs from `a` to `b`, and its cells have length
`(b - a) / n`. In particular every compact nonnegative real interval admits a monotone grid with
prescribed positive cell count and mesh at most the interval length divided by that count
(`NNReal.exists_monotone_grid`). Hence there is a sequence of such grids, the `k`-th with `k + 1`
cells, whose mesh tends to zero (`NNReal.exists_seq_monotone_grid`). These grids allow pathwise
variation estimates to be applied on intervals with arbitrary endpoints.

Rounding times up to the grid of mesh `1 / (m + 1)` with `NNReal.ceilGrid` gives maps that
lie above their argument, are zero at zero and compare with rounding down by
`NNReal.ceilGrid_le_iff`. They are at most `m + 1` when their argument is and converge pointwise
to the identity.
The floor-grid index is below `(m + 1)²` exactly before the same horizon.

The distance between consecutive grid points `(i + 1) / n` and `i / n` is `1 / n`
(`NNReal.dist_add_one_div_div`).

The uniform grids `i / n`, `i ≤ N * n`, of `[0, N]` are fine
(`NNReal.eventually_exists_le_div_mem`): this is the fineness hypothesis `hfine` of
`TauCeti.exists_forall_eventually_mem_Ioc` and its companions in `TauCeti.Topology.Order.GridCell`
instantiated at uniform grids.

For every `t ∈ (0, N]`, there is a sequence of grid indices that are eventually below `N * n`,
such that `i n / n` approaches `t` from below and `(i n + 1) / n` approaches `t` from above, with
`t` eventually between them (`NNReal.exists_tendsto_grid_div`).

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

/-- The point `a + i (b - a) / n` of the uniform grid of `[a, b]` with `n` cells. -/
noncomputable def uniformGrid (a b : ℝ≥0) (n i : ℕ) : ℝ≥0 := a + i * ((b - a) / n)

/-- The defining formula for `uniformGrid`. -/
theorem uniformGrid_def (a b : ℝ≥0) (n i : ℕ) :
    uniformGrid a b n i = a + i * ((b - a) / n) := uniformGrid.eq_1 a b n i

/-- The uniform grid of `[a, b]` starts at `a`. -/
@[simp] theorem uniformGrid_zero (a b : ℝ≥0) (n : ℕ) : uniformGrid a b n 0 = a := by
  simp [uniformGrid_def]

/-- The uniform grid of `[a, b]` with `n` cells ends at `b`. -/
@[simp] theorem uniformGrid_self {a b : ℝ≥0} (hab : a ≤ b) {n : ℕ} (hn : n ≠ 0) :
    uniformGrid a b n n = b := by
  rw [uniformGrid_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn), add_tsub_cancel_of_le hab]

/-- Consecutive points of the uniform grid of `[a, b]` with `n` cells differ by `(b - a) / n`. -/
theorem uniformGrid_succ (a b : ℝ≥0) (n i : ℕ) :
    uniformGrid a b n (i + 1) = uniformGrid a b n i + (b - a) / n := by
  rw [uniformGrid_def, uniformGrid_def, Nat.cast_succ, add_mul, one_mul, add_assoc]

/-- The points of a uniform grid are nondecreasing. -/
theorem monotone_uniformGrid (a b : ℝ≥0) (n : ℕ) : Monotone (uniformGrid a b n) :=
  monotone_nat_of_le_succ fun i ↦ by rw [uniformGrid_succ]; exact le_self_add

/-- Consecutive points of the uniform grid of `[a, b]` with `n` cells are at distance
`(b - a) / n`. -/
theorem dist_uniformGrid_succ (a b : ℝ≥0) (n i : ℕ) :
    dist (uniformGrid a b n (i + 1)) (uniformGrid a b n i) = ((b - a : ℝ≥0) : ℝ) / n := by
  rw [NNReal.dist_eq, uniformGrid_succ, NNReal.coe_add, add_sub_cancel_left, NNReal.abs_eq,
    NNReal.coe_div, NNReal.coe_natCast]

/-- A compact nonnegative real interval has a monotone grid with `n` cells, the prescribed
endpoints, and mesh at most its length divided by `n`. Degenerate intervals are allowed. -/
theorem exists_monotone_grid (S T : ℝ≥0) (hST : S ≤ T) (n : ℕ) (hn : 0 < n) :
    ∃ u : ℕ → ℝ≥0, Monotone u ∧ u 0 = S ∧ u n = T ∧
      ∀ i, dist (u (i + 1)) (u i) ≤ ((T - S : ℝ≥0) : ℝ) / n :=
  ⟨uniformGrid S T n, monotone_uniformGrid S T n, uniformGrid_zero S T n,
    uniformGrid_self hST hn.ne', fun i ↦ (dist_uniformGrid_succ S T n i).le⟩

/-- A compact nonnegative real interval has a sequence of monotone grids with the prescribed
endpoints, the `k`-th with `k + 1` cells, whose mesh tends to zero. -/
theorem exists_seq_monotone_grid {S T : ℝ≥0} (hST : S ≤ T) :
    ∃ (u : ℕ → ℕ → ℝ≥0) (δ : ℕ → ℝ), (∀ k, Monotone (u k)) ∧ (∀ k, u k 0 = S) ∧
      (∀ k, u k (k + 1) = T) ∧ (∀ k i, (u k (i + 1) : ℝ) - u k i ≤ δ k) ∧
      Tendsto δ atTop (𝓝 0) := by
  refine ⟨fun k ↦ uniformGrid S T (k + 1), fun k ↦ ((T - S : ℝ≥0) : ℝ) / (k + 1 : ℕ),
    fun k ↦ monotone_uniformGrid S T _, fun k ↦ uniformGrid_zero S T _,
    fun k ↦ uniformGrid_self hST k.succ_ne_zero, fun k i ↦ ?_,
    (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)⟩
  refine (le_abs_self _).trans_eq ?_
  rw [← NNReal.dist_eq, dist_uniformGrid_succ]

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
@[simp]
theorem dist_add_one_div_div (i n : ℕ) :
    dist ((i + 1 : ℝ≥0) / n) (i / n) = (n : ℝ)⁻¹ := by
  rw [NNReal.dist_eq]
  have h : ((i : ℝ) + 1) / (n : ℝ) - (i : ℝ) / (n : ℝ) = (n : ℝ)⁻¹ := by
    rw [← _root_.sub_div, add_sub_cancel_left, one_div]
  push_cast
  rw [h, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]

/-- The uniform grids `i / n`, `i ≤ N * n`, of `[0, N]` become fine as `n → ∞`: every right
neighbourhood within `[0, N]` of a point `s` eventually contains a grid point at or after `s`.
This supplies the fineness hypothesis `hfine` of `TauCeti.exists_forall_eventually_mem_Ioc` and
its companions in `TauCeti.Topology.Order.GridCell` for the uniform grids, with `u n i = i / n`,
`N n = N * n` and `J = Icc 0 N`. -/
theorem eventually_exists_le_div_mem (N : ℕ) :
    ∀ s ∈ Icc (0 : ℝ≥0) (N : ℝ≥0), ∀ U ∈ 𝓝[Icc (0 : ℝ≥0) (N : ℝ≥0) ∩ Ici s] s,
      ∀ᶠ n : ℕ in atTop,
        ∃ i ≤ N * n, s ≤ (i : ℝ≥0) / (n : ℝ≥0) ∧ (i : ℝ≥0) / (n : ℝ≥0) ∈ U := by
  intro s hs U hU
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
  -- At the shifted index `m + 1`, the least grid point at or after `s` is `ceilGrid m s`.
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  filter_upwards [(tendsto_ceilGrid_atTop s).eventually hV] with m hm
  have hbound : ⌈((m + 1 : ℕ) : ℝ≥0) * s⌉₊ ≤ N * (m + 1) := by
    refine Nat.ceil_le.2 ?_
    rw [Nat.cast_mul, mul_comm]
    gcongr
    exact hs.2
  have hle : ceilGrid m s ≤ N := by
    rw [ceilGrid_def]
    exact NNReal.div_le_of_le_mul (by exact_mod_cast hbound)
  refine ⟨_, hbound, ?_⟩
  rw [← ceilGrid_def]
  exact ⟨le_ceilGrid m s, hVU ⟨hm, ⟨zero_le, hle⟩, le_ceilGrid m s⟩⟩

/-- For a time `t ∈ (0, N]` there is a sequence of grid indices, eventually below `N * n`, whose
grid points `i n / n` approach `t` from below and `(i n + 1) / n` approach `t` from above. -/
theorem exists_tendsto_grid_div {t : ℝ≥0} (ht0 : 0 < t) {N : ℕ} (htN : t ≤ N) :
    ∃ i : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, i n < N * n) ∧
      Tendsto (fun n ↦ (i n : ℝ≥0) / (n : ℝ≥0)) atTop (𝓝[<] t) ∧
      Tendsto (fun n ↦ ((i n : ℝ≥0) + 1) / (n : ℝ≥0)) atTop (𝓝[≥] t) := by
  let u : ℕ → ℕ → ℝ≥0 := fun n i ↦ (i : ℝ≥0) / (n : ℝ≥0)
  let M : ℕ → ℕ := fun n ↦ N * n
  have hu : ∀ n, MonotoneOn (u n) (Iic (M n)) := by
    intro n i _ j _ hij
    exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg n)
  have huJ : ∀ n, ∀ i ≤ M n, u n i ∈ Icc (0 : ℝ≥0) (N : ℝ≥0) := by
    intro n i hi
    exact ⟨by positivity, NNReal.div_le_of_le_mul (by exact_mod_cast hi)⟩
  have hfine := eventually_exists_le_div_mem N
  obtain ⟨j, hj⟩ := TauCeti.exists_forall_eventually_mem_Ioc
    (J := Icc (0 : ℝ≥0) (N : ℝ≥0)) (S := {t}) (r := 0) (u := u) (N := M)
    (show (0 : ℝ≥0) ∈ Icc (0 : ℝ≥0) (N : ℝ≥0) from ⟨le_rfl, zero_le⟩)
    (fun s hs ↦ by
      rw [mem_singleton_iff.1 hs]
      exact ⟨⟨ht0.le, htN⟩, ht0⟩)
    hu hfine
  let i : ℕ → ℕ := fun n ↦ j ⟨t, rfl⟩ n
  have hji : ∀ᶠ n : ℕ in atTop, i n < M n ∧ t ∈ Ioc (u n (i n)) (u n (i n + 1)) := by
    simpa only [i] using hj ⟨t, rfl⟩
  have hleft : Tendsto (fun n : ℕ ↦ (i n : ℝ≥0) / (n : ℝ≥0)) atTop (𝓝[<] t) := by
    have h := TauCeti.tendsto_map_coe_Iio_atTop_of_mem_Ioc
      (J := Icc (0 : ℝ≥0) (N : ℝ≥0)) (r := 0) (u := u) (N := M)
      (show (0 : ℝ≥0) ∈ Icc (0 : ℝ≥0) (N : ℝ≥0) from ⟨le_rfl, zero_le⟩)
      hu (fun _ hc _ _ hcd ↦ TauCeti.eventually_exists_mem_Ico hfine hc hcd)
      ⟨⟨ht0.le, htN⟩, ht0⟩ hji
    rw [map_coe_Iio_atTop t] at h
    simpa only [u] using h
  have hright : Tendsto (fun n : ℕ ↦ ((i n : ℝ≥0) + 1) / (n : ℝ≥0)) atTop (𝓝[≥] t) := by
    have h := TauCeti.tendsto_nhdsWithin_inter_Ici_of_mem_Ioc
      (J := Icc (0 : ℝ≥0) (N : ℝ≥0)) (u := u) (N := M)
      hu huJ hfine (show t ∈ Icc (0 : ℝ≥0) (N : ℝ≥0) from ⟨ht0.le, htN⟩) hji
    have h' := h.mono_right (nhdsWithin_mono t inter_subset_right)
    simpa only [u, Nat.cast_add, Nat.cast_one] using h'
  exact ⟨i, hji.mono fun n hn ↦ by simpa [M] using hn.1, hleft, hright⟩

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
