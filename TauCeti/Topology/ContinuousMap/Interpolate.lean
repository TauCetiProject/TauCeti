/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.UnitInterval
public import TauCeti.Analysis.Convex.Sequence.Interpolation
public import TauCeti.Analysis.SpecialFunctions.Hat
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Topology.UnitInterval

/-!
# Linear interpolation on the unit interval

For `n : ℕ` and `f : ℕ → ℝ`, `TauCeti.interpolate n f` is the continuous path on `[0, 1]` that
is affine on each interval `[k / n, (k + 1) / n]` and takes the value `f k` at `k / n`, for
`k ≤ n`. It is the sum of the values `f k` weighted by the hat functions `max 0 (1 - |n s - k|)`.

## Main results

* `TauCeti.interpolate_apply_of_mem_Icc`: the affine formula on each grid interval.
* `TauCeti.interpolate_apply_of_mul_eq`: the interpolation takes the value `f k` at the grid
  point `k / n`.
* `TauCeti.interpolate_apply_congr`: the value at `s` depends only on the `f k` with `k ≤ ⌈n s⌉`.
* `TauCeti.abs_interpolate_apply_sub_ceil_le`: the interpolation at `s` is within one increment of
  the value at the first grid point from `s` on.
* `TauCeti.le_interpolate_apply`: a lower bound for `f j, …, f k` bounds the interpolation from
  below between `j / n` and `k / n`.
* `TauCeti.abs_interpolate_apply_sub_eq`: the distance between the interpolation and the step
  function `s ↦ f ⌊n s⌋`.
* `TauCeti.abs_interpolate_apply_sub_le`: the interpolation is within the largest increment
  `|f (j + 1) - f j|` of the step function `s ↦ f ⌊n s⌋`.
* `TauCeti.dist_projIcc_div_lt_of_hatFunction_ne_zero`: a grid point whose hat function does not
  vanish at `t` is at distance less than `1 / n` from `t`.
* `TauCeti.tendsto_interpolate`: the interpolations of a continuous path at the points `k / n`
  converge to it uniformly.
* `TauCeti.interpolate_apply_eq_linearInterpolate`: the interpolation at speed `n` is the
  interpolation `TauCeti.linearInterpolate` of the sequence on the real line, at the time `n s`.
* `TauCeti.interpolate_congr`, `TauCeti.interpolate_mono`: the interpolation depends only on
  `f 0, …, f n`, and is monotone in these values.
-/

public section

noncomputable section

open Filter Set unitInterval
open scoped Topology

namespace TauCeti

/-- The linear interpolation on `[0, 1]` of `f 0, …, f n`, run at speed `n`. -/
def interpolate (n : ℕ) (f : ℕ → ℝ) : C(I, ℝ) where
  toFun s := ∑ k ∈ Finset.range (n + 1), f k * max 0 (1 - |(n : ℝ) * s - k|)
  continuous_toFun := continuous_finsetSum _ fun _ _ ↦ by fun_prop

/-- The values of the interpolation. -/
theorem interpolate_apply (n : ℕ) (f : ℕ → ℝ) (s : I) :
    interpolate n f s = ∑ k ∈ Finset.range (n + 1), f k * hatFunction ((n : ℝ) * s - k) := by
  simp only [hatFunction_def]
  rfl

/-- The interpolation takes the value `f k` at the grid point `s = k / n`, stated as
`n * s = k` (for `n = 0`, at every `s`, with `k = 0`). -/
theorem interpolate_apply_of_mul_eq {n k : ℕ} (f : ℕ → ℝ) {s : I} (hs : (n : ℝ) * s = k) :
    interpolate n f s = f k := by
  have hk : k ≤ n := by
    have : (k : ℝ) ≤ n := hs ▸ mul_le_of_le_one_right n.cast_nonneg (le_one s)
    exact_mod_cast this
  -- The weights are the hat functions `hatFunction (k - j)`.
  simp only [interpolate_apply, hs]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have h := hatFunction_intCast_eq_zero (z := (k : ℤ) - j)
      (sub_ne_zero.2 (by exact_mod_cast Ne.symm hjk))
    push_cast at h
    simp [h]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) h

/-- On each grid interval the interpolation is affine between its endpoint values: if
`k ≤ n s ≤ k + 1`, its value at `s` is `f k + (n s - k) (f (k + 1) - f k)`. The case `k = n`, where
`n s = n`, is the value `f n` at the last grid point. -/
theorem interpolate_apply_of_mem_Icc {n k : ℕ} (f : ℕ → ℝ) {s : I}
    (hs : (n : ℝ) * s ∈ Set.Icc (k : ℝ) (k + 1)) :
    interpolate n f s = f k + ((n : ℝ) * s - k) * (f (k + 1) - f k) := by
  have hn : (n : ℝ) * s ≤ n := mul_le_of_le_one_right n.cast_nonneg (le_one s)
  have hkn : k ≤ n := by exact_mod_cast hs.1.trans hn
  obtain rfl | hk := hkn.eq_or_lt
  · -- here `s` is at the last grid point
    have h := hn.antisymm hs.1
    rw [interpolate_apply_of_mul_eq f h, h, sub_self, zero_mul, add_zero]
  have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    exact Finset.mem_range.mpr (by omega)
  rw [interpolate_apply, ← Finset.sum_subset hsub]
  · have h0 := sub_nonneg.mpr hs.1
    have h1 : (n : ℝ) * s - k ≤ 1 := sub_le_iff_le_add'.mpr hs.2
    have hk : hatFunction ((n : ℝ) * s - k) = 1 - ((n : ℝ) * s - k) :=
      hatFunction_of_mem_Icc h0 h1
    have hk1 : hatFunction ((n : ℝ) * s - (k + 1)) = (n : ℝ) * s - k := by
      simpa only [sub_sub] using hatFunction_sub_one h0 h1
    rw [Finset.sum_pair (by omega : k ≠ k + 1)]
    push_cast
    rw [hk, hk1]
    ring
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have h := hatFunction_sub_intCast_eq_zero (m := k) (k := j) (u := (n : ℝ) * s)
      (by exact_mod_cast hs.1) (by exact_mod_cast hs.2)
      (by exact_mod_cast hj.1) (by exact_mod_cast hj.2)
    push_cast at h
    simp [h]

/-- The value of the interpolation at `s` depends only on the values `f k` at the grid points
`k ≤ ⌈n s⌉`. -/
theorem interpolate_apply_congr {n : ℕ} {f g : ℕ → ℝ} {s : I}
    (h : ∀ k ≤ ⌈(n : ℝ) * s⌉₊, f k = g k) : interpolate n f s = interpolate n g s := by
  have hmem := Ico_subset_Icc_self (natCast_mul_mem_Ico_floor n s)
  have hle : ⌊(n : ℝ) * s⌋₊ ≤ ⌈(n : ℝ) * s⌉₊ := Nat.floor_le_ceil _
  rcases hmem.1.eq_or_lt with heq | hlt
  · rw [interpolate_apply_of_mul_eq f heq.symm, interpolate_apply_of_mul_eq g heq.symm, h _ hle]
  · rw [interpolate_apply_of_mem_Icc f hmem, interpolate_apply_of_mem_Icc g hmem, h _ hle,
      h _ (Nat.lt_ceil.2 hlt)]

/-- The interpolation at `s` differs from the value `f ⌈n s⌉` at the first grid point from `s` on by
at most the increment of `f` between `⌊n s⌋` and `⌈n s⌉`. At a grid point both sides are `0`. -/
theorem abs_interpolate_apply_sub_ceil_le (n : ℕ) (f : ℕ → ℝ) (s : I) :
    |interpolate n f s - f ⌈(n : ℝ) * s⌉₊| ≤ |f ⌈(n : ℝ) * s⌉₊ - f ⌊(n : ℝ) * s⌋₊| := by
  obtain ⟨hl, hj⟩ := natCast_mul_mem_Ico_floor n s
  set j := ⌊(n : ℝ) * s⌋₊
  rcases hl.eq_or_lt with heq | hlt
  · have hceil : ⌈(n : ℝ) * s⌉₊ = j := by rw [← heq, Nat.ceil_natCast]
    simp [interpolate_apply_of_mul_eq f heq.symm, hceil]
  · have hceil : ⌈(n : ℝ) * s⌉₊ = j + 1 :=
      (Nat.ceil_le_floor_add_one _).antisymm (Nat.lt_ceil.2 hlt)
    have hrw : f j + ((n : ℝ) * s - j) * (f (j + 1) - f j) - f (j + 1) =
        (n * s - j - 1) * (f (j + 1) - f j) := by ring
    rw [hceil, interpolate_apply_of_mem_Icc f ⟨hlt.le, hj.le⟩, hrw, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;> linarith

/-- For `k ≤ n` the grid point `k / n`, projected to `[0, 1]`, is the time `s` with `n * s = k`, as
in `interpolate_apply_of_mul_eq` (for `n = 0`, where `k = 0`, it is `0`). -/
theorem natCast_mul_projIcc_div {n k : ℕ} (hk : k ≤ n) :
    (n : ℝ) * (projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / n) : I) = k := by
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  rw [projIcc_of_mem _ ⟨by positivity, div_le_one_of_le₀ hkn n.cast_nonneg⟩]
  exact mul_div_cancel_of_imp' fun hn ↦ by
    obtain rfl : n = 0 := by exact_mod_cast hn
    simpa using hk

/-- A lower bound for the values `f j, …, f k` is a lower bound for the interpolation between the
grid points `j / n` and `k / n`. -/
theorem le_interpolate_apply {n j k : ℕ} {f : ℕ → ℝ} {c : ℝ} (h : ∀ i ∈ Set.Icc j k, c ≤ f i)
    {s : I} (hj : (j : ℝ) ≤ n * s) (hk : (n : ℝ) * s ≤ k) : c ≤ interpolate n f s := by
  obtain ⟨hl, hl'⟩ := natCast_mul_mem_Ico_floor n s
  have hjl : j ≤ ⌊(n : ℝ) * s⌋₊ := Nat.le_floor hj
  have hlk : ⌊(n : ℝ) * s⌋₊ ≤ k := Nat.floor_le_of_le hk
  have hfl := h _ ⟨hjl, hlk⟩
  rcases hlk.eq_or_lt with hlk | hlk
  · rwa [interpolate_apply_of_mul_eq f (hk.antisymm (hlk ▸ hl)), ← hlk]
  · rw [interpolate_apply_of_mem_Icc f ⟨hl, hl'.le⟩]
    -- the value is an average of two consecutive terms of `f`
    nlinarith [h _ ⟨hjl.trans (Nat.le_succ _), hlk⟩]

/-- The interpolation at `s` differs from the term `f ⌊n s⌋` at the last grid point up to `s` by the
fraction `n s - ⌊n s⌋` of the next increment `|f (⌊n s⌋ + 1) - f ⌊n s⌋|`. -/
theorem abs_interpolate_apply_sub_eq (n : ℕ) (f : ℕ → ℝ) (s : I) :
    |interpolate n f s - f ⌊(n : ℝ) * s⌋₊| =
      (n * s - ⌊(n : ℝ) * s⌋₊) * |f (⌊(n : ℝ) * s⌋₊ + 1) - f ⌊(n : ℝ) * s⌋₊| := by
  have hl := Nat.floor_le (mul_nonneg n.cast_nonneg s.property.1)
  rw [interpolate_apply_of_mem_Icc f ⟨hl, (Nat.lt_floor_add_one _).le⟩, add_sub_cancel_left,
    abs_mul, abs_of_nonneg (sub_nonneg.2 hl)]

/-- If consecutive terms of `f 0, …, f n` differ by at most `M`, where `M ≥ 0`, the interpolation at
`s` differs by at most `M` from the term `f ⌊n s⌋` at the last grid point up to `s`. -/
theorem abs_interpolate_apply_sub_le {n : ℕ} {f : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ j < n, |f (j + 1) - f j| ≤ M) (s : I) :
    |interpolate n f s - f ⌊(n : ℝ) * s⌋₊| ≤ M := by
  have hl := Nat.floor_le (mul_nonneg n.cast_nonneg s.property.1)
  have hsn : (n : ℝ) * s ≤ n := mul_le_of_le_one_right n.cast_nonneg (le_one s)
  rw [abs_interpolate_apply_sub_eq]
  rcases (Nat.floor_le_of_le hsn).eq_or_lt with hn | hn
  · -- at the last grid point, where `n s = n`, the weight of the increment vanishes
    rw [hn] at hl ⊢
    rwa [hsn.antisymm hl, sub_self, zero_mul]
  · exact (mul_le_of_le_one_left (abs_nonneg _) (Nat.self_sub_floor_lt_one _).le).trans (h _ hn)

/-- If the hat function centred at the grid point `k / n` does not vanish at `t`, then `t` is at
distance less than `1 / n` from that grid point, projected to `[0, 1]`. -/
theorem dist_projIcc_div_lt_of_hatFunction_ne_zero {n k : ℕ} {t : I} (hn : 0 < n)
    (h : hatFunction ((n : ℝ) * t - k) ≠ 0) :
    dist t (projIcc 0 1 zero_le_one ((k : ℝ) / n)) < 1 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : |(n : ℝ) * t - k| < 1 := not_le.1 (mt hatFunction_eq_zero_iff.2 h)
  rw [Subtype.dist_eq, Real.dist_eq]
  nth_rw 1 [← projIcc_val zero_le_one t]
  refine (abs_projIcc_sub_projIcc zero_le_one).trans_lt ?_
  have hdiv : (t : ℝ) - k / n = (n * t - k) / n := by field_simp
  rw [hdiv, abs_div, abs_of_pos hn0]
  exact div_lt_div_of_pos_right hk hn0

/-- A continuous path on `[0, 1]` is the uniform limit of its linear interpolations at the grid
points `k / n`. The projection to `[0, 1]` only matters for `n < k`, where the value is not
used. -/
theorem tendsto_interpolate (x : C(I, ℝ)) :
    Tendsto (fun n : ℕ ↦ interpolate n fun k ↦ x (projIcc 0 1 zero_le_one ((k : ℝ) / n))) atTop
      (𝓝 x) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hx⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous x.continuous) (ε / 2) (half_pos hε)
  obtain ⟨N, hN, hNδ⟩ := Real.exists_nat_pos_inv_lt hδ
  refine ⟨N, fun n hn ↦ ((ContinuousMap.dist_le (half_pos hε).le).2 fun t ↦ ?_).trans_lt
    (half_lt_self hε)⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  -- The value at `t` is an average of values of `x` at points at distance less than `1 / n`.
  have hsum := sum_range_hatFunction_sub_natCast (n := n) (mul_nonneg n.cast_nonneg t.property.1)
    (mul_le_of_le_one_right n.cast_nonneg t.property.2)
  rw [← Finset.sum_filter_ne_zero] at hsum
  have hmem := (convex_closedBall (x t) (ε / 2)).sum_mem
    (z := fun k : ℕ ↦ x (projIcc 0 1 zero_le_one ((k : ℝ) / n)))
    (fun _ _ ↦ hatFunction_nonneg _) hsum fun k hk ↦ by
      refine (hx ?_).le
      rw [dist_comm]
      calc _ < 1 / (n : ℝ) := dist_projIcc_div_lt_of_hatFunction_ne_zero (hN.trans_le hn)
            (Finset.mem_filter.1 hk).2
        _ ≤ (N : ℝ)⁻¹ := by
          rw [one_div]
          exact inv_anti₀ hN0 (by exact_mod_cast hn)
        _ < δ := hNδ
  rw [Finset.sum_filter_of_ne fun k _ h ↦ left_ne_zero_of_smul h] at hmem
  simpa only [interpolate_apply, smul_eq_mul, mul_comm, Metric.mem_closedBall] using hmem

/-- The interpolation starts at `f 0`. -/
@[simp] theorem interpolate_apply_zero (n : ℕ) (f : ℕ → ℝ) : interpolate n f 0 = f 0 :=
  interpolate_apply_of_mul_eq f (by simp)

/-- The interpolation ends at `f n`. -/
@[simp] theorem interpolate_apply_one (n : ℕ) (f : ℕ → ℝ) : interpolate n f 1 = f n :=
  interpolate_apply_of_mul_eq f (by simp)

/-- The interpolation at speed `n` samples, at the time `n s`, the interpolation of the sequence
on the real line. -/
theorem interpolate_apply_eq_linearInterpolate (n : ℕ) (f : ℕ → ℝ) (s : I) :
    interpolate n f s = linearInterpolate f (n * s) := by
  rw [linearInterpolate_def]
  exact interpolate_apply_of_mem_Icc f (Ico_subset_Icc_self (natCast_mul_mem_Ico_floor n s))

/-- The interpolation at speed `n` depends only on the values `f 0, …, f n`. -/
theorem interpolate_congr {n : ℕ} {f g : ℕ → ℝ} (h : ∀ k ≤ n, f k = g k) :
    interpolate n f = interpolate n g :=
  ContinuousMap.ext fun s ↦ interpolate_apply_congr fun k hk ↦
    h k (hk.trans (Nat.ceil_le.2 (mul_le_of_le_one_right n.cast_nonneg s.property.2)))

/-- The interpolation at speed `n` is monotone in the values `f 0, …, f n`. -/
theorem interpolate_mono {n : ℕ} {f g : ℕ → ℝ} (h : ∀ k ≤ n, f k ≤ g k) :
    interpolate n f ≤ interpolate n g := by
  refine ContinuousMap.le_def.2 fun s ↦ ?_
  simp only [interpolate_apply]
  exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
    (h k (Finset.mem_range_succ_iff.1 hk)) (hatFunction_nonneg _)

/-- The interpolation at speed `0` is constant, equal to `f 0`. -/
@[simp] theorem interpolate_zero_left (f : ℕ → ℝ) :
    interpolate 0 f = ContinuousMap.const I (f 0) := by
  ext s
  exact interpolate_apply_of_mul_eq f (by simp)

/-- The interpolation of a constant sequence is constant. -/
@[simp] theorem interpolate_const (n : ℕ) (a : ℝ) :
    interpolate n (fun _ ↦ a) = ContinuousMap.const I a := by
  ext s
  simp [interpolate_apply_eq_linearInterpolate, linearInterpolate_def]

end TauCeti
