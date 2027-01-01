/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Order.Filter.AtTopBot

/-!
# Diagonal heights along a pointwise limit

Let maps `p n : ℝ → X` into a pseudometric space converge pointwise, on a half-line, to a map `q`
with limit `x₀` at infinity. Then there are heights `ρ n → ∞` along which `p n (ρ n)` tends to `x₀`:
choose `ρ n` to grow so slowly that `p n` is close to `q` there. If moreover monotone functions
`α n : ℝ → ℝ` converge pointwise to a function with limit `A` at infinity, the heights can be chosen
so that `α n` is close to `A` on every bounded window around `ρ n`, by comparing `α n` with its
values below and above the window. It is enough that `α n` is monotone up to heights `c n → ∞`, and
then `ρ n` can be chosen far below `c n`
(`TauCeti.exists_tendsto_atTop_tendsto_apply_and_tendsto_apply_add`).

This is how a broken trajectory is followed from one piece to the next: `p n` is a sequence of
trajectories converging to a trajectory `q` with end `x₀`, and `α n` is the action along `p n`. The
heights `c n` are the upper ends of the `p n` when these are only defined on long finite intervals.
The index is chosen with `TauCeti.exists_tendsto_atTop_of_forall_eventually`.
-/

public section

open Filter Function Set Topology

namespace TauCeti

/-- **Heights escaping along a limit.** Let functions `α_n`, monotone on intervals `(b, c_n)` with
`c_n → ∞`, converge pointwise to `β` and maps `p_n` to `q`, at all heights above `b`. If `β` tends
to `A` and `q` to `x₀` at infinity, then along suitable heights `ρ_n → ∞` with `c_n - ρ_n → ∞` the
points `p_n(ρ_n)` tend to `x₀` and `α_n(ρ_n + r)` to `A` for every `r`. -/
theorem exists_tendsto_atTop_tendsto_apply_and_tendsto_apply_add {X : Type*} [PseudoMetricSpace X]
    {p : ℕ → ℝ → X} {q : ℝ → X} {α : ℕ → ℝ → ℝ} {β : ℝ → ℝ} {x₀ : X} {A b : ℝ}
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hp : ∀ s, b < s → Tendsto (fun n ↦ p n s) atTop (𝓝 (q s)))
    (hα : ∀ s, b < s → Tendsto (fun n ↦ α n s) atTop (𝓝 (β s)))
    (hmono : ∀ᶠ n in atTop, MonotoneOn (α n) (Ioo b (c n))) (hq : Tendsto q atTop (𝓝 x₀))
    (hβ : Tendsto β atTop (𝓝 A)) :
    ∃ ρ : ℕ → ℝ, Tendsto ρ atTop atTop ∧ Tendsto (fun n ↦ c n - ρ n) atTop atTop ∧
      Tendsto (fun n ↦ p n (ρ n)) atTop (𝓝 x₀) ∧
      ∀ r, Tendsto (fun n ↦ α n (ρ n + r)) atTop (𝓝 A) := by
  -- Compare with the limits at the heights `|b| + 1 + m`, `+ 2 m` and `+ 3 m`.
  set h : ℕ → ℕ → ℝ := fun i m ↦ |b| + 1 + i * m
  have hh (i m : ℕ) : b < h i m := by
    have : (0 : ℝ) ≤ i * m := by positivity
    linarith [le_abs_self b]
  have hht (i : ℕ) (hi : 0 < i) : Tendsto (h i) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : (0 : ℝ) < i))
  have hε : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos (m : ℕ) : 0 < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
  obtain ⟨κ, hκ, hκP⟩ := exists_tendsto_atTop_of_forall_eventually
    (P := fun m n ↦ dist (p n (h 2 m)) (q (h 2 m)) < 1 / ((m : ℝ) + 1) ∧
      dist (α n (h 1 m)) (β (h 1 m)) < 1 / ((m : ℝ) + 1) ∧
      dist (α n (h 3 m)) (β (h 3 m)) < 1 / ((m : ℝ) + 1) ∧ h 4 m ≤ c n) fun m ↦
    ((hp _ (hh 2 m)).eventually (Metric.ball_mem_nhds _ (hpos m))).and
      (((hα _ (hh 1 m)).eventually (Metric.ball_mem_nhds _ (hpos m))).and
        (((hα _ (hh 3 m)).eventually (Metric.ball_mem_nhds _ (hpos m))).and
          (hc.eventually_ge_atTop _)))
  have hεκ := hε.comp hκ
  have hlim (i : ℕ) (hi : 0 < i)
      (hd : ∀ᶠ n in atTop, dist (α n (h i (κ n))) (β (h i (κ n))) < 1 / ((κ n : ℝ) + 1)) :
      Tendsto (fun n ↦ α n (h i (κ n))) atTop (𝓝 A) :=
    (hβ.comp ((hht i hi).comp hκ)).congr_dist
      (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg)
        (hd.mono fun n hn ↦ by simpa [dist_comm] using hn.le) hεκ)
  have hκt := tendsto_natCast_atTop_atTop (R := ℝ).comp hκ
  refine ⟨fun n ↦ h 2 (κ n), (hht 2 two_pos).comp hκ,
    tendsto_atTop_mono' _ (hκP.mono fun n hn ↦ ?_) hκt,
    (hq.comp ((hht 2 two_pos).comp hκ)).congr_dist
      (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg)
        (hκP.mono fun n hn ↦ by simpa [dist_comm] using hn.1.le) hεκ), fun r ↦ ?_⟩
  · have h₄ := hn.2.2.2
    simp only [h, Nat.cast_ofNat, comp_apply] at h₄ ⊢
    linarith [(κ n).cast_nonneg (α := ℝ)]
  have hκr : ∀ᶠ n in atTop, |r| < κ n := hκt.eventually_gt_atTop |r|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim 1 one_pos (hκP.mono fun _ h ↦ h.2.1))
    (hlim 3 three_pos (hκP.mono fun _ h ↦ h.2.2.1)) ?_ ?_
  all_goals
    filter_upwards [hmono, hκr, hκP] with n hn hr hP
    have hr' := abs_lt.1 hr
    have h₁ := hh 1 (κ n)
    have h₄ := hP.2.2.2
    simp only [h, Nat.cast_one, Nat.cast_ofNat] at h₁ h₄ ⊢
    exact hn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

end TauCeti
