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
values below and above the window
(`TauCeti.exists_tendsto_atTop_tendsto_apply_and_tendsto_apply_add`).

This is how a broken trajectory is followed from one piece to the next: `p n` is a sequence of
trajectories converging to a trajectory `q` with end `x₀`, and `α n` is the action along `p n`.
The index is chosen with `TauCeti.exists_tendsto_atTop_of_forall_eventually`.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- **Heights escaping along a limit.** If monotone functions `α_n` converge pointwise to `β` and
maps `p_n` to `q`, at all large heights, and `β` tends to `A` and `q` to `x₀` at infinity, then
along suitable heights `ρ_n → ∞` the points `p_n(ρ_n)` tend to `x₀` and `α_n(ρ_n + r)` to `A` for
every `r`. -/
theorem exists_tendsto_atTop_tendsto_apply_and_tendsto_apply_add {X : Type*} [PseudoMetricSpace X]
    {p : ℕ → ℝ → X} {q : ℝ → X} {α : ℕ → ℝ → ℝ} {β : ℝ → ℝ} {x₀ : X} {A b : ℝ}
    (hp : ∀ s, b < s → Tendsto (fun n ↦ p n s) atTop (𝓝 (q s)))
    (hα : ∀ s, b < s → Tendsto (fun n ↦ α n s) atTop (𝓝 (β s)))
    (hmono : ∀ᶠ n in atTop, MonotoneOn (α n) (Ioi b)) (hq : Tendsto q atTop (𝓝 x₀))
    (hβ : Tendsto β atTop (𝓝 A)) :
    ∃ ρ : ℕ → ℝ, Tendsto ρ atTop atTop ∧ Tendsto (fun n ↦ p n (ρ n)) atTop (𝓝 x₀) ∧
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
      dist (α n (h 3 m)) (β (h 3 m)) < 1 / ((m : ℝ) + 1)) fun m ↦
    ((hp _ (hh 2 m)).eventually (Metric.ball_mem_nhds _ (hpos m))).and
      (((hα _ (hh 1 m)).eventually (Metric.ball_mem_nhds _ (hpos m))).and
        ((hα _ (hh 3 m)).eventually (Metric.ball_mem_nhds _ (hpos m))))
  have hεκ := hε.comp hκ
  have hlim (i : ℕ) (hi : 0 < i)
      (hd : ∀ᶠ n in atTop, dist (α n (h i (κ n))) (β (h i (κ n))) < 1 / ((κ n : ℝ) + 1)) :
      Tendsto (fun n ↦ α n (h i (κ n))) atTop (𝓝 A) :=
    (hβ.comp ((hht i hi).comp hκ)).congr_dist
      (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg)
        (hd.mono fun n hn ↦ by simpa [dist_comm] using hn.le) hεκ)
  refine ⟨fun n ↦ h 2 (κ n), (hht 2 two_pos).comp hκ,
    (hq.comp ((hht 2 two_pos).comp hκ)).congr_dist
      (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg)
        (hκP.mono fun n hn ↦ by simpa [dist_comm] using hn.1.le) hεκ), fun r ↦ ?_⟩
  have hκr : ∀ᶠ n in atTop, |r| ≤ κ n :=
    (tendsto_natCast_atTop_atTop.comp hκ).eventually_ge_atTop |r|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim 1 one_pos (hκP.mono fun _ h ↦ h.2.1))
    (hlim 3 three_pos (hκP.mono fun _ h ↦ h.2.2)) ?_ ?_
  all_goals
    filter_upwards [hmono, hκr] with n hn hr
    have hr' := abs_le.1 hr
    have h₁ := hh 1 (κ n)
    simp only [h, Nat.cast_one, Nat.cast_ofNat] at h₁ ⊢
    exact hn (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) (by linarith)

end TauCeti
