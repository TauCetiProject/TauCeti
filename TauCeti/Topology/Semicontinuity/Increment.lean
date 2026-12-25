/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Comparing increments of semicontinuous functions

Let `φ` and `ψ` be real functions on an interval `[a, b]` such that the increment of `φ` over each
interval `[t - h, t]` is at most that of `ψ` over the adjacent interval `[t, t + h]`. Summing over
a partition with step `h` bounds the increment of `φ` over `[a, b - h]` by that of `ψ` over
`[a + h, b]`. If `φ` is lower semicontinuous at `b` and `ψ` at `a`, then letting `h` tend to `0`
bounds the increment of `φ` over `[a, b]` by that of `ψ`
(`LowerSemicontinuousWithinAt.sub_le_sub_of_forall_sub_le_sub`). No continuity in the interior
of the interval is needed.
-/

public section

open Filter Set
open scoped Topology

/-- Suppose that the increment of `φ` over each interval `[t - h, t]` is at most that of `ψ` over
`[t, t + h]`, whenever both lie in `[a, b]`. Then the increment of `φ` over `[a, b]` is at most that
of `ψ`, provided that `φ` is lower semicontinuous at `b` and `ψ` at `a`, along `[a, b]`. -/
theorem LowerSemicontinuousWithinAt.sub_le_sub_of_forall_sub_le_sub {φ ψ : ℝ → ℝ} {a b : ℝ}
    (hφ : LowerSemicontinuousWithinAt φ (Icc a b) b)
    (hψ : LowerSemicontinuousWithinAt ψ (Icc a b) a) (hab : a ≤ b)
    (hstep : ∀ t h : ℝ, 0 < h → a ≤ t - h → t + h ≤ b → φ t - φ (t - h) ≤ ψ (t + h) - ψ t) :
    φ b - φ a ≤ ψ b - ψ a := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hpos (n : ℕ) : 0 < (b - a) / ((n : ℝ) + 1) := div_pos (sub_pos.2 hab) (by positivity)
  have hle (n : ℕ) : (b - a) / ((n : ℝ) + 1) ≤ b - a :=
    div_le_self (sub_nonneg.2 hab.le) (by simp)
  -- Sum the inequalities over the partition with step `(b - a) / (n + 1)`.
  have hsum (n : ℕ) :
      φ (b - (b - a) / ((n : ℝ) + 1)) - φ a ≤ ψ b - ψ (a + (b - a) / ((n : ℝ) + 1)) := by
    have hh := hpos n
    have hn : ((n : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1)) = b - a :=
      mul_div_cancel₀ _ (by positivity)
    set h : ℝ := (b - a) / ((n : ℝ) + 1)
    have key (k : ℕ) (hk : k ≤ n) : φ (a + k * h) - φ a ≤ ψ (a + (k + 1) * h) - ψ (a + h) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hkn : ((k : ℝ) + 1) ≤ n := by exact_mod_cast hk
        have hs := hstep (a + (k + 1) * h) h hh (by nlinarith [k.cast_nonneg (α := ℝ)])
          (by nlinarith)
        rw [show a + ((k : ℝ) + 1) * h - h = a + k * h by ring,
          show a + ((k : ℝ) + 1) * h + h = a + (k + 1 + 1) * h by ring] at hs
        push_cast
        linarith [ih (by omega)]
    have := key n le_rfl
    rwa [show a + ((n : ℝ) + 1) * h = b by linarith, show a + (n : ℝ) * h = b - h by linarith]
      at this
  -- Let the step tend to `0`.
  have h0 : Tendsto (fun n : ℕ ↦ (b - a) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b - a)
  have ha : Tendsto (fun n : ℕ ↦ a + (b - a) / ((n : ℝ) + 1)) atTop (𝓝[Icc a b] a) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using h0.const_add a, .of_forall fun n ↦
      ⟨by linarith [hpos n], by linarith [hle n]⟩⟩
  have hb : Tendsto (fun n : ℕ ↦ b - (b - a) / ((n : ℝ) + 1)) atTop (𝓝[Icc a b] b) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using h0.const_sub b, .of_forall fun n ↦
      ⟨by linarith [hle n], by linarith [hpos n]⟩⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hnb, hna⟩ := ((hb.eventually (hφ _ (sub_lt_self _ (half_pos hε)))).and
    (ha.eventually (hψ _ (sub_lt_self _ (half_pos hε))))).exists
  linarith [hsum n]
