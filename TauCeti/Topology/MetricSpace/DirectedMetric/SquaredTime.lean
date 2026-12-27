/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.DirectedMetric

/-!
# Squared elapsed time

The square of elapsed time gives a negative directed metric on the real line.
For two forward steps the reverse triangle inequality follows from the nonnegative
cross term in the square of their sum. A backward step contributes `⊥`.
-/

public section

namespace TauCeti

/-- Squared elapsed time, with backwards travel assigned minus infinity. -/
noncomputable def squaredTime (s t : ℝ) : EReal :=
  if s ≤ t then ↑((t - s) ^ 2) else ⊥

/-- The two cases in the definition of squared elapsed time. -/
theorem squaredTime_def (s t : ℝ) :
    squaredTime s t = if s ≤ t then ↑((t - s) ^ 2) else ⊥ := (rfl)

variable {s t : ℝ}

/-- Forward travel costs the square of the time increment. -/
@[simp] theorem squaredTime_of_le (h : s ≤ t) : squaredTime s t = ↑((t - s) ^ 2) := by
  rw [squaredTime_def, ite_eq_left h]

/-- Backward travel has value minus infinity. -/
@[simp] theorem squaredTime_of_lt (h : t < s) : squaredTime s t = ⊥ := by
  rw [squaredTime_def, ite_eq_right h.not_ge]

/-- Standing still has zero cost. -/
@[simp] theorem squaredTime_self (s : ℝ) : squaredTime s s = 0 := by
  simp

/-- Squared elapsed time is a negative directed metric on the real line. -/
theorem isNegativeDirectedMetric_squaredTime : IsNegativeDirectedMetric squaredTime where
  self := squaredTime_self
  ne_top s t := by
    rcases le_or_gt s t with h | h
    · rw [squaredTime_of_le h]
      exact EReal.coe_ne_top _
    · rw [squaredTime_of_lt h]
      exact bot_ne_top
  triangle s r t := by
    rcases le_or_gt s r with h | h
    · rcases le_or_gt r t with k | k
      · rw [squaredTime_of_le h, squaredTime_of_le k, squaredTime_of_le (h.trans k),
          ← EReal.coe_add, EReal.coe_le_coe_iff]
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
      · simp [k]
    · simp [h]

end TauCeti
