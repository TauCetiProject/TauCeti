/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval

/-!
# Ratios of remaining times in the unit interval

For times `s ≤ u` in the unit interval, `(1 - u) / (1 - s)` is the proportion of the time remaining
after `s` that still remains after `u`. Multiplying it by `1 - s` gives `1 - u` also when `s = 1`,
where the quotient is `0` in Lean (`unitInterval.one_sub_div_mul_one_sub`).

For a time `s` of an interval `[a, b]` the proportion `(b - s) / (b - a)` of the time remaining
after `s` is `1` minus the corresponding time of the unit interval
(`unitInterval.one_sub_projIcc_div`).
-/

public section

namespace unitInterval

/-- For `s ≤ u` in the unit interval, `(1 - u) / (1 - s) * (1 - s) = 1 - u`. This includes `s = 1`,
since then `u = 1`. -/
theorem one_sub_div_mul_one_sub {s u : I} (hsu : s ≤ u) :
    (1 - u) / (1 - s) * (1 - s) = (1 - u : ℝ) :=
  div_mul_cancel_of_imp fun hs ↦ by
    have : (s : ℝ) ≤ u := hsu
    linarith [unitInterval.le_one u]

/-- The time of the unit interval that corresponds to `s ∈ [a, b]` is `(s - a) / (b - a)`, and the
time remaining after it is `(b - s) / (b - a)`. -/
theorem one_sub_projIcc_div {a b s : ℝ} (hab : a < b) (hs : s ∈ Set.Icc a b) :
    1 - (Set.projIcc 0 1 zero_le_one ((s - a) / (b - a)) : ℝ) = (b - s) / (b - a) := by
  have hba := sub_pos.2 hab
  rw [Set.projIcc_of_mem zero_le_one (unitInterval.div_mem (sub_nonneg.2 hs.1) hba.le
    (sub_le_sub_right hs.2 a)), one_sub_div hba.ne', sub_sub_sub_cancel_right]

end unitInterval
