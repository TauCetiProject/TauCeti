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

end unitInterval
