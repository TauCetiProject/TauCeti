/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval

/-!
# The point `1 / 4` of the unit interval

This file names the point `1 / 4` of the unit interval `I = Set.Icc (0 : ℝ) 1`, next to Mathlib's
`unitInterval.half`. It is used in worked examples, as a time or as a probability.

## Main declarations

* `unitInterval.quarter`: the point `1 / 4` of the unit interval.
-/

public section

namespace unitInterval

/-- The point `1 / 4` of the unit interval. -/
noncomputable def quarter : I :=
  ⟨1 / 4, by norm_num, by norm_num⟩

/-- The value of `unitInterval.quarter`. -/
@[simp]
theorem coe_quarter : (quarter : ℝ) = 1 / 4 :=
  (rfl)

end unitInterval
