/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.RingTheory.PowerSeries.EvalAt

/-!
# Evaluation of the formal logarithm

Evaluating the formal logarithm `log (1 + X)` at a point `s` gives the same `tsum` as
`NormedSpace.log (1 + s)`, even when the evaluation terms are not summable and both sides are the
junk value `0`.

## Main results

* `PowerSeries.evalAt_log`: in a topological `ℚ`-algebra, the series `log (1 + X)` evaluates to
  `NormedSpace.log (1 + s)` at `s`.
-/

public section

namespace PowerSeries

/-- **The logarithm series evaluates to the logarithm.** In a topological `ℚ`-algebra, the power
series `log (1 + X)` evaluated at `s` is `NormedSpace.log (1 + s)`: both are the sum of the series
`∑ (-1) ^ (n + 1) sⁿ / n`. -/
@[simp]
theorem evalAt_log {A : Type*} [CommRing A] [Algebra ℚ A] [TopologicalSpace A]
    [IsTopologicalRing A] (s : A) :
    (log A).evalAt s = NormedSpace.log (1 + s) := by
  rw [evalAt_def, NormedSpace.log_eq_tsum ℚ]
  simp only [add_sub_cancel_left]
  congr with n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [coeff_log, hn, Algebra.smul_def]

end PowerSeries
