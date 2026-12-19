/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The smooth transition function as a map into the unit interval

Mathlib's `Real.smoothTransition` takes values in `[0, 1]`, is `0` on `(-∞, 0]` and `1` on
`[1, ∞)`. `unitInterval.smoothTransition` is the same function as a map `ℝ → I`. Composed with
it, a motion parametrised by the unit interval becomes a motion parametrised by `ℝ` that rests
at its start for times `≤ 0` and at its end for times `≥ 1`.

## Main declarations

* `unitInterval.smoothTransition`: `Real.smoothTransition` as a map into the unit interval.
* `unitInterval.coe_smoothTransition`: its value in `ℝ` is `Real.smoothTransition`.
* `unitInterval.smoothTransition_eq_zero_iff`, `unitInterval.smoothTransition_eq_one_iff`: it is
  `0` exactly on `(-∞, 0]` and `1` exactly on `[1, ∞)`.

Its smoothness for the manifold-with-boundary structure of the unit interval is
`ContMDiff.smoothTransition`, in `TauCeti.Geometry.Manifold.Instances.Icc`.
-/

public section

namespace unitInterval

/-- `Real.smoothTransition` as a map into the unit interval. -/
noncomputable def smoothTransition (s : ℝ) : I :=
  ⟨Real.smoothTransition s, Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩

@[simp]
theorem coe_smoothTransition (s : ℝ) : (smoothTransition s : ℝ) = Real.smoothTransition s :=
  (rfl)

@[continuity, fun_prop]
theorem continuous_smoothTransition : Continuous smoothTransition :=
  Real.smoothTransition.continuous.subtype_mk _

/-- The smooth transition is `0` exactly on `(-∞, 0]`. -/
@[simp]
theorem smoothTransition_eq_zero_iff {s : ℝ} : smoothTransition s = 0 ↔ s ≤ 0 := by
  rw [← Set.Icc.coe_eq_zero, coe_smoothTransition, Real.smoothTransition.zero_iff_nonpos]

/-- The smooth transition is `1` exactly on `[1, ∞)`. -/
@[simp]
theorem smoothTransition_eq_one_iff {s : ℝ} : smoothTransition s = 1 ↔ 1 ≤ s := by
  rw [← Set.Icc.coe_eq_one, coe_smoothTransition, Real.smoothTransition.eq_one_iff_one_le]

@[simp]
theorem smoothTransition_zero : smoothTransition 0 = 0 :=
  Subtype.ext Real.smoothTransition.zero

@[simp]
theorem smoothTransition_one : smoothTransition 1 = 1 :=
  Subtype.ext Real.smoothTransition.one

/-- The smooth transition rests at `0` for `s ≤ 0`. -/
theorem smoothTransition_of_nonpos {s : ℝ} (h : s ≤ 0) : smoothTransition s = 0 :=
  smoothTransition_eq_zero_iff.2 h

/-- The smooth transition rests at `1` for `1 ≤ s`. -/
theorem smoothTransition_of_one_le {s : ℝ} (h : 1 ≤ s) : smoothTransition s = 1 :=
  smoothTransition_eq_one_iff.2 h

end unitInterval
