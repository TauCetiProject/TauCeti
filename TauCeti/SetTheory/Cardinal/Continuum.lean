/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Lifting and the continuum

A companion to the comparison lemmas of `Mathlib.SetTheory.Cardinal.Continuum`
(`Cardinal.lift_le_continuum`, `Cardinal.lift_lt_continuum` and their mirror images).

## Main results

* `Cardinal.lift_eq_continuum`: a lifted cardinal equals `𝔠` if and only if the cardinal does.
-/

public section

universe u v

namespace Cardinal

/-- A lifted cardinal equals the continuum if and only if the original cardinal does. -/
@[simp]
theorem lift_eq_continuum {c : Cardinal.{u}} : lift.{v} c = 𝔠 ↔ c = 𝔠 := by
  rw [← lift_continuum.{v, u}, lift_inj]

end Cardinal
