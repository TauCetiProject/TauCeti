/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Integer

/-!
# Integers of a localization under units

An element `b` of an `R`-algebra `S` is an integer (`IsLocalization.IsInteger R b`) when it lies
in the image of `R`. Integers are stable under multiplication by `R`
(`IsLocalization.isInteger_smul`); for a unit `u` of `R` the converse holds as well.

## Main results

* `IsLocalization.isInteger_units_smul_iff`: `u • b` is an integer if and only if `b` is, for a
  unit `u` of `R`.
-/

public section

namespace IsLocalization

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- Multiplying by a unit of `R` neither creates nor destroys integers. -/
theorem isInteger_units_smul_iff (u : Rˣ) {b : S} : IsInteger R (u • b) ↔ IsInteger R b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := isInteger_smul (a := ((u⁻¹ : Rˣ) : R)) h
    rwa [← Units.smul_def, inv_smul_smul] at this
  · rw [Units.smul_def]
    exact isInteger_smul h

end IsLocalization
