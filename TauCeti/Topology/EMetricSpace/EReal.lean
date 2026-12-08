/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Weak

/-!
# The extended distance on the extended reals

Mathlib makes `EReal` a weak extended metric space (`instWeakEMetricSpaceEReal`): the extended
distance is the usual one between real numbers, `0` between an infinite point and itself, and `⊤`
between an infinite point and any other point. This file records these values.

## Main results

* `EReal.edist_coe`: the extended distance between two real numbers in `EReal` is their extended
  distance in `ℝ`.
* `EReal.edist_top_coe`, `EReal.edist_coe_top`, `EReal.edist_bot_coe`, `EReal.edist_coe_bot`,
  `EReal.edist_bot_top`, `EReal.edist_top_bot`: the infinite values.
-/

public section

namespace EReal

/-- The extended distance between two real numbers in `EReal` is their extended distance in
`ℝ`. -/
@[simp, norm_cast]
theorem edist_coe (a b : ℝ) : edist (a : EReal) (b : EReal) = edist a b := (rfl)

/-- A real number is at infinite distance from `⊤`. -/
@[simp]
theorem edist_top_coe (a : ℝ) : edist (⊤ : EReal) (a : EReal) = ⊤ := (rfl)

/-- A real number is at infinite distance from `⊤`. -/
@[simp]
theorem edist_coe_top (a : ℝ) : edist (a : EReal) (⊤ : EReal) = ⊤ := (rfl)

/-- A real number is at infinite distance from `⊥`. -/
@[simp]
theorem edist_bot_coe (a : ℝ) : edist (⊥ : EReal) (a : EReal) = ⊤ := (rfl)

/-- A real number is at infinite distance from `⊥`. -/
@[simp]
theorem edist_coe_bot (a : ℝ) : edist (a : EReal) (⊥ : EReal) = ⊤ := (rfl)

/-- The two infinite points are at infinite distance. -/
@[simp]
theorem edist_bot_top : edist (⊥ : EReal) (⊤ : EReal) = ⊤ := (rfl)

/-- The two infinite points are at infinite distance. -/
@[simp]
theorem edist_top_bot : edist (⊤ : EReal) (⊥ : EReal) = ⊤ := (rfl)

end EReal
