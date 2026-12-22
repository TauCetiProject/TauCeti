/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The embedding of `ZMod N` into the unit circle

Mathlib's `ZMod.toAddCircle : ZMod N →+ UnitAddCircle` sends `j` to `[j / N]`. This file records
its value `[1 / N]` at the generator `1` (`ZMod.toAddCircle_one`).
-/

public section

namespace ZMod

variable {N : ℕ} [NeZero N]

/-- `ZMod.toAddCircle 1 = [1 / N]`. -/
@[simp]
theorem toAddCircle_one : toAddCircle (1 : ZMod N) = (((N : ℝ)⁻¹ : ℝ) : UnitAddCircle) := by
  simpa using toAddCircle_intCast (N := N) 1

end ZMod
