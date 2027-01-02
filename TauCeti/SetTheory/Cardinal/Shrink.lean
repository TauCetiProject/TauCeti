/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Aleph bounds and universe shrinking
-/

public section

universe u w

namespace Cardinal

/-- A lower bound by a finite-index aleph persists under shrinking. -/
theorem aleph_le_mk_shrink {W : Type w} {n : ℕ} (hW : ℵ_ n ≤ #W) [Small.{u} W] :
    ℵ_ n ≤ #(Shrink.{u} W) := by
  rw [← Cardinal.lift_le.{w, u}, Cardinal.lift_aleph, Cardinal.lift_mk_shrink']
  rw [← Cardinal.lift_le.{u, w}, Cardinal.lift_aleph] at hW
  simpa only [Ordinal.lift_natCast, Cardinal.lift_id] using hW

end Cardinal
