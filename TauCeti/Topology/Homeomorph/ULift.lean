/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The universe-lift homeomorphism

Evaluate the homeomorphism from a lifted topological space and its inverse.
-/

public section

universe u v

variable {T : Type v} [TopologicalSpace T]

/-- The universe-lift homeomorphism is the projection `ULift.down`. -/
@[simp]
theorem Homeomorph.ulift_apply (t : ULift.{u, v} T) : Homeomorph.ulift t = t.down := (rfl)

/-- The inverse of the universe-lift homeomorphism is the constructor of `ULift`. -/
@[simp]
theorem Homeomorph.ulift_symm_apply (t : T) :
    Homeomorph.ulift.{u, v}.symm t = ULift.up t := (rfl)
