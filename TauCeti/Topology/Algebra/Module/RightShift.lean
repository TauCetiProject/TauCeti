/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# The right shift on sequences

The map `(v₀, v₁, …) ↦ (0, v₀, v₁, …)` on the sequences in a topological module, with the product
topology, is a continuous linear map.

## Main definitions

* `TauCeti.rightShiftPi`: the right shift on `ℕ → W`.
-/

public section

namespace TauCeti

variable (R W : Type*) [Semiring R] [AddCommMonoid W] [Module R W] [TopologicalSpace W]

/-- The right shift `(v₀, v₁, …) ↦ (0, v₀, v₁, …)` on the sequences in a topological module. -/
def rightShiftPi : (ℕ → W) →L[R] (ℕ → W) where
  toFun v n := Nat.casesOn n 0 v
  map_add' v w := funext fun n ↦ by cases n <;> simp
  map_smul' c v := funext fun n ↦ by cases n <;> simp
  cont := continuous_pi fun n ↦ by
    cases n
    · exact continuous_const
    · exact continuous_apply _

variable {W}

@[simp]
theorem rightShiftPi_apply_zero (v : ℕ → W) : rightShiftPi R W v 0 = 0 :=
  (rfl)

@[simp]
theorem rightShiftPi_apply_succ (v : ℕ → W) (n : ℕ) : rightShiftPi R W v (n + 1) = v n :=
  (rfl)

end TauCeti
