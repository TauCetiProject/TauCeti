/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Algebra.Group.Pi.Units

/-!
# The Jacobson radical of a product of rings

An element of a product of commutative rings, over any index type, lies in the Jacobson radical
exactly when each of its coordinates does. Mathlib's `Module.jacobson_pi_le` is one inclusion, for
modules over a fixed ring.

## Main results

* `Pi.mem_ringJacobson_iff`: `x ∈ rad(∏ Rᵢ)` if and only if `x i ∈ rad(Rᵢ)` for every `i`.
-/

public section

/-- An element of a product of commutative rings lies in the Jacobson radical if and only if each
of its coordinates does. -/
theorem Pi.mem_ringJacobson_iff {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]
    {x : ∀ i, R i} : x ∈ Ring.jacobson (∀ i, R i) ↔ ∀ i, x i ∈ Ring.jacobson (R i) := by
  classical
  simp only [Ring.mem_jacobson_iff, Pi.isUnit_iff]
  refine ⟨fun h i y ↦ ?_, fun h y i ↦ h i (y i)⟩
  simpa using h (Pi.single i y) i
