/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal

/-!
# The Jacobson radical of a product of rings

An element of a product of rings, over any index type, lies in the Jacobson radical
exactly when each of its coordinates does. Mathlib's `Module.jacobson_pi_le` is one inclusion, for
modules over a fixed ring.

## Main results

* `Pi.mem_ringJacobson_iff`: `x ∈ rad(∏ Rᵢ)` if and only if `x i ∈ rad(Rᵢ)` for every `i`.
-/

public section

/-- An element of a product of rings lies in the Jacobson radical if and only if each of its
coordinates does. -/
theorem Pi.mem_ringJacobson_iff {ι : Type*} {R : ι → Type*} [∀ i, Ring (R i)]
    {x : ∀ i, R i} : x ∈ Ring.jacobson (∀ i, R i) ↔ ∀ i, x i ∈ Ring.jacobson (R i) := by
  classical
  simp only [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff, Ideal.mem_bot]
  refine ⟨fun h i y ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨z, hz⟩ := h (Pi.single i y)
    exact ⟨z i, by simpa using congrFun hz i⟩
  · choose z hz using fun i ↦ h i (y i)
    exact ⟨z, funext hz⟩
