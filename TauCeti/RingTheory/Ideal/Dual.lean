/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Ideal.Defs

/-!
# Linear forms on an ideal

A linear form on an ideal of a commutative semiring is determined by its value at any
regular element of the ideal, even if that element does not generate the ideal.
-/

public section

namespace Ideal

variable {R : Type*} [CommSemiring R] (I : Ideal R) {x : R}

/-- Evaluating a linear form on the product `x * j` in either order gives the same value. -/
theorem mul_dual_apply (h : Module.Dual R I) (hx : x ∈ I) (j : I) :
    x * h j = (j : R) * h ⟨x, hx⟩ := by
  have hj : x • j = (j : R) • (⟨x, hx⟩ : I) := Subtype.ext (mul_comm _ _)
  simpa only [map_smul, smul_eq_mul] using congrArg h hj

/-- Two linear forms on an ideal agree if they agree at one regular element of the ideal. -/
theorem dual_ext_of_isLeftRegular (hx : x ∈ I) (hr : IsLeftRegular x)
    {h k : Module.Dual R I} (e : h ⟨x, hx⟩ = k ⟨x, hx⟩) : h = k := by
  refine LinearMap.ext fun j ↦ hr ?_
  simp only [I.mul_dual_apply _ hx, e]

end Ideal
