/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Inverse

/-!
# Products with the inverse of a fractional ideal

Mathlib's `FractionalIdeal.mul_one_div_le_one` says `I (1 / I) ≤ 1` for every fractional ideal `I`
of a domain. This file records its elementwise form: the product of an element of `I⁻¹` and an
element of `I` is integral (`FractionalIdeal.mul_mem_one_of_mem_inv`). No invertibility of `I` is
needed.
-/

public section

open scoped nonZeroDivisors

namespace FractionalIdeal

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- The product of an element of `I⁻¹` and an element of `I` lies in the unit fractional ideal
`1`. -/
theorem mul_mem_one_of_mem_inv {I : FractionalIdeal R⁰ K} {x y : K} (hx : x ∈ I⁻¹) (hy : y ∈ I) :
    x * y ∈ (1 : FractionalIdeal R⁰ K) := by
  have h : I⁻¹ * I ≤ 1 := by
    rw [mul_comm, inv_eq]
    exact mul_one_div_le_one
  exact h (mul_mem_mul hx hy)

end FractionalIdeal
