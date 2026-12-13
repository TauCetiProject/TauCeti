/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Complex numbers with a real nonnegative power

A complex number `z` whose `m`-th power is real and nonnegative has polar form `z = ‖z‖ ζ` with
`ζ` an `m`-th root of unity: for `z ≠ 0` take `ζ = z / ‖z‖`, whose `m`-th power is
`z ^ m / ‖z ^ m‖ = 1`. The order on `ℂ` is the one of the `ComplexOrder` scope, in which
`0 ≤ w` means that `w` is real and nonnegative.

## Main results

* `Complex.exists_rootsOfUnity_eq_norm_mul_of_pow_nonneg`: if `0 ≤ z ^ m`, then `z = ‖z‖ ζ` for
  some `ζ ∈ rootsOfUnity m ℂ`. This `ζ` is unique when `z ≠ 0`, by
  `rootsOfUnity.eq_of_mul_eq_mul_left`.
-/

public section

open scoped ComplexOrder

namespace Complex

/-- A complex number whose `m`-th power is real and nonnegative is its norm times an `m`-th root
of unity. -/
theorem exists_rootsOfUnity_eq_norm_mul_of_pow_nonneg {m : ℕ} {z : ℂ} (h : 0 ≤ z ^ m) :
    ∃ ζ : rootsOfUnity m ℂ, z = ‖z‖ * ((ζ : ℂˣ) : ℂ) := by
  rcases eq_or_ne z 0 with hz | hz
  · exact ⟨1, by simp [hz]⟩
  have hnorm : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  refine ⟨⟨Units.mk0 (z / ‖z‖) (div_ne_zero hz hnorm), (mem_rootsOfUnity' _ _).2 ?_⟩, ?_⟩
  · rw [Units.val_mk0, div_pow, ← ofReal_pow, ← norm_pow, ← eq_coe_norm_of_nonneg h,
      div_self (pow_ne_zero _ hz)]
  · rw [Units.val_mk0, mul_div_cancel₀ _ hnorm]

end Complex
