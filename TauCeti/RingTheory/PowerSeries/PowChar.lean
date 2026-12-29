/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Expand

/-!
# `p`-th powers of power series in characteristic `p`

In exponential characteristic `p`, the `p`-th power of a power series `f` is `f` with `X`
replaced by `X ^ p` and each coefficient raised to the `p`-th power
(`PowerSeries.map_frobenius_expand`). This file records the resulting coefficient formula, the
power series counterpart of `Polynomial.coeff_pow_char_mul`. It computes the coefficients of
`U_p (f ^ p)` modulo `p` for a modular form `f` with integral coefficients.

## Main results

* `PowerSeries.coeff_pow_char_mul`: the coefficient of `X ^ (p n)` in `f ^ p` is
  `f.coeff n ^ p`.
-/

public section

namespace PowerSeries

variable {R : Type*} [CommRing R] {p : ℕ} [ExpChar R p]

/-- In exponential characteristic `p`, the coefficient of `X ^ (p n)` in `f ^ p` is the `p`-th
power of the coefficient of `X ^ n` in `f`. -/
@[simp]
theorem coeff_pow_char_mul (f : R⟦X⟧) (n : ℕ) : (f ^ p).coeff (p * n) = f.coeff n ^ p := by
  rw [← map_frobenius_expand p (expChar_ne_zero R p), coeff_map, coeff_expand_mul, frobenius_def]

end PowerSeries
