/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Catalan

/-!
# The quadratic equation of the Catalan series over a ring

Mathlib's `PowerSeries.catalanSeries` is the generating series `C = ∑ Cₙ Xⁿ` of the Catalan numbers,
with coefficients in `ℕ`, and `PowerSeries.catalanSeries_sq_mul_X_add_one` is the identity
`C² X + 1 = C`. This file gives the quadratic equation `X C² - C + 1 = 0` for the image of `C` over
an arbitrary ring.

## Main results

* `PowerSeries.X_mul_map_catalanSeries_sq_sub_add_one`: over every ring, the image `C` of the
  Catalan series satisfies `X C² - C + 1 = 0`.

## References

* R. L. Graham, D. E. Knuth and O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison-Wesley,
  1994, (7.69), p. 362, for the exponent `2`.
-/

public section

namespace PowerSeries

/-- Over every ring `R`, the image `C = ∑ Cₙ Xⁿ` of the generating series of the Catalan numbers
satisfies `X C² - C + 1 = 0`. -/
theorem X_mul_map_catalanSeries_sq_sub_add_one (R : Type*) [Ring R] :
    X * map (Nat.castRingHom R) catalanSeries ^ 2 - map (Nat.castRingHom R) catalanSeries + 1 =
      0 := by
  have h := congrArg (map (Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_X, map_one] at h
  rw [X_mul, sub_add_eq_add_sub, h, sub_self]

end PowerSeries
