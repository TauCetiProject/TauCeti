/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Ring

/-!
# Divisibility and primitive triples

A triple `(X, Y, Z)` of elements of a commutative semiring is *primitive* if some combination
`u X + v Y + w Z` equals `1`. A common divisor of the multiples `t X`, `t Y`, `t Z` of a primitive
triple divides `t`. This is the analogue for triples of
`IsCoprime.dvd_of_dvd_mul_right_of_dvd_mul_right`.

## Main results

* `TauCeti.dvd_of_dvd_mul_of_primitive`: if `d` divides `t X`, `t Y` and `t Z` with `(X, Y, Z)`
  primitive, then `d` divides `t`.
-/

public section

namespace TauCeti

/-- If `d` divides `t * X`, `t * Y` and `t * Z` for a primitive triple `(X, Y, Z)`, then `d`
divides `t`. -/
theorem dvd_of_dvd_mul_of_primitive {R : Type*} [CommSemiring R] {d t X Y Z : R}
    (h : ∃ u v w : R, u * X + v * Y + w * Z = 1) (hX : d ∣ t * X) (hY : d ∣ t * Y)
    (hZ : d ∣ t * Z) : d ∣ t := by
  obtain ⟨u, v, w, h⟩ := h
  calc d ∣ u * (t * X) + v * (t * Y) + w * (t * Z) :=
        dvd_add (dvd_add (hX.mul_left u) (hY.mul_left v)) (hZ.mul_left w)
    _ = t * (u * X + v * Y + w * Z) := by ring
    _ = t := by rw [h, mul_one]

end TauCeti
