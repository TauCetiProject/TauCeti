/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Ring

/-!
# Powers of a first-order inverse approximation

The polynomial `1 + (1 - X)` is the first-order approximation to the
inverse of `X` at one. Adding a multiple of `(1 - X) ^ 2` preserves
the leading term of every power after the constant term is removed.

## Main results

* `TauCeti.one_sub_X_pow_succ_dvd_sub_pow_of_first_order_inverse`: The leading-term congruence.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, §7.1.
-/

public section

namespace TauCeti

open Polynomial

/-- For an inverse approximation `1 + (1 - X) + (1 - X)^2 * h`, the `m`th power of its
difference from one agrees with `(1 - X)^m` modulo `(1 - X)^(m + 1)`. -/
theorem one_sub_X_pow_succ_dvd_sub_pow_of_first_order_inverse
    {R : Type*} [CommRing R] (h : R[X]) (m : ℕ) :
    (1 - (X : R[X])) ^ (m + 1) ∣
      (1 + (1 - X) + (1 - X) ^ 2 * h - 1) ^ m - (1 - X) ^ m := by
  let t : R[X] := 1 - X
  change t ^ (m + 1) ∣ (1 + t + t ^ 2 * h - 1) ^ m - t ^ m
  obtain ⟨w, hw⟩ := sub_dvd_pow_sub_pow (1 + t * h) 1 m
  rw [show 1 + t * h - 1 = t * h by ring, one_pow] at hw
  refine ⟨h * w, ?_⟩
  calc
    (1 + t + t ^ 2 * h - 1) ^ m - t ^ m =
        t ^ m * ((1 + t * h) ^ m - 1) := by
      rw [show 1 + t + t ^ 2 * h - 1 = t * (1 + t * h) by ring, mul_pow]
      ring
    _ = t ^ (m + 1) * (h * w) := by
      rw [hw, pow_succ]
      ring

end TauCeti
