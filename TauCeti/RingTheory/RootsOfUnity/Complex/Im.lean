/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Complex primitive roots of unity of order at least three are not real

The only real roots of unity are `1` and `-1`, of orders `1` and `2`. Hence a primitive `n`-th
root of unity in `ℂ` with `n ≥ 3` has nonzero imaginary part.

## Main results

* `IsPrimitiveRoot.im_ne_zero`: a primitive `n`-th root of unity in `ℂ` with `n ≥ 3` is not real.

## References

The proof is adapted from B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>),
file `POLY/Cyclotomic/Discriminant.lean`.
-/

public section

namespace IsPrimitiveRoot

/-- A primitive `n`-th root of unity in `ℂ` with `2 < n` is not real. -/
theorem im_ne_zero {ζ : ℂ} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 2 < n) : ζ.im ≠ 0 := by
  intro him
  have h1 := hζ.norm'_eq_one (by omega)
  -- With `ζ.im = 0`, `ζ` is the real number `ζ.re` of absolute value `1`, so `ζ ^ 2 = 1`.
  have h2 : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simp [him])
  rw [h2, Complex.norm_real, Real.norm_eq_abs] at h1
  have h3 : ζ ^ 2 = 1 := by rw [h2, ← Complex.ofReal_pow, ← sq_abs, h1, one_pow, Complex.ofReal_one]
  have := Nat.le_of_dvd two_pos (hζ.dvd_of_pow_eq_one 2 h3)
  omega

end IsPrimitiveRoot
