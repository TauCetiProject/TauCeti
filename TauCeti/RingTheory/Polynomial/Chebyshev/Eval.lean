/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Values of the rescaled Chebyshev polynomials

Mathlib's rescaled Chebyshev polynomials of the first kind satisfy `Cₙ(2X) = 2Tₙ(X)` as polynomials
(`Polynomial.Chebyshev.C_comp_two_mul_X`). This file records the corresponding identity of values,
`Cₙ(2x) = 2Tₙ(x)`, which moves statements about `Tₙ` on `[-1, 1]` to `[-2, 2]`.
-/

public section

namespace Polynomial.Chebyshev

/-- The value of `Cₙ` at `2x` is twice the value of `Tₙ` at `x`. -/
theorem C_eval_two_mul (R : Type*) [CommRing R] (n : ℤ) (x : R) :
    (C R n).eval (2 * x) = 2 * (T R n).eval x := by
  simpa using congr(($(C_comp_two_mul_X R n)).eval x)

end Polynomial.Chebyshev
