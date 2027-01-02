/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
import TauCeti.RingTheory.Polynomial.Dickson.Explicit

/-!
# Values of the Chebyshev polynomials of the first kind

Mathlib's rescaled Chebyshev polynomials of the first kind satisfy `Cₙ(2X) = 2Tₙ(X)` as polynomials
(`Polynomial.Chebyshev.C_comp_two_mul_X`). This file records the corresponding identity of values,
`Cₙ(2x) = 2Tₙ(x)`, which moves statements about `Tₙ` on `[-1, 1]` to `[-2, 2]`.

Over a field of characteristic different from two, `Polynomial.Chebyshev.eval_T_add_inv_div_two`
evaluates `Tₙ` at the average of a nonzero element and its reciprocal for every integer `n`.
Dickson polynomials give the identity for natural indices. Negating the index swaps the
two summands in the average of powers.
-/

public section

namespace Polynomial.Chebyshev

/-- The value of `Cₙ` at `2x` is twice the value of `Tₙ` at `x`. -/
theorem C_eval_two_mul (R : Type*) [CommRing R] (n : ℤ) (x : R) :
    (C R n).eval (2 * x) = 2 * (T R n).eval x := by
  simpa using congr(($(C_comp_two_mul_X R n)).eval x)

/-- Over a field with `2 ≠ 0`, `Tₙ` sends the average of `x ≠ 0` and its reciprocal to the
average of `x^n` and its reciprocal for every integer `n`. -/
theorem eval_T_add_inv_div_two {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (n : ℤ)
    {x : K} (hx : x ≠ 0) :
    (T K n).eval ((x + x⁻¹) / 2) = (x ^ n + (x ^ n)⁻¹) / 2 := by
  have h (m : ℕ) : (T K m).eval ((x + x⁻¹) / 2) = (x ^ m + (x ^ m)⁻¹) / 2 := by
    rw [eq_div_iff h2, mul_comm]
    simpa only [eval_comp, eval_mul, eval_ofNat, eval_X, mul_div_cancel₀ _ h2,
      dickson_one_one_eval_add_inv x x⁻¹ (mul_inv_cancel₀ hx), inv_pow] using
      congrArg (eval ((x + x⁻¹) / 2)) (TauCeti.dickson_one_one_comp_two_mul_X (R := K) m).symm
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, h]
  · rw [T_neg, zpow_neg, zpow_natCast, inv_inv, add_comm (x ^ m)⁻¹, h]

end Polynomial.Chebyshev
