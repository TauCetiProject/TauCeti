/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Resultants under pseudo-division

Over a commutative ring, a resultant can be computed by a division-free Euclidean algorithm. One
step of it is a *pseudo-division*

`c f = q g + d r`

of `f` by `g`, with constants `c` and `d`: typically `c` is a power of the leading coefficient of
`g`, which makes the quotient `q` integral, and `d` is the content of the remainder. If `f` and `g`
have formal degrees `m` and `n`, the quotient has degree at most `m - n` and the remainder has
degree at most `k ≤ m`, then

`cⁿ Res_{m,n}(f, g) = (-1)^{mn} dⁿ g_nᵐ⁻ᵏ Res_{n,k}(g, r)`,

where `g_n` is the coefficient of `xⁿ` in `g` (`Polynomial.pow_mul_resultant_eq_of_C_mul_eq`).
Iterating it reduces the formal degrees until one input is constant, so that an explicit resultant
over `ℤ` is computed with integer arithmetic only, without the Sylvester determinant and without
passing to `ℚ`.

## Main results

* `Polynomial.pow_mul_resultant_eq_of_C_mul_eq`: one pseudo-division step of the resultant.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- **A pseudo-division step for the resultant.** If `c f = q g + d r` with `deg q + n ≤ m`,
`deg g ≤ n` and `deg r ≤ k ≤ m`, then `cⁿ Res_{m,n}(f, g) = (-1)^{mn} dⁿ g_nᵐ⁻ᵏ Res_{n,k}(g, r)`,
where `g_n` is the coefficient of `Xⁿ` in `g`. No hypothesis on `c`, `d` or the leading
coefficients is needed; the cancellation of `cⁿ` is left to the caller. -/
theorem pow_mul_resultant_eq_of_C_mul_eq {f g q r : R[X]} {c d : R} {m n k : ℕ}
    (h : C c * f = g * q + C d * r) (hq : q.natDegree + n ≤ m) (hg : g.natDegree ≤ n)
    (hr : r.natDegree ≤ k) (hkm : k ≤ m) :
    c ^ n * resultant f g m n =
      (-1) ^ (m * n) * d ^ n * g.coeff n ^ (m - k) * resultant g r n k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [← resultant_C_mul_left, h, add_comm, resultant_add_mul_left _ _ _ _ _ hq hg,
    resultant_C_mul_left, resultant_add_left_deg _ _ _ _ _ hr, resultant_comm r g k n,
    Nat.add_sub_cancel_left, add_mul, pow_add, mul_comm j n]
  ring

end Polynomial
