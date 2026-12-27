/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Binomial.Basic
public import TauCeti.RingTheory.PowerSeries.Lagrange.Solution

/-!
# The generalized binomial series

For `t` in a binomial ring `R` and an `R`-algebra `A`, the generalized binomial series of Graham,
Knuth and Patashnik with parameter `t` is the power series `B` over `A` with constant coefficient
`1` and `B = 1 + X B ^ t`. Lagrange inversion gives it as `B = 1 + f`, where
`f = X (1 + f) ^ t`, that is, `f = PowerSeries.lagrangeSolution (binomialSeries A t)`, and gives
the coefficients of all its powers. For a natural number `t = s` it is the Fuss–Catalan series
`PowerSeries.fussCatalanSeries`. For `t = 3 / 2`, rescaled linear combinations of the coefficients
of its powers give the numbers of triangulations of polygons in Krikun's formula.

## Main results

* `PowerSeries.one_add_lagrangeSolution_binomialSeries_eq`: the functional equation
  `B = 1 + X B ^ t`.
* `PowerSeries.natCast_mul_coeff_binomialPow_one_add_lagrangeSolution_binomialSeries`: the
  coefficients of the powers, `n [Xⁿ] B ^ r = r C(n t + r - 1, n - 1)` for `n ≥ 1`.

## References

* R. L. Graham, D. E. Knuth and O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison-Wesley,
  1994, (5.58)–(5.60), pp. 200–201.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, 2nd ed., Cambridge University Press, 2024,
  (5.55), p. 39.

The coefficient formula generalizes one in B. Braams, `lean-COMB`
(<https://github.com/bjbraams/lean-COMB>), file `COMB/Catalan/FussCatalan.lean`, from natural
numbers `t` to elements of a binomial ring.
-/

public section

namespace PowerSeries

variable {R A : Type*} [CommRing R] [BinomialRing R] [CommRing A] [Algebra R A]

/-- **The functional equation of the generalized binomial series** (Graham–Knuth–Patashnik,
(5.59)): if `f = X (1 + f) ^ t`, then `B = 1 + f` satisfies `B = 1 + X B ^ t`. -/
theorem one_add_lagrangeSolution_binomialSeries_eq (t : R) :
    1 + lagrangeSolution (binomialSeries A t) =
      1 + X * (1 + lagrangeSolution (binomialSeries A t)).binomialPow t := by
  rw [binomialPow_def, add_sub_cancel_left, ← lagrangeSolution_eq]

/-- **The powers of the generalized binomial series** (Graham–Knuth–Patashnik, (5.60)): if
`f = X (1 + f) ^ t`, then `n [Xⁿ] (1 + f) ^ r = r C(n t + r - 1, n - 1)` for `n ≥ 1`. -/
theorem natCast_mul_coeff_binomialPow_one_add_lagrangeSolution_binomialSeries (t r : R) {n : ℕ}
    (hn : 1 ≤ n) :
    (n : A) * coeff n ((1 + lagrangeSolution (binomialSeries A t)).binomialPow r) =
      algebraMap R A (r * Ring.choose (n * t + r - 1) (n - 1)) := by
  rw [binomialPow_def, add_sub_cancel_left, natCast_mul_coeff_subst_lagrangeSolution _ _ hn,
    derivative_binomialSeries, smul_mul_assoc]
  have hprod : binomialSeries A (r - 1) * binomialSeries A t ^ n =
      binomialSeries A (n * t + r - 1) := by
    rw [← binomialPow_one_add_X t, pow_binomialPow (by simp), binomialPow_one_add_X,
      ← binomialSeries_add]
    congr 1
    rw [nsmul_eq_mul]
    ring
  rw [hprod, coeff_smul, binomialSeries_coeff, smul_smul]
  simp only [Algebra.smul_def, mul_one]

end PowerSeries
