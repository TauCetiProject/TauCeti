/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# The value of a rational power series

A multivariate power series `F` over a domain `R` is a quotient of polynomials when `F * B = A`
for polynomials `A` and `B ≠ 0`; generating functions of lattice points in rational cones are of
this form. Such a presentation is not unique, but the quotient `A / B` in the field of rational
functions, any field of fractions `K` of `MvPolynomial σ R`, is: power series over a domain have no
zero divisors, and polynomials embed in power series. So `A / B` is *the value* of `F` as a rational
function, and identities between rational series, such as reciprocity theorems relating `F(x)` and
`F(1/x)`, are identities between their values.

## Main results

* `MvPowerSeries.mul_coe_eq_coe_iff_div_eq_div`: if `F * B = A` with `B ≠ 0`, then the other
  presentations `F * B' = A'` with `B' ≠ 0` are exactly those with `A' / B' = A / B`.
-/

public section

namespace MvPowerSeries

variable {σ R : Type*} [CommRing R]

/-- **The value of a power series as a rational function does not depend on the presentation**: if
`F * B = A` for polynomials `A` and `B ≠ 0`, then for polynomials `A'` and `B' ≠ 0`, `F * B' = A'`
holds exactly when `A' / B' = A / B` in a field of fractions `K` of the polynomial ring. -/
theorem mul_coe_eq_coe_iff_div_eq_div (K : Type*) [Field K] [Algebra (MvPolynomial σ R) K]
    [IsFractionRing (MvPolynomial σ R) K] {F : MvPowerSeries σ R} {A B A' B' : MvPolynomial σ R}
    (h : F * B = A) (hB : B ≠ 0) (hB' : B' ≠ 0) :
    F * B' = A' ↔
      algebraMap (MvPolynomial σ R) K A' / algebraMap _ K B' =
        algebraMap _ K A / algebraMap _ K B := by
  have hinj := IsFractionRing.injective (MvPolynomial σ R) K
  -- The polynomial ring embeds in a field, and `R` in the polynomial ring, so `R` is a domain.
  have : IsDomain R := Function.Injective.isDomain
    ((algebraMap (MvPolynomial σ R) K).comp MvPolynomial.C)
    (hinj.comp (MvPolynomial.C_injective σ R))
  rw [div_eq_div_iff ((map_ne_zero_iff _ hinj).2 hB') ((map_ne_zero_iff _ hinj).2 hB),
    ← map_mul, ← map_mul, hinj.eq_iff, ← MvPolynomial.coe_inj, MvPolynomial.coe_mul,
    MvPolynomial.coe_mul, ← h, mul_right_comm,
    mul_left_inj' (MvPolynomial.coe_eq_zero_iff.not.2 hB), eq_comm]

end MvPowerSeries
