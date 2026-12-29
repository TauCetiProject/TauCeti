/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Rational
public import TauCeti.RingTheory.WordSeries.PowerSeries
public import TauCeti.RingTheory.WordSeries.Rational.Basic

/-!
# Rational word series in one letter

Over a one-letter alphabet, the ring equivalence `TauCeti.WordSeries.powerSeriesEquiv` identifies
word series with ordinary power series. This file shows that it identifies the two notions of
rationality. A word series is rational when it is obtained from polynomials by the algebra
operations and inverses; a power series `f` is rational when `f * Q = P` for polynomials `P` and `Q`
such that `Q(0)` is a unit. In one letter, therefore, a single division is enough. The coefficients
are in an arbitrary commutative ring.

## Main results

* `TauCeti.WordSeries.isRational_powerSeriesEquiv_iff`: a power series is rational exactly when the
  corresponding word series is.
* `TauCeti.WordSeries.isRational_powerSeriesEquiv_symm_iff`: the same statement, starting from the
  word series.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999, §6.5,
  pp. 196-197.
* J. Berstel, C. Reutenauer, *Noncommutative Rational Series with Applications*, Cambridge
  University Press, 2011, Chapter 1.
-/

public section

namespace TauCeti.WordSeries

variable {ι R : Type*} [CommRing R] [Unique ι]

/-- Over a one-letter alphabet, a word series is rational exactly when the corresponding power
series is the expansion of a fraction `P / Q` of polynomials such that `Q(0)` is a unit. -/
@[simp] theorem isRational_powerSeriesEquiv_symm_iff {f : WordSeries ι R} :
    (powerSeriesEquiv.symm f).IsRational ↔ IsRational f := by
  refine ⟨fun h => ?_, fun hf => ?_⟩
  · obtain ⟨P, Q, hQ, h⟩ := PowerSeries.isRational_def.mp h
    have hpoly (p : Polynomial R) :
        IsRational (powerSeriesEquiv (p : PowerSeries R) : WordSeries ι R) := by
      rw [powerSeriesEquiv_coe, ← ofFreeAlgebra_ι, Polynomial.aeval_algHom_apply]
      exact isRational_ofFreeAlgebra _
    have hunit : IsUnit (powerSeriesEquiv (Q : PowerSeries R) : WordSeries ι R) :=
      (PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa using hQ)).map powerSeriesEquiv
    have hmul :
        f * powerSeriesEquiv (Q : PowerSeries R) = powerSeriesEquiv (P : PowerSeries R) := by
      rw [← h, map_mul, RingEquiv.apply_symm_apply]
    rw [(Ring.eq_mul_inverse_iff_mul_eq _ _ _ hunit).mpr hmul]
    exact (hpoly P).mul (hpoly Q).inverse
  · induction hf using IsRational.induction with
    | C r => simp
    | X i => simp
    | add f g _ _ hf hg => simpa using hf.add hg
    | mul f g _ _ hf hg => simpa using hf.mul hg
    | inverse f _ hunit hf =>
      exact hf.of_mul_eq_one (by rw [← map_mul, Ring.mul_inverse_cancel f hunit, map_one])

/-- Over a one-letter alphabet, a power series is the expansion of a fraction `P / Q` of polynomials
such that `Q(0)` is a unit exactly when the corresponding word series is rational. -/
@[simp] theorem isRational_powerSeriesEquiv_iff {g : PowerSeries R} :
    IsRational (powerSeriesEquiv g : WordSeries ι R) ↔ g.IsRational := by
  rw [← isRational_powerSeriesEquiv_symm_iff, RingEquiv.symm_apply_apply]

end TauCeti.WordSeries
