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

Over a one-letter alphabet, word series are the ordinary power series, through
`TauCeti.WordSeries.powerSeriesEquiv`. Both sides have a notion of rational series over a
commutative ring `R`. A word series is rational when it is obtained from polynomials by the algebra
operations and inverses (`TauCeti.WordSeries.IsRational`). A power series `f` is rational when
`f * Q = P` for polynomials `P` and `Q` such that `Q(0)` is a unit (`PowerSeries.IsRational`). This
file proves that the two notions agree, so facts about rational power series, such as the
description by linear recurrences, apply to rational word series in one letter.

## Main results

* `TauCeti.WordSeries.isRational_powerSeriesEquiv_iff`: the word series of a power series is
  rational exactly when the power series is.
* `TauCeti.WordSeries.isRational_powerSeriesEquiv_symm_iff`: the same statement, starting from a
  word series.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  §6.5, pp. 196-197.
-/

public section

noncomputable section

namespace TauCeti.WordSeries

variable {ι R : Type*} [CommRing R] [Unique ι]

/-- The power series of a word series in one letter is rational, that is, a fraction of polynomials
whose denominator has a unit as constant coefficient, exactly when the word series is rational. -/
@[simp] theorem isRational_powerSeriesEquiv_symm_iff {f : WordSeries ι R} :
    (powerSeriesEquiv.symm f).IsRational ↔ IsRational f := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨P, Q, hQ, h⟩ := PowerSeries.isRational_def.mp h
    have hpoly (p : Polynomial R) : IsRational (powerSeriesEquiv (p : PowerSeries R) :
        WordSeries ι R) := by
      rw [p.powerSeriesEquiv_coe, ← mem_rationalSubalgebra]
      exact Algebra.adjoin_singleton_le (by simp) (Polynomial.aeval_mem_adjoin_singleton R _)
    have hu : IsUnit (powerSeriesEquiv (Q : PowerSeries R) : WordSeries ι R) :=
      (PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa using hQ)).map powerSeriesEquiv
    have hf : f = powerSeriesEquiv (P : PowerSeries R) *
        Ring.inverse (powerSeriesEquiv (Q : PowerSeries R)) := by
      rw [Ring.eq_mul_inverse_iff_mul_eq _ _ _ hu, ← h, map_mul, RingEquiv.apply_symm_apply]
    exact hf ▸ (hpoly P).mul (hpoly Q).inverse
  · induction h using IsRational.induction with
    | C r => simp
    | X i => simp
    | add f g _ _ hf hg => simpa using hf.add hg
    | mul f g _ _ hf hg => simpa using hf.mul hg
    | inverse f _ hu hf =>
      exact hf.of_mul_eq_one (by rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one])

/-- The word series in one letter of a power series is rational exactly when the power series is
rational, that is, a fraction of polynomials whose denominator has a unit as constant
coefficient. -/
@[simp] theorem isRational_powerSeriesEquiv_iff {f : PowerSeries R} :
    IsRational (powerSeriesEquiv f : WordSeries ι R) ↔ f.IsRational := by
  rw [← isRational_powerSeriesEquiv_symm_iff, RingEquiv.symm_apply_apply]

end TauCeti.WordSeries
