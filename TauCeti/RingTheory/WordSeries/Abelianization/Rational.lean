/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.Rational
public import TauCeti.RingTheory.WordSeries.Abelianization.Basic
public import TauCeti.RingTheory.WordSeries.Rational.Basic

/-!
# The abelianization of a rational series

Letting the letters commute turns a rational series in noncommuting letters into a rational power
series (`TauCeti.WordSeries.IsRational.abelianize`). A word series is rational when it is obtained
from polynomials by the algebra operations and inverses (`TauCeti.WordSeries.IsRational`). A power
series `F` is rational when `Q * F = P` for polynomials `P` and `Q` such that `Q` is a
non-zero-divisor (`MvPowerSeries.IsRational`); over a field this says that `Q ≠ 0`. The statement
holds over every commutative ring, and the alphabet may be infinite.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Section 6.5, p. 197.
* The proof is adapted from `IsRational.isRationalMvSeries_abelianize` in
  `EnumerativeCombinatorics/NoncommutativeSeries/Abelianization.lean` of the Axiom formalization of
  Stanley's book, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant (Apache-2.0), which treats
  coefficients in a field.
-/

public section

namespace TauCeti.WordSeries

variable {ι R : Type*} [CommRing R] {f : WordSeries ι R}

/-- **The abelianization of a rational series is rational**: over a commutative ring `R`, the
commutative image of a rational series in noncommuting letters `ι` is a rational power series in the
variables `ι`. -/
theorem IsRational.abelianize (hf : IsRational f) : (abelianize f).IsRational := by
  have h : rationalSubalgebra R ι ≤
      (MvPowerSeries.rationalSubalgebra ι R).comap WordSeries.abelianize :=
    rationalSubalgebra_le (by simp) fun g hg hu => by
      rw [Subalgebra.mem_comap, MvPowerSeries.mem_rationalSubalgebra] at hg ⊢
      exact hg.of_mul_eq_one (by rw [← map_mul, Ring.mul_inverse_cancel g hu, map_one])
  exact MvPowerSeries.mem_rationalSubalgebra.mp (h (mem_rationalSubalgebra.mpr hf))

end TauCeti.WordSeries
