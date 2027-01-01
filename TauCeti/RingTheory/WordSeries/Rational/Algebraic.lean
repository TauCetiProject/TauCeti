/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WordSeries.Algebraic
public import TauCeti.RingTheory.WordSeries.Rational.Basic

/-!
# Rational word series are algebraic

Over a commutative ring, the algebraic series in noncommuting letters form a subalgebra that
contains the letters and is closed under inverses. The rational series form the smallest such
subalgebra, so they are algebraic. In particular, a rational series only involves finitely many
letters, over an arbitrary alphabet.

## Main results

* `TauCeti.WordSeries.IsRational.isAlgebraicSeries`: rational series are algebraic.
* `TauCeti.WordSeries.IsRational.exists_finset`: a rational series only involves finitely many
  letters.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Definitions 6.5.2(b) and 6.6.4.
* The finiteness of the set of letters of a rational series is
  `NCPowerSeries.ratSubalgebra_le_finiteLetters` in
  `EnumerativeCombinatorics/NoncommutativeSeries/InfiniteAlphabet.lean` of the Axiom formalization
  of Stanley's book, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant (Apache-2.0). There it is proved
  directly, without algebraic series.
-/

public section

namespace TauCeti.WordSeries.IsRational

variable {ι R : Type*} [CommRing R] {f : WordSeries ι R}

/-- Rational series are algebraic. -/
theorem isAlgebraicSeries (hf : IsRational f) : IsAlgebraicSeries f :=
  mem_algebraicSubalgebra.1 <| rationalSubalgebra_le
    (fun i => mem_algebraicSubalgebra.2 (isAlgebraicSeries_X i))
    (fun _ hg _ => mem_algebraicSubalgebra.2 (mem_algebraicSubalgebra.1 hg).inverse)
    (mem_rationalSubalgebra.2 hf)

/-- A rational series only involves finitely many letters. -/
theorem exists_finset (hf : IsRational f) :
    ∃ s : Finset ι, ∀ w, coeff w f ≠ 0 → ∀ i ∈ w.toList, i ∈ s :=
  hf.isAlgebraicSeries.exists_finset

end TauCeti.WordSeries.IsRational
