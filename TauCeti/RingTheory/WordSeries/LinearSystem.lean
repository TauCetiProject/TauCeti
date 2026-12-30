/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WordSeries.Matrix
public import TauCeti.RingTheory.WordSeries.Rational.Basic

/-!
# Linear systems of rational word series

Let `M` be a square matrix of rational series in noncommuting letters over a commutative ring. The
entries of its inverse are again rational. Hence a linear system `B ᵥ* M = d` with rational right
side `d` has a rational solution as soon as the matrix of constant coefficients of `M` is a unit;
this solution is unique by `TauCeti.WordSeries.vecMul_eq_iff_eq_vecMul_inverse`. Such systems
compute the series of weighted automata.

## Main results

* `TauCeti.WordSeries.isRational_inverse_apply`: the inverse of a matrix of rational series has
  rational entries.
* `TauCeti.WordSeries.isRational_of_vecMul_eq`: the solution of a linear system with rational
  data is rational.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Lemma 6.5.6, over a field and for a matrix whose constant coefficients form the identity matrix.
* J. Berstel, C. Reutenauer, *Noncommutative Rational Series with Applications*, Cambridge
  University Press, 2011, Chapter 1.
* `TauCeti.WordSeries.isRational_of_vecMul_eq` generalizes
  `EnumerativeCombinatorics.NCPowerSeries.isRational_of_linear_system` of
  `EnumerativeCombinatorics/NoncommutativeSeries/Schutzenberger.lean` in the Axiom formalization of
  Stanley's book, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant (Apache-2.0). The proof there eliminates
  one unknown at a time; the proof here is different.
-/

public section

noncomputable section

namespace TauCeti.WordSeries

open Matrix
open scoped Ring

variable {ι R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
  {M : Matrix n n (WordSeries ι R)}

/-- The inverse of a square matrix of rational series has rational entries. If the matrix is not a
unit, its inverse is `0`. -/
theorem isRational_inverse_apply (hM : ∀ i j, IsRational (M i j)) (i j : n) :
    IsRational (M⁻¹ʳ i j) := by
  simpa using inverse_apply_mem (S := (rationalSubalgebra R ι).toSubring) (by simp)
    (fun f hf => by simpa using IsRational.inverse (by simpa using hf)) (by simpa using hM) i j

/-- If the entries of `M` and of the row vector `d` are rational and the matrix of constant
coefficients of `M` is a unit, then the solution `B` of the linear system `B ᵥ* M = d` is
rational. -/
theorem isRational_of_vecMul_eq {B d : n → WordSeries ι R} (hM : ∀ i j, IsRational (M i j))
    (hM₀ : IsUnit (M.map constantCoeff)) (hd : ∀ j, IsRational (d j)) (hB : B ᵥ* M = d) (j : n) :
    IsRational (B j) := by
  rw [(vecMul_eq_iff_eq_vecMul_inverse hM₀).mp hB, vecMul_apply_eq_sum]
  exact .sum fun i _ => (hd i).mul (isRational_inverse_apply hM i j)

end TauCeti.WordSeries
