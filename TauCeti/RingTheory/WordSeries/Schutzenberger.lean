/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WordSeries.Automaton
public import TauCeti.RingTheory.WordSeries.Hadamard
public import TauCeti.RingTheory.WordSeries.Rational.Algebraic
import TauCeti.RingTheory.WordSeries.LinearSystem

/-!
# Schützenberger's theorem

Over a commutative ring and a finite alphabet, a series in noncommuting letters is rational exactly
when it is recognizable, that is, when it is the series of a linear representation with finitely
many states. Over an arbitrary alphabet, the rational series are the recognizable series that only
involve finitely many letters, and over every infinite alphabet and nontrivial ring some
recognizable series is not rational.

For a linear representation with matrices `μ(w)`, the matrix of series `∑ μ(w) w`, over all words
`w` in a finite set of letters, is the inverse of the matrix of polynomials `1 - ∑ μ(x) x`, where
`x` runs over these letters. So its entries are rational.

Since recognizable series are closed under Hadamard products and contain the characteristic series
of regular languages, the theorem gives the same for rational series, the second over a finite
alphabet only.

## Main results

* `TauCeti.WordSeries.IsRational.isRecognizable`: rational series are recognizable.
* `TauCeti.WordSeries.IsRecognizable.isRational_of_mem_supported`: recognizable series in finitely
  many letters are rational.
* `TauCeti.WordSeries.isRational_iff_isRecognizable`: Schützenberger's theorem over a finite
  alphabet.
* `TauCeti.WordSeries.isRational_iff_isRecognizable_and_exists_mem_supported`: Schützenberger's
  theorem over an arbitrary alphabet.
* `TauCeti.WordSeries.isRecognizable_and_not_isRational_sum_X`: over an infinite alphabet, the sum
  of all letters is recognizable and not rational.
* `TauCeti.WordSeries.IsRational.hadamard_of_isRecognizable`,
  `TauCeti.WordSeries.IsRational.hadamard`: the Hadamard product of a rational series and a
  recognizable one, in particular of two rational series, is rational.
* `Language.IsRegular.isRational_ofLanguage`: the characteristic series of a regular language over
  a finite alphabet is rational.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Theorem 6.5.7.
* M.-P. Schützenberger, *On the definition of a family of automata*, Information and Control 4
  (1961), 245-270.
* J. Berstel, C. Reutenauer, *Noncommutative Rational Series with Applications*, Cambridge
  University Press, 2011, Theorem 1.7.1.
* The proofs of the theorem and of the counterexample over an infinite alphabet are adapted from
  the Axiom formalization of Stanley's book,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant (Apache-2.0):
  `EnumerativeCombinatorics.NCPowerSeries.IsRational.isRecognizable` in
  `EnumerativeCombinatorics/NoncommutativeSeries/Recognizable.lean`,
  `EnumerativeCombinatorics.NCPowerSeries.isRational_entrySeries`,
  `EnumerativeCombinatorics.NCPowerSeries.isRational_iff_isRecognizable` and
  `EnumerativeCombinatorics.NCPowerSeries.not_isRational_sum_letters` in
  `EnumerativeCombinatorics/NoncommutativeSeries/Schutzenberger.lean`, and
  `EnumerativeCombinatorics.NCPowerSeries.not_isRational_sum_letters_of_infinite` in
  `EnumerativeCombinatorics/NoncommutativeSeries/InfiniteAlphabet.lean`.
-/

public section

noncomputable section

open Matrix TauCeti TauCeti.WordSeries

variable {ι R : Type*} [CommRing R]

namespace TauCeti.WordSeries

variable {f g : WordSeries ι R}

/-- Rational series are recognizable, over every alphabet. -/
theorem IsRational.isRecognizable (hf : IsRational f) : IsRecognizable f := by
  induction hf using IsRational.induction with
  | C r => exact isRecognizable_C r
  | X i => exact isRecognizable_X i
  | add _ _ _ _ hf hg => exact hf.add hg
  | mul _ _ _ _ hf hg => exact hf.mul hg
  | inverse _ _ _ hf => exact hf.inverse

/-- A recognizable series which only involves the letters of a finite set `s` is rational. -/
theorem IsRecognizable.isRational_of_mem_supported (hf : IsRecognizable f) {s : Finset ι}
    (hs : f ∈ supported R (s : Set ι)) : IsRational f := by
  classical
  obtain ⟨σ, _, _, L, rfl⟩ := isRecognizable_def.mp hf
  -- Replace the matrices of the letters outside `s` by `0`. This does not change the series.
  let a (i : ι) : Matrix σ σ R := if i ∈ s then L.μ (.of i) else 0
  have ha (w : FreeMonoid ι) : FreeMonoid.lift a w =
      if ∀ i ∈ w.toList, i ∈ s then L.μ w else 0 := by
    induction w using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul i w ih => by_cases h : i ∈ s <;> simp [a, ih, h]
  -- The matrix of the series `∑ a(w)ₛₜ w` is the inverse of a matrix of polynomials.
  have hA (p q : σ) : IsRational (matrixEquiv.symm (mk (FreeMonoid.lift a)) p q) := by
    rw [← inverse_one_sub_sum_smul_X a (s := s) fun i hi => ite_eq_right hi, map_ringInverse]
    have hX (i : ι) : (a i • X i : WordSeries ι (Matrix σ σ R)) = monomial (.of i) (a i) := by
      ext; simp
    refine isRational_inverse_apply (fun p q => ?_) p q
    simp only [map_sub, map_one, map_sum, hX, matrixEquiv_symm_monomial, Matrix.sub_apply,
      Matrix.sum_apply, Matrix.map_apply, Matrix.one_apply]
    exact .sub (by split_ifs <;> simp) (.sum fun i _ => isRational_monomial _ _)
  have hL : L.toSeries = ∑ p, ∑ q, L.row p •
      L.col q • matrixEquiv.symm (mk (FreeMonoid.lift a) : WordSeries ι (Matrix σ σ R)) p q := by
    ext w
    by_cases hw : ∀ i ∈ w.toList, i ∈ s
    · simp [(ha w).trans (ite_eq_left hw), dotProduct, mulVec, Finset.mul_sum, mul_comm]
    · simpa [(ha w).trans (ite_eq_right hw)] using not_imp_comm.mp (mem_supported.mp hs w) hw
  rw [hL]
  exact .sum fun p _ => .sum fun q _ => ((hA p q).smul _).smul _

/-- **Schützenberger's theorem** over an arbitrary alphabet: a series is rational exactly when it is
recognizable and only involves finitely many letters. -/
theorem isRational_iff_isRecognizable_and_exists_mem_supported :
    IsRational f ↔ IsRecognizable f ∧ ∃ s : Finset ι, f ∈ supported R (s : Set ι) :=
  ⟨fun hf => ⟨hf.isRecognizable, hf.exists_finset.imp fun _ hs => mem_supported.mpr hs⟩,
    fun ⟨hf, _, hs⟩ => hf.isRational_of_mem_supported hs⟩

/-- **Schützenberger's theorem**: over a finite alphabet, a series is rational exactly when it is
recognizable. -/
theorem isRational_iff_isRecognizable [Finite ι] : IsRational f ↔ IsRecognizable f := by
  have := Fintype.ofFinite ι
  exact ⟨IsRational.isRecognizable,
    fun hf => hf.isRational_of_mem_supported (s := Finset.univ) (by simp)⟩

/-- Over an infinite alphabet and a nontrivial ring, the sum of all one-letter words is recognizable
and not rational: the alphabet in `TauCeti.WordSeries.isRational_iff_isRecognizable` has to be
finite. -/
theorem isRecognizable_and_not_isRational_sum_X [Nontrivial R] [Infinite ι] :
    IsRecognizable (mk fun w : FreeMonoid ι => if w.toList.length = 1 then (1 : R) else 0) ∧
      ¬IsRational (mk fun w : FreeMonoid ι => if w.toList.length = 1 then (1 : R) else 0) := by
  refine ⟨isRecognizable_of_forall_one_lt_length fun w hw => by simp [hw.ne'], fun h => ?_⟩
  obtain ⟨s, hs⟩ := h.exists_finset
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset s
  exact hi (hs (.of i) (by simp) i (by simp))

/-- The Hadamard product of a rational and a recognizable series is rational, over every
alphabet. -/
theorem IsRational.hadamard_of_isRecognizable (hf : IsRational f) (hg : IsRecognizable g) :
    IsRational (hadamard f g) := by
  obtain ⟨s, hs⟩ := hf.exists_finset
  exact (hf.isRecognizable.hadamard hg).isRational_of_mem_supported (s := s) <|
    mem_supported.mpr fun w hw => hs w (left_ne_zero_of_mul (coeff_hadamard w f g ▸ hw))

/-- The Hadamard product of two rational series is rational, over every alphabet. -/
theorem IsRational.hadamard (hf : IsRational f) (hg : IsRational g) :
    IsRational (hadamard f g) :=
  hf.hadamard_of_isRecognizable hg.isRecognizable

end TauCeti.WordSeries

/-- Over a finite alphabet, the characteristic series of a regular language is rational. -/
theorem Language.IsRegular.isRational_ofLanguage [Finite ι] {L : Language ι} (hL : L.IsRegular) :
    IsRational (ofLanguage R L) :=
  isRational_iff_isRecognizable.mpr hL.isRecognizable_ofLanguage
