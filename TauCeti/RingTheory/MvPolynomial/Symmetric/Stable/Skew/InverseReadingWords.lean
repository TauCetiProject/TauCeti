/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.StandardTableau.Skew.ReadingPerm
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Schur
import TauCeti.Combinatorics.Young.LittlewoodRichardson.InverseReadingWords

/-!
# The Hall inner product of skew Schur functions counts inverse reading words

For two skew shapes `λ/μ` and `λ'/μ'` with `n` cells, the intertwining number
`⟨s_(λ/μ), s_(λ'/μ')⟩` is the number of pairs `(P, Q)` of standard tableaux of these shapes whose
Littlewood--Richardson reading words, as permutations of `0, …, n - 1`, are inverse to each other.
Both sides are equal to `∑_ν c^λ_(μν) c^λ'_(μ'ν)`.

For example, `⟨s_((3,2,1)/(2,1)), s_((2,1))⟩ = 2`: the skew Schur function is `h_1³`, in which
`s_((2,1))` has coefficient `2`, and every permutation of `Fin 3` is a reading word for the first
shape, so each of the two standard tableaux of shape `(2, 1)` is in one pair.

## Main results

* `hallInner_skewSchur_skewSchur_eq_natCard_readingPerm_eq_inv`, in the namespace
  `TauCeti.SymmetricFunction`: the Hall inner product as a number of pairs of standard tableaux.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1, Theorem A1.3.9, p. 435, attributed there to S. V. Kerov and to A. M. Garsia and
  J. B. Remmel.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0,
  `EnumerativeCombinatorics.hallInner_skewSchurFun_eq_card_inverseWords`, with the expansion
  `EnumerativeCombinatorics.hallInner_skewSchurFun_eq_sum_of_le` corresponding to
  `TauCeti.SymmetricFunction.hallInner_skewSchur_skewSchur`, in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/InverseReadingWords.lean`.
-/

public section

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommRing R]

/-- **The Hall inner product of two skew Schur functions counts pairs of standard tableaux with
inverse reading words**: for skew shapes `λ/μ` and `λ'/μ'` with `n` cells, `⟨s_(λ/μ), s_(λ'/μ')⟩` is
the image in `R` of the number of pairs `(P, Q)` of standard tableaux of these shapes such that the
reading permutation of `Q` is the inverse of that of `P`. The inner diagrams need not be contained
in the outer ones: otherwise both sides vanish. -/
theorem hallInner_skewSchur_skewSchur_eq_natCard_readingPerm_eq_inv
    {inner outer inner' outer' : YoungDiagram} {n : ℕ}
    (h : outer.card - inner.card = n) (h' : outer'.card - inner'.card = n) :
    hallInner R (skewSchur R inner outer) (skewSchur R inner' outer') =
      Nat.card {PQ : SkewStandardYoungTableau inner outer ×
          SkewStandardYoungTableau inner' outer' //
        PQ.2.readingPerm h' = (PQ.1.readingPerm h)⁻¹} := by
  by_cases hle : inner ≤ outer
  · have hc : inner.card ≤ outer.card :=
      Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle)
    rw [hallInner_skewSchur_skewSchur (n := n) (by omega),
      SkewStandardYoungTableau.natCard_readingPerm_eq_inv, Nat.cast_sum]
    simp only [Nat.cast_mul]
  · have : IsEmpty (SkewStandardYoungTableau inner outer) := ⟨fun T => hle T.le⟩
    rw [skewSchur_eq_zero_of_not_le hle]
    simp

end TauCeti.SymmetricFunction
