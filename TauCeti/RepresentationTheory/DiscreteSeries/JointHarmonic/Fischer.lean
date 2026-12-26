/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.Fischer
public import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.Polarization
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.RelativeWeight
import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.Highest

/-!
# The Laplacians of the rows in Howe's argument

Let the parameters `(s, l)` of the rows and `(t, m)` of the columns of the Fock module match
(`TauCeti.DiscreteSeries.IsMatching`), with gap at least `n - n'`, where `n` and `n'` are the
numbers of rows and columns. Howe's argument shows, by induction on the degree, that a space `G`
of polynomials contains every polynomial if it is column-stable, contains a joint harmonic of
weight `ν`, and contains the images of the compact lowering operators `E b a` (`ε a = ε b`,
`l b < l a`), the images of the `E a a - ν a`, and `X • P` for every `X` in the `gl` of the rows
and every `K`-highest `P` of a weight `ν'` with `ν' - ν` outside the root cone of `l`. Its
step for the Laplacians of the rows is proved here: a polynomial `Q` orthogonal to `G` in degree
at most `j`, `K`-highest for the rows of the weight of a joint harmonic and killed by the
Laplacians of the columns, is also killed by the Laplacians `fockRowLower a b` of the rows. For
`l b ≤ l a` this is a statement about variables: `Q` does not involve the even variables of the
row `b`, or not the odd variables of the row `a`. For `l a < l b` it is Fischer's inductive step,
given that `G` contains the images under `E b a` of the `K`-highest vectors of the shifted
weights.

## Main results

* `TauCeti.DiscreteSeries.IsMatching.fockRowLower_eq_zero_of_le`: the Laplacians `Δ a b` with
  `l b ≤ l a` kill every `K`-highest vector of the weight of a joint harmonic that the Laplacians
  of the columns kill.
* `TauCeti.DiscreteSeries.IsMatching.fockRowLower_eq_zero_of_mem_orthogonalDegreeLE`: the two
  cases together, for a polynomial orthogonal to `G` in bounded degree.

## References

* R. Howe, *Transcending classical invariant theory*, J. Amer. Math. Soc. 2 (1989), 535--552.

## Attribution

Adapted from `New.Fischer.fockLaplacian_eq_zero_of_pderiv_eq_zero` and the private
`isLaplaceHarmonic_of_mem_perpInDegree` in `src/Lib/DiscreteSeries/Theta/LocalCorrespondence.lean`
of https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0).
-/

public section

noncomputable section

namespace TauCeti.DiscreteSeries

open MvPolynomial Finset Matrix Fintype

variable {K : Type*} [RCLike K] {I I' : Type*} [Fintype I] [DecidableEq I] [Fintype I']
  [DecidableEq I'] {gap : ℕ} {s : I → ℤˣ} {t : I' → ℤˣ} {γ γ' : ℤ} {l : I → ℤ} {m : I' → ℤ}

/-- **The Laplacians `Δ a b` with `l b ≤ l a` vanish.** Let the parameters match, with gap at
least `n - n'`, and let `P` be `K`-highest for the rows of the weight of a joint harmonic and
killed by the Laplacians of the columns. For rows `a`, `b` of opposite signs with `l b ≤ l a`, the
Laplacian `fockRowLower a b` kills `P`. -/
theorem IsMatching.fockRowLower_eq_zero_of_le (hm : IsMatching gap s t γ' γ l m)
    (hgap : card I - card I' ≤ gap) {P : MvPolynomial (I × I') K}
    (hP : IsKHighest (fockRowHom K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)))
      (fun a ↦ decide (s a = 1)) l
      (fun a ↦ (lowestKType (fun a ↦ decide (s a = 1)) l a : K) - γ + card I' / 2) P)
    (hlap : ∀ c d, decide (t c = 1) ≠ decide (t d = 1) →
      fockColLower K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) c d P = 0)
    {a b : I} (hab : decide (s a = 1) ≠ decide (s b = 1)) (hle : l b ≤ l a) :
    fockRowLower K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) a b P = 0 := by
  have hw (r : I) := lowestKType_cast_eq_add_fockRelWeight (K := K) s t γ l r
  rw [fockRowLower_apply]
  refine sum_eq_zero fun c hc ↦ ?_
  have hc' : decide (s a = 1) ≠ decide (t c = 1) := (mem_filter.1 hc).2
  -- `P` does not involve the even variables of the row `b`, or not the odd ones of the row `a`
  rcases hm.lt_neg_shiftedEntry_or_lt_shiftedEntry hle with h | h
  · have h0 := hm.symm.units_mul_fockRelWeight_nonneg b (-1) hgap (by simpa using h)
    have hb : pderiv (b, c) P = 0 :=
      pderiv_eq_zero_of_isEvenPair hm.left.injective hP hlap (k := fockRelWeight s t γ l b)
        (by simpa using h0) (by rw [RCLike.ofReal_intCast]; exact hw b)
        ((not_iff.1 (not_isEvenPair_iff_of_ne hab c)).1 (by rwa [isEvenPair_iff]))
    rw [hb, map_zero]
  · have h0 := hm.symm.units_mul_fockRelWeight_nonneg a 1 hgap (by simpa using h)
    have ha : pderiv (a, c) P = 0 :=
      pderiv_eq_zero_of_not_isEvenPair hm.left.injective hP hlap (k := fockRelWeight s t γ l a)
        (by simpa using h0) (by rw [RCLike.ofReal_intCast]; exact hw a)
        (by rw [isEvenPair_iff]; exact hc')
    rw [pderiv_comm, ha, map_zero]

/-- **Row harmonicity in Howe's argument.** Let the parameters match, with gap at least `n - n'`.
Let `G` contain the polynomials of degree less than `j`, and let `Q` be orthogonal to `G` in
degree at most `j`, `K`-highest for the rows of the weight `ν` of a joint harmonic and killed by
the Laplacians of the columns. If `G` contains `fockRowHom (E b a) P` for every `K`-highest `P`
of a weight `ν + e a - e b` with `ε a ≠ ε b` and `l a < l b`, then the Laplacians of the rows
kill `Q`. -/
theorem IsMatching.fockRowLower_eq_zero_of_mem_orthogonalDegreeLE
    (hm : IsMatching gap s t γ' γ l m) (hgap : card I - card I' ≤ gap) {j : ℤ}
    {G : Submodule K (MvPolynomial (I × I') K)} (ih : ∀ k < j, totalDegreeLE K k ≤ G)
    {Q : MvPolynomial (I × I') K} (hQ : Q ∈ orthogonalDegreeLE j G)
    (hhigh : IsKHighest (fockRowHom K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)))
      (fun a ↦ decide (s a = 1)) l
      (fun a ↦ (lowestKType (fun a ↦ decide (s a = 1)) l a : K) - γ + card I' / 2) Q)
    (hcol : ∀ c d, decide (t c = 1) ≠ decide (t d = 1) →
      fockColLower K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) c d Q = 0)
    (hoff : ∀ a b, decide (s a = 1) ≠ decide (s b = 1) → l a < l b →
      ∀ P, IsKHighest (fockRowHom K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)))
        (fun a ↦ decide (s a = 1)) l
        ((fun a ↦ (lowestKType (fun a ↦ decide (s a = 1)) l a : K) - γ + card I' / 2) +
          Pi.single a 1 - Pi.single b 1) P →
      fockRowHom K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) (single b a 1) P ∈ G)
    (a b : I) (hab : decide (s a = 1) ≠ decide (s b = 1)) :
    fockRowLower K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) a b Q = 0 :=
  fockRowLower_eq_zero_of_isKHighest hhigh (fun a b hab hh ↦ by
    rcases le_or_gt (l b) (l a) with hle | hlt
    · exact hm.fockRowLower_eq_zero_of_le hgap hhigh hcol hab hle
    · exact TauCeti.fockRowLower_eq_zero_of_mem_orthogonalDegreeLE ih hQ hab
        fun _ ↦ hoff a b hab hlt _ hh) a b hab

end TauCeti.DiscreteSeries
