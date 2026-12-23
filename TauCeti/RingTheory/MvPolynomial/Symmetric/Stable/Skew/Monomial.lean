/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Monomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Schur

/-!
# The monomial expansion of skew Schur functions

The coordinate of the skew Schur function `s_(λ/μ)` at the monomial symmetric function `m_ν` is
the skew Kostka number `K_(λ/μ, ν)`, the number of semistandard tableaux of shape `λ/μ` and content
`ν` (`TauCeti.skewKostkaNumber`), so that `s_(λ/μ) = ∑_ν K_(λ/μ, ν) m_ν` over the partitions `ν` of
`|λ| - |μ|`. On straight shapes this is the expansion of the Schur functions in the Kostka numbers,
`TauCeti.stableSchur_eq_sum_kostkaNumber_smul_stableMsymm`. In particular the monomial coordinates
of a skew Schur function are natural numbers.

The monomial coordinate of a symmetric function at `ν` is the coefficient of
`x₀^(ν₀) x₁^(ν₁) ⋯` in its specialization to as many variables as `ν` has parts
(`TauCeti.SymmetricFunction.monomialBasis_repr_eq_coeff_specialization`), the specialization of
`s_(λ/μ)` is the skew Schur polynomial (`TauCeti.SymmetricFunction.specialization_skewSchur`), and
the coefficients of the skew Schur polynomial are skew Kostka numbers
(`TauCeti.coeff_skewSchurPoly_eq_skewKostkaNumber`).

## Main results

* `TauCeti.SymmetricFunction.monomialBasis_repr_skewSchur`: the coordinate of `s_(λ/μ)` at `m_ν`
  is `K_(λ/μ, ν)`, for partitions `ν` of every degree.
* `TauCeti.SymmetricFunction.stableMsymmBasis_repr_skewSchur_apply`: the same for the homogeneous
  components of `s_(λ/μ)`.
* `TauCeti.SymmetricFunction.skewSchur_eq_sum_skewKostkaNumber_smul_stableMsymm`: for
  `n + |μ| = |λ|`, `s_(λ/μ) = ∑_ν K_(λ/μ, ν) m_ν` over the partitions `ν` of `n`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, second edition, Chapter I,
  Section 5, (5.12): `s_(λ/μ)` as the sum of the monomials of the tableaux of shape `λ/μ`.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Section 7.10: the skew Kostka numbers as the monomial coordinates of `s_(λ/μ)`.
-/

public section

open DirectSum YoungDiagram

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommRing R]

/-- **The monomial coordinates of a skew Schur function are skew Kostka numbers**: the coordinate
of `s_(λ/μ)` at the monomial symmetric function `m_ν` is the number of semistandard tableaux of
shape `λ/μ` and content `ν`. This holds for partitions `ν` of every degree: both sides vanish
unless the degree of `ν` is `|λ| - |μ|`.

Not a `simp` lemma: `simp` rewrites the left side by
`TauCeti.SymmetricFunction.monomialBasis_repr_apply` and closes the goal with
`TauCeti.SymmetricFunction.stableMsymmBasis_repr_skewSchur_apply`. -/
theorem monomialBasis_repr_skewSchur (inner outer : YoungDiagram) (ν : Σ n : ℕ, n.Partition) :
    (monomialBasis R).repr (skewSchur R inner outer) ν =
      (skewKostkaNumber inner outer (ofPartition ν.2).rowLen : R) := by
  rw [monomialBasis_repr_eq_coeff_specialization _ ν le_rfl, specialization_skewSchur,
    coeff_skewSchurPoly_eq_skewKostkaNumber,
    mapDomain_rowLenWeight (colLen_zero_ofPartition ν.2).le]

/-- **The monomial coordinates of a homogeneous component of a skew Schur function**: the
coordinate of the degree-`n` component of `s_(λ/μ)` at `m_ν`, for a partition `ν` of `n`, is the
number of semistandard tableaux of shape `λ/μ` and content `ν`. -/
@[simp]
theorem stableMsymmBasis_repr_skewSchur_apply (inner outer : YoungDiagram) {n : ℕ}
    (ν : n.Partition) :
    (stableMsymmBasis R n).repr (skewSchur R inner outer n) ν =
      (skewKostkaNumber inner outer (ofPartition ν).rowLen : R) := by
  rw [← monomialBasis_repr_skewSchur inner outer ⟨n, ν⟩, monomialBasis_repr_apply]

/-- **The monomial expansion of a skew Schur function**: if `n + |μ| = |λ|`, then
`s_(λ/μ) = ∑_ν K_(λ/μ, ν) m_ν`, the sum running over the partitions `ν` of `n`, with the skew Kostka
numbers `K_(λ/μ, ν)` counting the semistandard tableaux of shape `λ/μ` and content `ν`. -/
theorem skewSchur_eq_sum_skewKostkaNumber_smul_stableMsymm {inner outer : YoungDiagram} {n : ℕ}
    (h : n + inner.card = outer.card) :
    skewSchur R inner outer =
      ∑ ν : n.Partition, (skewKostkaNumber inner outer (ofPartition ν).rowLen : R) •
        of _ n (stableMsymm R ν) := by
  rw [← of_skewSchur_apply h, ← (stableMsymmBasis R n).sum_repr (skewSchur R inner outer n)]
  simp only [← lof_eq_of R, map_sum, map_smul, stableMsymmBasis_repr_skewSchur_apply,
    stableMsymmBasis_apply]

end TauCeti.SymmetricFunction
