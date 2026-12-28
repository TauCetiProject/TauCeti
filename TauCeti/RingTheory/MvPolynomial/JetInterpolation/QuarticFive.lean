/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.JetInterpolation
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.NormNum.Prime
import TauCeti.RingTheory.MvPolynomial.JetInterpolation.Certificate
import TauCeti.RingTheory.MvPolynomial.JetInterpolation.MaximalRank

/-!
# Double points of quartics in five-space

Polynomials of degree at most `4` in five variables form a space of dimension
`(4 + 5).choose 5 = 126`, and a double point of five-space imposes `6` conditions on them. Since
`126 = 21 * 6`, both critical counts of double points for quartics in five-space are `21`. In
Brambilla and Ottaviani's proof of the Alexander–Hirschowitz theorem, the differential Horace
induction for quartics starts in projective dimension five, from an explicit configuration of
`21` double points imposing independent conditions on quartics.

This file proves this base case in affine first-jet form: over every field `K` of characteristic
zero, there are `21` distinct points of `K⁵` whose first-jet matrix in degree `4` has rank `126`,
so that it is a square invertible matrix. Values and first derivatives at these points can be
prescribed arbitrarily in degree at most `4`, and no nonzero polynomial of degree at most `4` is
singular at all of them. Adding or removing points then gives, for every number `q` of points,
`q` distinct points of `K⁵` whose first-jet matrix in degree `4` has the maximal rank
`min 126 (6 q)` (`TauCeti.exists_injective_rank_firstJetMatrix_eq_min_of_critical`).

The points have natural coordinates at most `2`. Their first-jet matrix `A` has natural entries,
and it is invertible modulo the prime `101`, so `A` has rank `126` over every field of
characteristic zero (`TauCeti.rank_firstJetMatrix_eq_of_isUnit_submatrix`). The inverse modulo
`101` is computed by the unverified row reduction `TauCeti.InverseCertificate.compute`; only the
identity `C * A = 1` between the packed matrices of the inverse `C` and of `A` (with its columns
permuted), checked by `decide +kernel`, enters the proof, through
`TauCeti.JetCertificate.exists_rank_eq_of_cert_rows`.

## Main results

* `TauCeti.exists_injective_rank_firstJetMatrix_four_fin_five`: `21` distinct points of `K⁵` whose
  first-jet matrix in degree `4` has rank `126`.
* `TauCeti.exists_injective_rank_firstJetMatrix_four_fin_five_eq_min`: for every `q`, there are
  `q` distinct points of `K⁵` whose first-jet matrix in degree `4` has rank `min 126 (q * 6)`.

## References

* M. C. Brambilla, G. Ottaviani, *On the Alexander–Hirschowitz theorem*, J. Pure Appl. Algebra
  212 (2008), no. 5, 1229–1251; arXiv:math/0701409v2, §6, p. 19.
-/

public section

namespace TauCeti

open MvPolynomial JetCertificate

/-- The prime modulo which the certificate is checked. -/
private instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

/-! ### The configuration -/

section Configuration

/- The configuration is a list of points of `ℕ⁵`. Its certificate is the row reduction modulo
`101` of its first-jet matrix in degree `4`, evaluated by the kernel inside `decide +kernel`. -/

private def pts5421 : List (List ℕ) :=
  [[0, 0, 1, 0, 1], [0, 0, 2, 2, 0], [0, 1, 2, 2, 0], [0, 2, 0, 1, 0], [0, 2, 0, 1, 1],
    [0, 2, 1, 1, 1], [0, 2, 2, 1, 0], [1, 0, 0, 0, 2], [1, 1, 1, 2, 1], [1, 1, 2, 0, 1],
    [1, 1, 2, 2, 2], [1, 2, 0, 2, 0], [1, 2, 0, 2, 1], [1, 2, 1, 2, 1], [1, 2, 2, 0, 1],
    [2, 0, 0, 2, 0], [2, 0, 1, 0, 1], [2, 0, 1, 0, 2], [2, 0, 1, 2, 0], [2, 1, 2, 2, 2],
    [2, 2, 2, 2, 1]]

private def cert5421 : List ℕ × List ℕ :=
  InverseCertificate.compute 101 126 126 (table 21 5 4 (by norm_num) pts5421)

end Configuration

variable {K : Type*} [Field K] [CharZero K]

/-- **Quartic double points in five-space.** Over every field of characteristic zero, there are
`21` distinct points of `K⁵` whose first-jet matrix in degree `4` has rank `126`. Since there are
`126 = 21 * 6` jet conditions and `126 = (4 + 5).choose 5` monomials of degree at most `4`, this
matrix is square and invertible: values and first derivatives at the points can be prescribed
arbitrarily in degree at most `4`, and no nonzero polynomial of degree at most `4` is singular at
all of them. This is the base of the induction for quartics (Brambilla–Ottaviani,
arXiv:math/0701409v2, §6, p. 19). -/
theorem exists_injective_rank_firstJetMatrix_four_fin_five :
    ∃ P : Fin 21 → Fin 5 → K, Function.Injective P ∧ (firstJetMatrix P 4).rank = 126 :=
  exists_rank_eq_of_cert_rows 101 (by norm_num) pts5421 cert5421 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Maximal rank of quartic double points in five-space.** Over every field of characteristic
zero, for every number `q` of points there are `q` distinct points of `K⁵` whose first-jet matrix
in degree `4` has the maximal rank `min 126 (q * 6)`: they are well poised for `q ≤ 21`, and no
nonzero polynomial of degree at most `4` is singular at all of them for `q ≥ 21`. -/
theorem exists_injective_rank_firstJetMatrix_four_fin_five_eq_min (q : ℕ) :
    ∃ P : Fin q → Fin 5 → K, Function.Injective P ∧
      (firstJetMatrix P 4).rank = min 126 (q * 6) := by
  have hN : (4 + Fintype.card (Fin 5)).choose (Fintype.card (Fin 5)) = 126 := by
    rw [Fintype.card_fin]
    decide
  -- Both critical counts are `21`, where the witness has the maximal rank `126`.
  obtain ⟨P, hP, hr⟩ := exists_injective_rank_firstJetMatrix_eq_min_of_critical (k := K)
    (σ := Fin 5) (d := 4) (fun q₀ h₁ h₂ ↦ by
      rw [hN, Fintype.card_fin] at h₁ h₂ ⊢
      obtain rfl : q₀ = 21 := by omega
      obtain ⟨P, -, hP⟩ := exists_injective_rank_firstJetMatrix_four_fin_five (K := K)
      exact ⟨P, hP⟩) (Fin q)
  exact ⟨P, hP, by rw [hr, hN, Fintype.card_fin, Fintype.card_fin]⟩

end TauCeti
