/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.JetInterpolation
import Mathlib.Tactic.NormNum.Prime
import TauCeti.RingTheory.MvPolynomial.JetInterpolation.Certificate

/-!
# Double points of cubics and quartics near the exceptional counts

In degrees three and four, a few counts of double points lie next to the exceptions of the
Alexander–Hirschowitz theorem, the quartics through `5` points of the plane, `9` points of
three-space and `14` points of four-space, and the cubics through `7` points of four-space.
Brambilla and Ottaviani start the Horace induction in degrees three and four from these
neighbouring counts and from a few small cubic cases in the plane and in three-space: at each of
them, some configuration of double points has the expected rank.
This file proves these facts in affine first-jet form. For each listed quadruple `(r, d, q, ρ)`,
there are `q` distinct points of `kʳ`, over every field `k` of characteristic zero, whose first-jet
matrix in degree `d` has rank `ρ = min ((r + d).choose d) (q (r + 1))`, the largest rank the
matrix can have (`TauCeti.rank_firstJetMatrix_le`):

* cubics, with `(r, q) = (2, 3), (2, 4), (3, 5)`, small cases in the plane and in three-space, and
  `(r, q) = (4, 6), (4, 8)`, the neighbours of the exception `(4, 7)`, with `ρ = 9, 10, 20, 30, 35`;
* quartics, with `(r, q) = (2, 4), (2, 6), (3, 8), (3, 10), (4, 13), (4, 15)`, the neighbours of
  the exceptions `(2, 5)`, `(3, 9)` and `(4, 14)`, with `ρ = 12, 15, 32, 35, 65, 70`.

The points have natural coordinates at most `3`. Their first-jet matrix `A` has natural entries,
and the bound `ρ ≤ rank A` is witnessed modulo the prime `101`: a square submatrix of size `ρ` of
`A` is invertible over `ZMod 101`, so `A` has rank exactly `ρ` over every field of characteristic
zero (`TauCeti.rank_firstJetMatrix_eq_of_isUnit_submatrix`). The submatrix keeps all the jet rows
when there are at most as many conditions as monomials, and all the monomial columns otherwise.

The pivot columns and the inverse modulo `101` of the submatrix are computed by the unverified
row reduction `TauCeti.InverseCertificate.compute`; only the identity `C * B = 1` between the
packed matrices of the inverse `C` and the submatrix `B`, checked by `decide +kernel`, enters the
proofs, through `TauCeti.JetCertificate.exists_rank_eq_of_cert_rows` and
`TauCeti.JetCertificate.exists_rank_eq_of_cert_cols`.

## Main results

* `TauCeti.exists_injective_rank_firstJetMatrix_eq_of_mem`: the eleven configurations above.

## References

* M. C. Brambilla, G. Ottaviani, *On the Alexander–Hirschowitz theorem*, J. Pure Appl. Algebra
  212 (2008), no. 5, 1229–1251, §§2, 5, 6.
-/

public section

namespace TauCeti

open MvPolynomial JetCertificate

/-- The prime modulo which the certificates are checked. -/
private instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

/-! ### The configurations -/

section Configurations

/- Each configuration is a list of points of `ℕʳ`. Its certificate is the row reduction modulo
`101` of the first-jet matrix, or of its transpose when there are more conditions than monomials.
The certificates are evaluated by the kernel inside `decide +kernel`. -/

private def pts233 : List (List ℕ) := [[1, 0], [1, 1], [2, 0]]

private def cert233 : List ℕ × List (List ℕ) :=
  InverseCertificate.compute 101 9 10 (table 3 2 3 (by norm_num) pts233)

private def pts234 : List (List ℕ) := [[0, 1], [0, 2], [1, 2], [2, 2]]

private def cert234 : List ℕ × List (List ℕ) :=
  InverseCertificate.compute 101 10 12 (fun c ρ ↦ table 4 2 3 (by norm_num) pts234 ρ c)

private def pts335 : List (List ℕ) := [[0, 1, 2], [0, 2, 1], [1, 0, 1], [2, 0, 2], [2, 1, 2]]

private def cert335 : List ℕ × List (List ℕ) :=
  InverseCertificate.compute 101 20 20 (table 5 3 3 (by norm_num) pts335)

private def pts436 : List (List ℕ) :=
  [[0, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 1], [0, 1, 1, 0], [1, 0, 0, 0], [1, 0, 0, 1]]

private def cert436 : List ℕ × List (List ℕ) :=
  InverseCertificate.compute 101 30 35 (table 6 4 3 (by norm_num) pts436)

private def pts438 : List (List ℕ) :=
  [[0, 0, 0, 0], [0, 0, 1, 0], [0, 0, 1, 1], [0, 1, 1, 1], [1, 0, 0, 1], [1, 0, 1, 0],
    [1, 1, 0, 1], [1, 1, 1, 0]]

private def cert438 : List ℕ × List (List ℕ) :=
  InverseCertificate.compute 101 35 40 (fun c ρ ↦ table 8 4 3 (by norm_num) pts438 ρ c)

private def pts244 : List (List ℕ) := [[0, 2], [1, 1], [1, 2], [2, 1]]

private def cert244 : List ℕ × List (List ℕ) :=
  InverseCertificate.compute 101 12 15 (table 4 2 4 (by norm_num) pts244)

private def pts246 : List (List ℕ) := [[0, 1], [0, 2], [0, 3], [1, 0], [2, 3], [3, 3]]

private def cert246 : List ℕ × List (List ℕ) :=
  InverseCertificate.compute 101 15 18 (fun c ρ ↦ table 6 2 4 (by norm_num) pts246 ρ c)

private def pts348 : List (List ℕ) :=
  [[0, 1, 2], [0, 2, 1], [1, 0, 0], [1, 1, 0], [2, 0, 1], [2, 1, 0], [2, 2, 0], [2, 2, 2]]

private def cert348 : List ℕ × List (List ℕ) :=
  InverseCertificate.compute 101 32 35 (table 8 3 4 (by norm_num) pts348)

private def pts3410 : List (List ℕ) :=
  [[0, 0, 1], [0, 2, 1], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 1, 1], [1, 2, 1], [2, 1, 0],
    [2, 1, 1], [2, 2, 2]]

private def cert3410 : List ℕ × List (List ℕ) :=
  InverseCertificate.compute 101 35 40 (fun c ρ ↦ table 10 3 4 (by norm_num) pts3410 ρ c)

private def pts4413 : List (List ℕ) :=
  [[0, 2, 1, 0], [0, 2, 1, 2], [1, 0, 0, 2], [1, 0, 1, 1], [1, 1, 2, 1], [1, 1, 2, 2],
    [1, 2, 0, 1], [2, 0, 1, 2], [2, 0, 2, 2], [2, 1, 0, 1], [2, 1, 0, 2], [2, 1, 1, 2],
    [2, 1, 2, 1]]

private def cert4413 : List ℕ × List (List ℕ) :=
  InverseCertificate.compute 101 65 70 (table 13 4 4 (by norm_num) pts4413)

private def pts4415 : List (List ℕ) :=
  [[0, 2, 0, 2], [1, 0, 0, 0], [1, 0, 0, 2], [1, 0, 2, 0], [1, 1, 0, 2], [1, 1, 1, 0],
    [1, 1, 1, 2], [1, 2, 0, 0], [1, 2, 1, 2], [1, 2, 2, 0], [2, 0, 1, 0], [2, 1, 0, 0],
    [2, 2, 0, 2], [2, 2, 2, 0], [2, 2, 2, 1]]

private def cert4415 : List ℕ × List (List ℕ) :=
  InverseCertificate.compute 101 70 75 (fun c ρ ↦ table 15 4 4 (by norm_num) pts4415 ρ c)

end Configurations

variable {K : Type*} [Field K] [CharZero K]

/-! ### The configurations attain the maximal rank -/

private theorem exists_rank_eq_233 :
    ∃ P : Fin 3 → Fin 2 → K, Function.Injective P ∧ (firstJetMatrix P 3).rank = 9 :=
  exists_rank_eq_of_cert_rows 101 (by norm_num) pts233 cert233 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem exists_rank_eq_234 :
    ∃ P : Fin 4 → Fin 2 → K, Function.Injective P ∧ (firstJetMatrix P 3).rank = 10 :=
  exists_rank_eq_of_cert_cols 101 (by norm_num) pts234 cert234 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem exists_rank_eq_335 :
    ∃ P : Fin 5 → Fin 3 → K, Function.Injective P ∧ (firstJetMatrix P 3).rank = 20 :=
  exists_rank_eq_of_cert_rows 101 (by norm_num) pts335 cert335 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem exists_rank_eq_436 :
    ∃ P : Fin 6 → Fin 4 → K, Function.Injective P ∧ (firstJetMatrix P 3).rank = 30 :=
  exists_rank_eq_of_cert_rows 101 (by norm_num) pts436 cert436 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem exists_rank_eq_438 :
    ∃ P : Fin 8 → Fin 4 → K, Function.Injective P ∧ (firstJetMatrix P 3).rank = 35 :=
  exists_rank_eq_of_cert_cols 101 (by norm_num) pts438 cert438 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem exists_rank_eq_244 :
    ∃ P : Fin 4 → Fin 2 → K, Function.Injective P ∧ (firstJetMatrix P 4).rank = 12 :=
  exists_rank_eq_of_cert_rows 101 (by norm_num) pts244 cert244 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem exists_rank_eq_246 :
    ∃ P : Fin 6 → Fin 2 → K, Function.Injective P ∧ (firstJetMatrix P 4).rank = 15 :=
  exists_rank_eq_of_cert_cols 101 (by norm_num) pts246 cert246 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem exists_rank_eq_348 :
    ∃ P : Fin 8 → Fin 3 → K, Function.Injective P ∧ (firstJetMatrix P 4).rank = 32 :=
  exists_rank_eq_of_cert_rows 101 (by norm_num) pts348 cert348 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem exists_rank_eq_3410 :
    ∃ P : Fin 10 → Fin 3 → K, Function.Injective P ∧ (firstJetMatrix P 4).rank = 35 :=
  exists_rank_eq_of_cert_cols 101 (by norm_num) pts3410 cert3410 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem exists_rank_eq_4413 :
    ∃ P : Fin 13 → Fin 4 → K, Function.Injective P ∧ (firstJetMatrix P 4).rank = 65 :=
  exists_rank_eq_of_cert_rows 101 (by norm_num) pts4413 cert4413 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem exists_rank_eq_4415 :
    ∃ P : Fin 15 → Fin 4 → K, Function.Injective P ∧ (firstJetMatrix P 4).rank = 70 :=
  exists_rank_eq_of_cert_cols 101 (by norm_num) pts4415 cert4415 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Over every field of characteristic zero, for each listed quadruple `(r, d, q, ρ)` there are
`q` distinct points of `Kʳ` whose first-jet matrix in degree `d` has rank `ρ`. In every case
`ρ = min ((r + d).choose d) (q (r + 1))`: when `ρ = q (r + 1)` the values and first derivatives
at the points can be prescribed in degree at most `d`, and when `ρ = (r + d).choose d` no nonzero
polynomial of degree at most `d` vanishes together with its first derivatives at all of them. The
quartic counts and the cubic counts in four-space are the neighbours of the exceptional counts of
the Alexander–Hirschowitz theorem in degrees three and four; the cubic counts in the plane and in
three-space are small cases of the induction for cubics (Brambilla–Ottaviani, §§5, 6). -/
theorem exists_injective_rank_firstJetMatrix_eq_of_mem :
    ∀ t ∈ [(2, 3, 3, 9), (2, 3, 4, 10), (3, 3, 5, 20), (4, 3, 6, 30), (4, 3, 8, 35),
      (2, 4, 4, 12), (2, 4, 6, 15), (3, 4, 8, 32), (3, 4, 10, 35), (4, 4, 13, 65),
      (4, 4, 15, 70)],
      ∃ P : Fin t.2.2.1 → Fin t.1 → K,
        Function.Injective P ∧ (firstJetMatrix P t.2.1).rank = t.2.2.2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨exists_rank_eq_233, exists_rank_eq_234, exists_rank_eq_335, exists_rank_eq_436,
    exists_rank_eq_438, exists_rank_eq_244, exists_rank_eq_246, exists_rank_eq_348,
    exists_rank_eq_3410, exists_rank_eq_4413, exists_rank_eq_4415⟩

end TauCeti
