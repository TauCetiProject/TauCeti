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
# Double points of plane sextics at the critical counts

Plane polynomials of degree at most `6` form a space of dimension `28`, and a double point of the
plane imposes `3` conditions on them, so the critical counts of double points for plane sextics
are `⌊28 / 3⌋ = 9` and `⌈28 / 3⌉ = 10`. In Brambilla and Ottaviani's proof that general double
points of the projective plane impose independent conditions in every degree `d ≥ 5`, a defective
critical count forces a curve of degree `ℓ` with `2ℓ ≤ d` through all the points, and the
resulting numerical bound leaves only the sextics; these are settled by an explicit
configuration at each of the two critical counts.

This file proves these two cases in affine first-jet form: over every field `K` of characteristic
zero, there are `9` distinct points of `K²` whose first-jet matrix in degree `6` has rank
`27 = 9 * 3`, so that values and first derivatives at them can be prescribed arbitrarily in
degree at most `6`, and `10` distinct points of `K²` whose first-jet matrix in degree `6` has
rank `28`, so that no nonzero polynomial of degree at most `6` is singular at all of them. In
both cases the rank is `min 28 (3 q)`, the largest rank the matrix can have
(`TauCeti.rank_firstJetMatrix_le`).

At `9` points the rank cannot exceed `27`: the nine points lie on a curve `C = 0` of degree at
most `3`, and `C²` is singular at all of them. At `10` points the configuration must avoid every
cubic.

The points have natural coordinates at most `3`. Their first-jet matrix `A` has natural entries,
and the bound `ρ ≤ rank A` is witnessed modulo the prime `101`: a square submatrix of `A` of size
`ρ` is invertible over `ZMod 101`, so `A` has rank exactly `ρ` over every field of characteristic
zero (`TauCeti.rank_firstJetMatrix_eq_of_isUnit_submatrix`). The submatrix keeps all the jet rows
at `9` points and all the monomial columns at `10` points.

The pivot columns and the inverse modulo `101` of the submatrix are computed by the unverified
row reduction `TauCeti.InverseCertificate.compute`; only the identity `C * B = 1` between the
packed matrices of the inverse `C` and the submatrix `B`, checked by `decide +kernel`, enters the
proofs, through `TauCeti.JetCertificate.exists_rank_eq_of_cert_rows` and
`TauCeti.JetCertificate.exists_rank_eq_of_cert_cols`.

## Main results

* `TauCeti.exists_injective_rank_firstJetMatrix_six_eq_of_mem`: at `q = 9` and `q = 10` points
  of the plane, some distinct configuration has first-jet rank `min 28 (3 q)` in degree `6`.

## References

* M. C. Brambilla, G. Ottaviani, *On the Alexander–Hirschowitz theorem*, J. Pure Appl. Algebra
  212 (2008), no. 5, 1229–1251, §2, proof of Theorem 2.4.
-/

public section

namespace TauCeti

open MvPolynomial JetCertificate

/-- The prime modulo which the certificates are checked. -/
private instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

/-! ### The configurations -/

section Configurations

/- Each configuration is a list of points of `ℕ²`. Its certificate is the row reduction modulo
`101` of the first-jet matrix in degree `6`, or of its transpose when there are more conditions
than monomials. The certificates are evaluated by the kernel inside `decide +kernel`. -/

private def pts269 : List (List ℕ) :=
  [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [1, 3], [2, 3], [3, 0], [3, 2]]

private def cert269 : List ℕ × List (List ℕ) :=
  InverseCertificate.compute 101 27 28 (table 9 2 6 (by norm_num) pts269)

private def pts2610 : List (List ℕ) :=
  [[0, 0], [0, 2], [1, 0], [1, 2], [2, 0], [2, 1], [2, 3], [3, 0], [3, 2], [3, 3]]

private def cert2610 : List ℕ × List (List ℕ) :=
  InverseCertificate.compute 101 28 30 (fun c ρ ↦ table 10 2 6 (by norm_num) pts2610 ρ c)

end Configurations

variable {K : Type*} [Field K] [CharZero K]

/-! ### The configurations attain the maximal rank -/

private theorem exists_rank_eq_269 :
    ∃ P : Fin 9 → Fin 2 → K, Function.Injective P ∧ (firstJetMatrix P 6).rank = 27 :=
  exists_rank_eq_of_cert_rows 101 (by norm_num) pts269 cert269 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem exists_rank_eq_2610 :
    ∃ P : Fin 10 → Fin 2 → K, Function.Injective P ∧ (firstJetMatrix P 6).rank = 28 :=
  exists_rank_eq_of_cert_cols 101 (by norm_num) pts2610 cert2610 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Over every field of characteristic zero, at each of the two critical counts `q = 9` and
`q = 10` of double points for plane sextics, there are `q` distinct points of `K²` whose first-jet
matrix in degree `6` has the maximal rank `min 28 (3 q)`. At `9` points the values and first
derivatives can be prescribed arbitrarily in degree at most `6`; at `10` points no nonzero
polynomial of degree at most `6` vanishes together with its first derivatives at all of them
(Brambilla–Ottaviani, §2, proof of Theorem 2.4). -/
theorem exists_injective_rank_firstJetMatrix_six_eq_of_mem :
    ∀ q ∈ [9, 10], ∃ P : Fin q → Fin 2 → K,
      Function.Injective P ∧ (firstJetMatrix P 6).rank = min 28 (3 * q) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨exists_rank_eq_269, exists_rank_eq_2610⟩

end TauCeti
