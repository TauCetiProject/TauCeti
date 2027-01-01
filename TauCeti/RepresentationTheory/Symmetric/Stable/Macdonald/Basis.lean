/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.Macdonald.SelfAdjoint
public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Eigenpolynomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Stable
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.LinearAlgebra.Basis.MaxSupport
import TauCeti.LinearAlgebra.Eigenspace.TriangularEigenvector

/-!
# The Macdonald symmetric functions `P_λ(q, t)`

Let `R` be a commutative domain, `q ∈ R` and `t` a unit of `R`. For a partition `λ` of `n`, the
Macdonald symmetric function `P_λ = P_λ(q, t)` is the symmetric function of degree `n`

`P_λ = m_λ + ∑_{μ ◁ λ} c_{λμ} m_μ`,

monic in the monomial symmetric function `m_λ` with only strictly dominance-lower terms, that is an
eigenvector of Macdonald's operator `E` (`TauCeti.Macdonald.stableDifference`). It exists and is
unique as soon as the diagonal coefficients of `E` separate `λ` by units from the partitions that it
strictly dominates. The diagonal coefficient at `m_λ` is `t^{-n}` times the eigenvalue
`∑_i q^{λ_i} t^{n-1-i}` of Macdonald's first difference operator `D_n^1` in `n` variables
(`TauCeti.Macdonald.eigenvalue`) minus a constant independent of `λ`, so differences of diagonal
coefficients are `t^{-n}` times differences of eigenvalues, and the condition is stated through
these. For uniqueness alone it is enough that these differences are nonzero. Under the separation by
units the member of `P_λ` in `N` variables is the Macdonald polynomial of `λ` in `N`
variables, the unique joint eigenvector of the operators `D_N^r` of the form `∑_ν c_ν m_ν` with
`c_λ = 1` and `c_ν = 0` unless `λ` dominates `ν`; it has the term `m_λ` when `λ` has at most `N`
parts, and is zero exactly when `λ` has more than `N` parts. If the condition holds for all
partitions `λ` of `n`, then the `P_λ` form a basis of the symmetric functions of degree `n`.

Over a field of characteristic zero in which neither `q` nor `t` is a root of unity, `P_λ` and `P_μ`
are orthogonal for the `(q, t)`-scalar product `TauCeti.SymmetricFunction.macdonaldHallInner` as
soon as the eigenvalues of `D_n^1` at `λ` and `μ` are different. If these eigenvalues are pairwise
distinct for the partitions of `n`, then moreover `⟨P_λ, P_λ⟩_(q,t) ≠ 0`, and the `P_λ` are the only
family of monic dominance-triangular symmetric functions with this orthogonality, which is
Macdonald's definition of `P_λ`.

All these conditions hold when `q` and `t` are algebraically independent over `ℚ`, for instance in
`ℚ(q, t)`: the eigenvalues are pairwise distinct by `TauCeti.Macdonald.eigenvalue_one_injective`,
which implies the separation by units over a field
(`TauCeti.Macdonald.isUnit_eigenvalue_one_sub_of_strictlyDominates`), and a transcendental element
is not a root of unity by `Transcendental.pow_ne_one`.

For the least partition `(1ⁿ)` the triangularity condition is empty, and `P_{(1ⁿ)} = e_n` for all
`q` and `t`.

## Main definitions

* `TauCeti.Macdonald.stableMacdonaldP q t λ`: the Macdonald symmetric function `P_λ(q, t)`. It is
  the unitriangular eigenvector `Module.Basis.triangularEigenvector` of `E` for the monomial basis;
  for special parameters for which no monic dominance-triangular eigenvector of `E` exists it is
  `0`, and where several exist (for instance at `q = 1`, where `E = 0`) it is an unspecified choice
  among them.
* `TauCeti.Macdonald.stableMacdonaldPBasis`: the basis of the symmetric functions of degree `n`
  formed by the `P_λ`, when the eigenvalues separate all comparable partitions by units.

## Main results

* `TauCeti.Macdonald.stableMsymmBasis_repr_stableMacdonaldP_eq_zero`,
  `TauCeti.Macdonald.stableDifference_stableMacdonaldP`: for arbitrary parameters, `P_λ` is
  dominance-triangular and an eigenvector of `E`.
* `TauCeti.Macdonald.stableMsymmBasis_repr_stableMacdonaldP_self`: when the eigenvalues of `D_n^1`
  separate `λ` by units from the partitions that it strictly dominates (`hsep`), `P_λ` is monic.
* `TauCeti.Macdonald.eq_stableMacdonaldP`: these properties characterize `P_λ` as soon as the
  eigenvalue of `D_n^1` at `λ` differs from those at the partitions that `λ` strictly dominates.
* `TauCeti.Macdonald.stableMacdonaldP_spec`, `TauCeti.Macdonald.stableMacdonaldP_eq_zero`: for
  arbitrary parameters, `P_λ` is monic, dominance-triangular and an eigenvector of `E` as soon as
  some symmetric function is, and `P_λ = 0` otherwise.
* `TauCeti.Macdonald.stableSymmetricProj_stableMacdonaldP_eq_zero`,
  `TauCeti.Macdonald.difference_one_stableSymmetricProj_stableMacdonaldP`: for arbitrary parameters,
  `P_λ` vanishes in `N` variables when `λ` has more than `N` parts, and its member in `N` variables
  is an eigenvector of `D_N^1`.
* `TauCeti.Macdonald.stableMacdonaldP_ones`: `P_{(1ⁿ)} = e_n`.
* `TauCeti.Macdonald.stableSymmetricProj_stableMacdonaldP_eq_zero_iff`: under the hypothesis
  `hsep`, `P_λ` vanishes in `N` variables exactly when `λ` has more than `N` parts.
* `TauCeti.Macdonald.eq_stableSymmetricProj_stableMacdonaldP`,
  `TauCeti.Macdonald.eq_stableSymmetricProj_stableMacdonaldP_iff`,
  `TauCeti.Macdonald.difference_stableSymmetricProj_stableMacdonaldP`: under the hypothesis `hsep`,
  the member of `P_λ` in `N` variables is the Macdonald polynomial, with eigenvalue
  `e_r(q^{λ_0} t^{N-1}, …, q^{λ_{N-1}})` for `D_N^r`.
* `TauCeti.Macdonald.stableSymmetricMap_stableMacdonaldP`: under the hypothesis `hsep`, `P_λ` is
  compatible with a change of coefficients.
  `TauCeti.Macdonald.stableSymmetricMap_stableMacdonaldP_of_isLocalHom` is the case where the
  separation is checked after a local homomorphism to a field.
* `TauCeti.Macdonald.macdonaldHallInner_of_stableMacdonaldP_of_stableMacdonaldP_of_ne`: over a field
  of characteristic zero in which neither `q` nor `t` is a root of unity, `P_λ` and `P_μ` are
  orthogonal for the `(q, t)`-scalar product when the eigenvalues at `λ` and `μ` are different.
* `TauCeti.Macdonald.macdonaldHallInner_of_stableMacdonaldP_of_stableMacdonaldP_self_ne_zero`: if
  moreover the eigenvalues of `D_n^1` are pairwise distinct, the `P_λ` have nonzero norms.
* `TauCeti.Macdonald.macdonaldHallInner_of_of_stableMacdonaldP`: under the same hypotheses,
  `⟨x, P_ν⟩_(q,t)` is the coordinate of `x` at `P_ν` in the Macdonald basis times
  `⟨P_ν, P_ν⟩_(q,t)`.
* `TauCeti.Macdonald.eq_stableMacdonaldP_of_macdonaldHallInner_eq_zero`: under the same
  hypotheses, monic dominance-triangular symmetric functions `f λ` with `⟨f λ, f μ⟩_(q,t) = 0`
  whenever `λ` strictly dominates `μ` are the `P_λ`.

## Proof

The operator `E` is triangular on the monomial basis for the dominance order
(`TauCeti.Macdonald.stableMsymmBasis_repr_stableDifference_stableMsymm_eq_zero`). So there is at
most one unitriangular eigenvector at `λ` when its diagonal coefficient is different from those at
the partitions that `λ` strictly dominates, and it exists, as `Module.Basis.triangularEigenvector`,
when these differences are units. The member of `P_λ` in `N` variables is an eigenvector of `D_N^1`
of the form `∑_ν c_ν m_ν` with `c_λ = 1` and `c_ν = 0` unless `λ` dominates `ν`
(`TauCeti.Macdonald.difference_one_stableSymmetricProj_of_stableDifference_eq_smul`), which
determines the Macdonald polynomial
(`TauCeti.Macdonald.existsUnique_macdonald_of_forall_exists_isUnit_sub`). Orthogonality is the
self-adjointness of `D_n^1` for the `(q, t)`-scalar product
(`TauCeti.Macdonald.macdonaldHallInner_eq_zero_of_difference_eq_mul`), and the norms are nonzero
because that form is nondegenerate and the `P_λ` form an orthogonal basis. For the
characterization by orthogonality, the coordinates of `f λ - P_λ` in the basis of the `P_μ` are
shown to vanish, by induction on `λ` upwards in the dominance order, assuming `f ν = P_ν` for all
`ν` strictly dominated by `λ`: at the lexicographically last `μ` where such a coordinate is nonzero,
it is also the coordinate at `m_μ`, so `λ` strictly dominates `μ`, and then it is the scalar product
with `P_μ = f μ` divided by the norm of `P_μ`, which is `0`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §4, (4.7), p. 322, for the characterization of `P_λ` by triangularity and
  orthogonality, and pp. 321–324 for its construction as an eigenfunction of `E` and its
  restriction to finitely many variables.
-/

public section

open Finset MvPolynomial YoungDiagram TauCeti.SymmetricFunction
open scoped TauCeti.DominanceOrder

-- For partitions, `μ ≤ ν` is by definition `ν.Dominates μ`
-- (`TauCeti.DominanceOrder.partition_le_iff`); both forms are used below.
namespace TauCeti.Macdonald

variable {n : ℕ}

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Macdonald's operator `E` is triangular on the monomial basis, for the dominance order. -/
private theorem repr_stableDifference_eq_zero (q : R) (t : Rˣ) (ν μ : n.Partition) (h : ¬ μ ≤ ν) :
    (stableMsymmBasis R n).repr (stableDifference q t n (stableMsymmBasis R n ν)) μ = 0 := by
  rw [stableMsymmBasis_apply]
  exact stableMsymmBasis_repr_stableDifference_stableMsymm_eq_zero q t h

/-- The diagonal coefficients of `E` separate `λ` by units from the partitions that it strictly
dominates when the eigenvalues of `D_n^1` do. -/
private theorem isUnit_repr_stableDifference_sub {q : R} {t : Rˣ} {lam : n.Partition}
    (hsep : ∀ ν, lam.StrictlyDominates ν →
      IsUnit (eigenvalue q (t : R) n 1 lam - eigenvalue q (t : R) n 1 ν)) (ν : n.Partition)
    (hν : ν < lam) :
    IsUnit ((stableMsymmBasis R n).repr (stableDifference q t n (stableMsymmBasis R n lam)) lam -
      (stableMsymmBasis R n).repr (stableDifference q t n (stableMsymmBasis R n ν)) ν) := by
  rw [stableMsymmBasis_apply, stableMsymmBasis_apply,
    stableMsymmBasis_repr_stableDifference_stableMsymm_self_sub]
  exact ((t⁻¹).isUnit.pow n).mul (hsep ν (Nat.Partition.strictlyDominates_iff_lt.2 hν))

/-- **The Macdonald symmetric function** `P_λ(q, t)` of a partition `λ` of `n`, for `q ∈ R` and a
unit `t` of a commutative domain `R`: the symmetric function `m_λ + ∑_{μ ◁ λ} c_{λμ} m_μ` of degree
`n` that is an eigenvector of Macdonald's operator `E`.

It exists and is characterized by these properties as soon as the eigenvalues of `D_n^1` separate
`λ` by units from the partitions that it strictly dominates
(`TauCeti.Macdonald.stableMsymmBasis_repr_stableMacdonaldP_self`), for instance over a field in
which `q` and `t` are algebraically independent. If the eigenvalues only differ, it is still unique
whenever it exists (`TauCeti.Macdonald.eq_stableMacdonaldP`). For special parameters for which no
such eigenvector exists, it is `0`. When such eigenvectors exist but are not unique, as at `q = 1`
where `E = 0`, it is an unspecified choice among them
(`TauCeti.Macdonald.stableMacdonaldP_spec`, `TauCeti.Macdonald.stableMacdonaldP_eq_zero`).
Agreement with the classical `P_λ(q, t)` is guaranteed under the separation hypothesis and can
fail without it. -/
noncomputable def stableMacdonaldP (q : R) (t : Rˣ) (lam : n.Partition) :
    stableSymmetricSubmodule R n :=
  (stableMsymmBasis R n).triangularEigenvector (stableDifference q t n) lam

/-- **`P_λ` is an eigenvector of Macdonald's operator `E`**, with eigenvalue the diagonal
coefficient `∑_{i < n} (q^{λ_i} - 1) t^{-(i+1)}` of `E` at `m_λ`. This holds for arbitrary
parameters, trivially so when `P_λ = 0`. -/
theorem stableDifference_stableMacdonaldP (q : R) (t : Rˣ) (lam : n.Partition) :
    stableDifference q t n (stableMacdonaldP q t lam) =
      (∑ i ∈ range n, (q ^ (ofPartition lam).rowLen i - 1) * (↑t⁻¹ : R) ^ (i + 1)) •
        stableMacdonaldP q t lam := by
  rw [← stableMsymmBasis_repr_stableDifference_stableMsymm_self, ← stableMsymmBasis_apply]
  exact (stableMsymmBasis R n).apply_triangularEigenvector _
    fun ν hν ↦ repr_stableDifference_eq_zero q t ν lam hν.not_ge

/-- **`P_λ` for arbitrary parameters, when some monic triangular eigenvector exists**: if some
symmetric function of degree `n` is monic in `m_λ`, dominance-triangular and an eigenvector of
Macdonald's operator `E`, then so is `P_λ`, with eigenvalue the diagonal coefficient
`∑_{i < n} (q^{λ_i} - 1) t^{-(i+1)}` of `E` at `m_λ`. No separation hypothesis is needed, but
`P_λ` need not be the only such symmetric function. -/
theorem stableMacdonaldP_spec {q : R} {t : Rˣ} {lam : n.Partition}
    (h : ∃ f : stableSymmetricSubmodule R n, (stableMsymmBasis R n).repr f lam = 1 ∧
      (∀ μ, (stableMsymmBasis R n).repr f μ ≠ 0 → lam.Dominates μ) ∧
      ∃ c : R, stableDifference q t n f = c • f) :
    (stableMsymmBasis R n).repr (stableMacdonaldP q t lam) lam = 1 ∧
      (∀ μ, ¬ lam.Dominates μ → (stableMsymmBasis R n).repr (stableMacdonaldP q t lam) μ = 0) ∧
      stableDifference q t n (stableMacdonaldP q t lam) =
        (∑ i ∈ range n, (q ^ (ofPartition lam).rowLen i - 1) * (↑t⁻¹ : R) ^ (i + 1)) •
          stableMacdonaldP q t lam := by
  obtain ⟨h1, h2, -⟩ := Module.Basis.triangularEigenvector_spec h
  exact ⟨h1, fun μ ↦ not_imp_comm.1 (h2 μ), stableDifference_stableMacdonaldP q t lam⟩

/-- **`P_λ` is `0` when no monic triangular eigenvector exists**: if no symmetric function of
degree `n` is monic in `m_λ`, dominance-triangular and an eigenvector of Macdonald's operator `E`,
then `P_λ = 0`. -/
theorem stableMacdonaldP_eq_zero {q : R} {t : Rˣ} {lam : n.Partition}
    (h : ¬ ∃ f : stableSymmetricSubmodule R n, (stableMsymmBasis R n).repr f lam = 1 ∧
      (∀ μ, (stableMsymmBasis R n).repr f μ ≠ 0 → lam.Dominates μ) ∧
      ∃ c : R, stableDifference q t n f = c • f) :
    stableMacdonaldP q t lam = 0 :=
  Module.Basis.triangularEigenvector_eq_zero h

/-- **`P_λ` is dominance-triangular**: its coordinate at `m_μ` vanishes unless `λ` dominates `μ`.
This holds for arbitrary parameters, trivially so when `P_λ = 0`. -/
theorem stableMsymmBasis_repr_stableMacdonaldP_eq_zero (q : R) (t : Rˣ) {lam μ : n.Partition}
    (h : ¬ lam.Dominates μ) :
    (stableMsymmBasis R n).repr (stableMacdonaldP q t lam) μ = 0 :=
  (stableMsymmBasis R n).repr_triangularEigenvector_of_not_le _ h

/-- **`P_λ` is `0` or monic in `m_λ`**, for arbitrary parameters. -/
theorem stableMacdonaldP_eq_zero_or_repr_self_eq_one (q : R) (t : Rˣ) (lam : n.Partition) :
    stableMacdonaldP q t lam = 0 ∨
      (stableMsymmBasis R n).repr (stableMacdonaldP q t lam) lam = 1 :=
  (stableMsymmBasis R n).triangularEigenvector_eq_zero_or_repr_self_eq_one _ lam

/-- **`P_λ` vanishes in `N` variables when `λ` has more than `N` parts**, for arbitrary parameters.
See `TauCeti.Macdonald.stableSymmetricProj_stableMacdonaldP_eq_zero_iff` for the converse. -/
theorem stableSymmetricProj_stableMacdonaldP_eq_zero (q : R) (t : Rˣ) {lam : n.Partition} {N : ℕ}
    (hN : N < lam.parts.card) : stableSymmetricProj R n N (stableMacdonaldP q t lam) = 0 :=
  stableSymmetricProj_eq_zero_of_dominates
    (fun _ ↦ not_imp_comm.1 (stableMsymmBasis_repr_stableMacdonaldP_eq_zero q t)) hN

/-- If the member of `P_λ` in `N` variables is an eigenvector of `D_N^r`, then its eigenvalue is
`eigenvalue q t N r λ`, for arbitrary parameters. -/
private theorem difference_stableSymmetricProj_stableMacdonaldP_of_exists {q : R} {t : Rˣ}
    {lam : n.Partition} {N r : ℕ}
    (he : ∃ e : R, difference q (t : R) r
        (stableSymmetricProj R n N (stableMacdonaldP q t lam) : MvPolynomial (Fin N) R) =
      algebraMap R _ e * algebraMap _ _
        (stableSymmetricProj R n N (stableMacdonaldP q t lam) : MvPolynomial (Fin N) R)) :
    difference q (t : R) r
        (stableSymmetricProj R n N (stableMacdonaldP q t lam) : MvPolynomial (Fin N) R) =
      algebraMap R _ (eigenvalue q (t : R) N r lam) * algebraMap _ _
        (stableSymmetricProj R n N (stableMacdonaldP q t lam) : MvPolynomial (Fin N) R) := by
  by_cases hN : lam.parts.card ≤ N
  swap
  · simp [stableSymmetricProj_stableMacdonaldP_eq_zero q t (not_le.1 hN)]
  obtain h0 | h1 := stableMacdonaldP_eq_zero_or_repr_self_eq_one q t lam
  · simp [h0]
  obtain ⟨e, he⟩ := he
  rw [coe_stableSymmetricProj_eq_sum_smul_msymm] at he ⊢
  rwa [← eq_eigenvalue_of_difference_sum_smul_msymm_eq_mul hN h1
    (fun ν ↦ not_imp_comm.1 (stableMsymmBasis_repr_stableMacdonaldP_eq_zero q t)) he]

/-- **The members of `P_λ` are eigenvectors of Macdonald's first difference operator**: the member
of `P_λ` in `N` variables is an eigenvector of `D_N^1` with eigenvalue
`∑_{i < N} q^{λ_i} t^{N-1-i}`. This holds for arbitrary parameters, trivially so when `P_λ = 0`. See
`TauCeti.Macdonald.difference_stableSymmetricProj_stableMacdonaldP` for the operators `D_N^r`. -/
theorem difference_one_stableSymmetricProj_stableMacdonaldP (q : R) (t : Rˣ) (lam : n.Partition)
    (N : ℕ) :
    difference q (t : R) 1
        (stableSymmetricProj R n N (stableMacdonaldP q t lam) : MvPolynomial (Fin N) R) =
      algebraMap R _ (eigenvalue q (t : R) N 1 lam) * algebraMap _ _
        (stableSymmetricProj R n N (stableMacdonaldP q t lam) : MvPolynomial (Fin N) R) :=
  difference_stableSymmetricProj_stableMacdonaldP_of_exists
    ⟨_, difference_one_stableSymmetricProj_of_stableDifference_eq_smul N
      (stableDifference_stableMacdonaldP q t lam)⟩

/-- **Uniqueness of `P_λ`**: when the eigenvalue of `D_n^1` at `λ` differs from those at the
partitions that `λ` strictly dominates, a symmetric function of degree `n` that is monic in `m_λ`,
dominance-triangular, and an eigenvector of Macdonald's operator `E` for some eigenvalue, is `P_λ`.
The differences need not be units, since the eigenvector is given. -/
theorem eq_stableMacdonaldP {q : R} {t : Rˣ} {lam : n.Partition}
    (hsep : ∀ ν, lam.StrictlyDominates ν →
      eigenvalue q (t : R) n 1 lam ≠ eigenvalue q (t : R) n 1 ν)
    {f : stableSymmetricSubmodule R n} {c : R}
    (hf : (stableMsymmBasis R n).repr f lam = 1)
    (hdom : ∀ μ, (stableMsymmBasis R n).repr f μ ≠ 0 → lam.Dominates μ)
    (hE : stableDifference q t n f = c • f) : f = stableMacdonaldP q t lam := by
  refine (stableMsymmBasis R n).eq_triangularEigenvector _
    (fun ν _ ↦ repr_stableDifference_eq_zero q t ν) (fun ν hν ↦ ?_) hf hdom hE
  rw [stableMsymmBasis_apply, stableMsymmBasis_apply,
    stableMsymmBasis_repr_stableDifference_stableMsymm_self_sub]
  exact (IsRegular.of_ne_zero (mul_ne_zero ((t⁻¹).isUnit.pow n).ne_zero
    (sub_ne_zero.2 (hsep ν (Nat.Partition.strictlyDominates_iff_lt.2 hν))))).left

variable {q : R} {t : Rˣ} {lam : n.Partition}
  (hsep : ∀ ν, lam.StrictlyDominates ν →
    IsUnit (eigenvalue q (t : R) n 1 lam - eigenvalue q (t : R) n 1 ν))
include hsep

/-- **`P_λ` is monic in `m_λ`**, when the eigenvalues of `D_n^1` separate `λ` by units from the
partitions that it strictly dominates. -/
theorem stableMsymmBasis_repr_stableMacdonaldP_self :
    (stableMsymmBasis R n).repr (stableMacdonaldP q t lam) lam = 1 :=
  (stableMsymmBasis R n).repr_triangularEigenvector_self _
    (fun ν _ ↦ repr_stableDifference_eq_zero q t ν)
    (isUnit_repr_stableDifference_sub hsep)

/-- **`P_λ` vanishes in `N` variables exactly when `λ` has more than `N` parts**, when the
eigenvalues of `D_n^1` separate `λ` by units from the partitions that it strictly dominates. -/
theorem stableSymmetricProj_stableMacdonaldP_eq_zero_iff (N : ℕ) :
    stableSymmetricProj R n N (stableMacdonaldP q t lam) = 0 ↔ N < lam.parts.card :=
  stableSymmetricProj_eq_zero_iff_of_dominates
    (by simp [stableMsymmBasis_repr_stableMacdonaldP_self hsep])
    (fun _ ↦ not_imp_comm.1 (stableMsymmBasis_repr_stableMacdonaldP_eq_zero q t)) N

omit [IsDomain R] in
/-- The separation hypothesis in `n` variables implies the one in `N` variables. -/
private theorem isUnit_eigenvalue_one_sub {N : ℕ} {ν : n.Partition} (hν : ν.parts.card ≤ N)
    (h : lam.StrictlyDominates ν) :
    IsUnit (eigenvalue q (t : R) N 1 lam - eigenvalue q (t : R) N 1 ν) :=
  (isUnit_eigenvalue_one_sub_iff t.isUnit
    ((Nat.Partition.strictlyDominates_iff.1 h).1.card_parts_le.trans hν) hν
    lam.card_parts_le ν.card_parts_le).2 (hsep ν h)

/-- **`D_N^1` alone characterizes the members of `P_λ`**: when the eigenvalues of `D_n^1` separate
`λ` by units from the partitions that it strictly dominates, a polynomial in `N` variables of the
form `∑_ν c_ν m_ν` with `c_λ = 1` and `c_ν = 0` unless `λ` dominates `ν`, that is an eigenvector of
`D_N^1`, is the member of `P_λ` in `N` variables. -/
theorem eq_stableSymmetricProj_stableMacdonaldP {N : ℕ} {P : MvPolynomial (Fin N) R}
    (hP : ∃ c : n.Partition → R, c lam = 1 ∧ (∀ ν, c ν ≠ 0 → lam.Dominates ν) ∧
      P = ∑ ν, c ν • msymm (Fin N) R ν)
    (he : ∃ e : R, difference q (t : R) 1 P = algebraMap R _ e * algebraMap _ _ P) :
    P = stableSymmetricProj R n N (stableMacdonaldP q t lam) :=
  (existsUnique_macdonald_of_forall_exists_isUnit_sub (S := {1}) fun _ hν h ↦
    ⟨1, rfl, isUnit_eigenvalue_one_sub hsep hν h⟩).unique ⟨hP, by simpa using he⟩
      ⟨⟨_, stableMsymmBasis_repr_stableMacdonaldP_self hsep,
        fun _ ↦ not_imp_comm.1 (stableMsymmBasis_repr_stableMacdonaldP_eq_zero q t),
        coe_stableSymmetricProj_eq_sum_smul_msymm N _⟩,
      by simpa using ⟨_, difference_one_stableSymmetricProj_stableMacdonaldP q t lam N⟩⟩

/-- **The members of `P_λ` are the Macdonald polynomials**: when the eigenvalues of `D_n^1` separate
`λ` by units from the partitions that it strictly dominates, a polynomial in `N` variables is the
member of the Macdonald symmetric function `P_λ` in `N` variables exactly when it is the Macdonald
polynomial of `λ`: of the form `∑_ν c_ν m_ν` with `c_λ = 1` and `c_ν = 0` unless `λ` dominates `ν`,
and an eigenvector of every difference operator `D_N^r`. -/
theorem eq_stableSymmetricProj_stableMacdonaldP_iff (N : ℕ) {P : MvPolynomial (Fin N) R} :
    P = stableSymmetricProj R n N (stableMacdonaldP q t lam) ↔
      (∃ c : n.Partition → R, c lam = 1 ∧ (∀ ν, c ν ≠ 0 → lam.Dominates ν) ∧
          P = ∑ ν, c ν • msymm (Fin N) R ν) ∧
        ∀ r, ∃ e : R, difference q (t : R) r P = algebraMap R _ e * algebraMap _ _ P := by
  refine ⟨fun hP ↦ ?_, fun hP ↦ eq_stableSymmetricProj_stableMacdonaldP hsep hP.1 (hP.2 1)⟩
  -- The joint eigenvector of all the `D_N^r` is one of `D_N^1`, so it is the member of `P_λ`.
  obtain ⟨Q, ⟨hQ, hQe⟩, -⟩ := existsUnique_macdonald_of_forall_exists_isUnit_sub (S := Set.univ)
    fun _ hν h ↦ ⟨1, Set.mem_univ _, isUnit_eigenvalue_one_sub hsep hν h⟩
  rw [hP, ← eq_stableSymmetricProj_stableMacdonaldP hsep hQ (hQe 1 trivial)]
  exact ⟨hQ, fun r ↦ hQe r trivial⟩

/-- **The members of `P_λ` are joint eigenvectors of Macdonald's difference operators**: when the
eigenvalues of `D_n^1` separate `λ` by units from the partitions that it strictly dominates, the
member of `P_λ` in `N` variables is an eigenvector of `D_N^r` with eigenvalue
`e_r(q^{λ_0} t^{N-1}, q^{λ_1} t^{N-2}, …, q^{λ_{N-1}})`. -/
theorem difference_stableSymmetricProj_stableMacdonaldP (N r : ℕ) :
    difference q (t : R) r
        (stableSymmetricProj R n N (stableMacdonaldP q t lam) : MvPolynomial (Fin N) R) =
      algebraMap R _ (eigenvalue q (t : R) N r lam) * algebraMap _ _
        (stableSymmetricProj R n N (stableMacdonaldP q t lam) : MvPolynomial (Fin N) R) :=
  difference_stableSymmetricProj_stableMacdonaldP_of_exists
    (((eq_stableSymmetricProj_stableMacdonaldP_iff hsep N).1 rfl).2 r)

/-- **Changing the coefficients sends `P_λ(q, t)` to `P_λ(φ q, φ t)`**, for a homomorphism `φ` of
domains that need not be injective, when the eigenvalues of `D_n^1` separate `λ` by units from the
partitions that it strictly dominates. -/
theorem stableSymmetricMap_stableMacdonaldP {S : Type*} [CommRing S] [IsDomain S] (φ : R →+* S) :
    stableSymmetricMap φ n (stableMacdonaldP q t lam) =
      stableMacdonaldP (φ q) (Units.map φ t) lam :=
  (stableMsymmBasis R n).map_triangularEigenvector _
    (fun ν _ ↦ repr_stableDifference_eq_zero q t ν) (stableMsymmBasis S n) _
    (fun ν ↦ by simp) (stableSymmetricMap_stableDifference φ q t)
    (isUnit_repr_stableDifference_sub hsep)

omit hsep in
/-- **Changing the coefficients of `P_λ(q, t)`, with the separation checked at a specialization**:
let `ψ` be a local homomorphism from `R` to a field such that at `ψ q, ψ t` the eigenvalue of
`D_n^1` at `λ` differs from those at the partitions that `λ` strictly dominates. Then every
homomorphism `φ` from `R` to a domain, for instance `ψ` or the inclusion of `R` in its fraction
field, sends `P_λ(q, t)` to `P_λ(φ q, φ t)`. -/
theorem stableSymmetricMap_stableMacdonaldP_of_isLocalHom {S k : Type*} [CommRing S] [IsDomain S]
    [Field k] (ψ : R →+* k) [IsLocalHom ψ]
    (hψ : ∀ ν, lam.StrictlyDominates ν →
      eigenvalue (ψ q) (ψ t) n 1 lam ≠ eigenvalue (ψ q) (ψ t) n 1 ν) (φ : R →+* S) :
    stableSymmetricMap φ n (stableMacdonaldP q t lam) =
      stableMacdonaldP (φ q) (Units.map φ t) lam :=
  stableSymmetricMap_stableMacdonaldP (fun ν hν ↦
    (isUnit_eigenvalue_sub_map_iff ψ).1 (sub_ne_zero.2 (hψ ν hν)).isUnit) φ

end Domain

section Ones

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **The Macdonald function of the column `(1ⁿ)` is the elementary symmetric function**:
`P_{(1ⁿ)}(q, t) = e_n` for all `q` and `t`, since `(1ⁿ)` dominates no other partition. -/
@[simp]
theorem stableMacdonaldP_ones (q : R) (t : Rˣ) (n : ℕ) :
    stableMacdonaldP q t (Nat.Partition.ones n) = stableEsymm R n := by
  rw [stableMacdonaldP, (stableMsymmBasis R n).triangularEigenvector_of_isMin _
    (repr_stableDifference_eq_zero q t _)
    fun _ h ↦ (Nat.Partition.ones_dominates_iff.1 h).ge,
    stableMsymmBasis_apply, stableMsymm_ones]

end Ones

section Basis

variable {R : Type*} [CommRing R] [IsDomain R] {q : R} {t : Rˣ}
  (hsep : ∀ lam ν : n.Partition, lam.StrictlyDominates ν →
    IsUnit (eigenvalue q (t : R) n 1 lam - eigenvalue q (t : R) n 1 ν))

/-- **The Macdonald basis** of the symmetric functions of degree `n`: the Macdonald functions `P_λ`
for all partitions `λ` of `n` form a basis when the eigenvalues of `D_n^1` separate all comparable
partitions by units. The basis vectors are read off by
`TauCeti.Macdonald.stableMacdonaldPBasis_apply`. -/
noncomputable def stableMacdonaldPBasis :
    Module.Basis n.Partition R (stableSymmetricSubmodule R n) :=
  (stableMsymmBasis R n).triangularEigenbasis _ (repr_stableDifference_eq_zero q t)
    fun ν lam h ↦ isUnit_repr_stableDifference_sub (hsep lam) ν h

/-- **The vectors of the Macdonald basis are the Macdonald functions `P_λ`.** -/
@[simp]
theorem stableMacdonaldPBasis_apply (lam : n.Partition) :
    stableMacdonaldPBasis hsep lam = stableMacdonaldP q t lam :=
  (stableMsymmBasis R n).triangularEigenbasis_apply ..

end Basis

section Field

variable {K : Type*} [Field K] {q : K} {t : Kˣ}

variable [CharZero K] (hq : ∀ k, 0 < k → q ^ k ≠ 1) (ht : ∀ k, 0 < k → (t : K) ^ k ≠ 1)
include hq ht

/-- **The Macdonald functions are orthogonal for the `(q, t)`-scalar product**: over a field of
characteristic zero in which neither `q` nor `t` is a root of unity, `⟨P_λ, P_μ⟩_(q,t) = 0` for
partitions `λ` and `μ` of `n` at which the eigenvalues of `D_n^1` are different. -/
theorem macdonaldHallInner_of_stableMacdonaldP_of_stableMacdonaldP_of_ne {lam μ : n.Partition}
    (h : eigenvalue q (t : K) n 1 lam ≠ eigenvalue q (t : K) n 1 μ) :
    macdonaldHallInner K q t (DirectSum.of _ n (stableMacdonaldP q t lam))
      (DirectSum.of _ n (stableMacdonaldP q t μ)) = 0 :=
  macdonaldHallInner_eq_zero_of_difference_eq_mul le_rfl hq ht h
    (difference_one_stableSymmetricProj_stableMacdonaldP q t lam n)
    (difference_one_stableSymmetricProj_stableMacdonaldP q t μ n)

variable (hinj : Function.Injective (eigenvalue q (t : K) n 1 : n.Partition → K))
include hinj

/-- **Coordinates in the Macdonald basis by pairing**: over a field of characteristic zero in which
neither `q` nor `t` is a root of unity and the eigenvalues of `D_n^1` are pairwise distinct, pairing
a symmetric function `x` of degree `n` with `P_ν` reads off the coordinate of `x` at `P_ν` in the
Macdonald basis, times the norm of `P_ν`: `⟨x, P_ν⟩_(q,t) = [P_ν] x · ⟨P_ν, P_ν⟩_(q,t)`. -/
theorem macdonaldHallInner_of_of_stableMacdonaldP (x : stableSymmetricSubmodule K n)
    (ν : n.Partition) :
    macdonaldHallInner K q t (DirectSum.of _ n x) (DirectSum.of _ n (stableMacdonaldP q t ν)) =
      (stableMacdonaldPBasis (isUnit_eigenvalue_one_sub_of_strictlyDominates hinj)).repr x ν *
        macdonaldHallInner K q t (DirectSum.of _ n (stableMacdonaldP q t ν))
          (DirectSum.of _ n (stableMacdonaldP q t ν)) := by
  set B := stableMacdonaldPBasis (isUnit_eigenvalue_one_sub_of_strictlyDominates hinj)
  conv_lhs => rw [← B.sum_repr x]
  rw [map_sum, map_sum, LinearMap.sum_apply, sum_eq_single ν (fun ρ _ hρ ↦ by
    rw [DirectSum.of_smul, map_smul, LinearMap.smul_apply, stableMacdonaldPBasis_apply,
      macdonaldHallInner_of_stableMacdonaldP_of_stableMacdonaldP_of_ne hq ht (hinj.ne hρ),
      smul_zero])
    (by simp), DirectSum.of_smul, map_smul, LinearMap.smul_apply, stableMacdonaldPBasis_apply,
    smul_eq_mul]

/-- **The norms of the Macdonald functions are nonzero**: over a field of characteristic zero in
which neither `q` nor `t` is a root of unity and the eigenvalues of `D_n^1` are pairwise distinct,
`⟨P_λ, P_λ⟩_(q,t) ≠ 0`. So `b_λ = ⟨P_λ, P_λ⟩_(q,t)⁻¹` is defined. -/
theorem macdonaldHallInner_of_stableMacdonaldP_of_stableMacdonaldP_self_ne_zero
    (lam : n.Partition) :
    macdonaldHallInner K q t (DirectSum.of _ n (stableMacdonaldP q t lam))
      (DirectSum.of _ n (stableMacdonaldP q t lam)) ≠ 0 := by
  -- The `P_μ` are an orthogonal basis for the scalar product in degree `n`, which is nondegenerate.
  have h := LinearMap.IsOrthoᵢ.not_isOrtho_basis_self_of_separatingLeft
    (v := stableMacdonaldPBasis (isUnit_eigenvalue_one_sub_of_strictlyDominates hinj))
    (LinearMap.isOrthoᵢ_def.2 fun μ ν hμν ↦ by
      simpa [DirectSum.lof_eq_of] using
        macdonaldHallInner_of_stableMacdonaldP_of_stableMacdonaldP_of_ne hq ht (hinj.ne hμν))
    (nondegenerate_macdonaldHallInner_compl₁₂_lof hq ht n).1 lam
  simpa [DirectSum.lof_eq_of] using h

/-- **The Macdonald functions are characterized by triangularity and orthogonality**: over a field
of characteristic zero in which neither `q` nor `t` is a root of unity and the eigenvalues of
`D_n^1` are pairwise distinct, let `f λ` be, for each partition `λ` of `n`, a symmetric function of
the form `m_λ + ∑_{μ ◁ λ} c_{λμ} m_μ`, such that `⟨f λ, f μ⟩_(q,t) = 0` whenever `λ` strictly
dominates `μ`. Then `f λ = P_λ` for every `λ`. -/
theorem eq_stableMacdonaldP_of_macdonaldHallInner_eq_zero
    {f : n.Partition → stableSymmetricSubmodule K n}
    (hf : ∀ lam, (stableMsymmBasis K n).repr (f lam) lam = 1)
    (hdom : ∀ lam μ, (stableMsymmBasis K n).repr (f lam) μ ≠ 0 → lam.Dominates μ)
    (horth : ∀ lam μ, lam.StrictlyDominates μ →
      macdonaldHallInner K q t (DirectSum.of _ n (f lam)) (DirectSum.of _ n (f μ)) = 0)
    (lam : n.Partition) : f lam = stableMacdonaldP q t lam := by
  have hsep := isUnit_eigenvalue_one_sub_of_strictlyDominates hinj
  set B := stableMacdonaldPBasis hsep
  -- Induction on `λ` upwards in the dominance order, assuming `f ν = P_ν` for all `ν` strictly
  -- dominated by `λ`.
  induction lam using WellFoundedLT.induction with | _ lam ih
  set d := f lam - stableMacdonaldP q t lam with hd_def
  -- The monomial coordinates of `d` live on the partitions strictly dominated by `λ`.
  have hd (ν : n.Partition) (h : (stableMsymmBasis K n).repr d ν ≠ 0) :
      lam.StrictlyDominates ν := by
    refine Nat.Partition.strictlyDominates_iff.2 ⟨by_contra fun hn ↦ h ?_, fun he ↦ h ?_⟩
    · rw [hd_def, map_sub (stableMsymmBasis K n).repr, sub_apply, not_imp_comm.1 (hdom lam ν) hn,
        stableMsymmBasis_repr_stableMacdonaldP_eq_zero q t hn, sub_zero]
    · rw [← he, hd_def, map_sub (stableMsymmBasis K n).repr, sub_apply, hf,
        stableMsymmBasis_repr_stableMacdonaldP_self (hsep lam), sub_self]
  suffices B.repr d = 0 from sub_eq_zero.1 (B.repr.map_eq_zero_iff.1 this)
  by_contra hne
  -- The lexicographically last coordinate of `d` at a `P_ν` is also its coordinate at `m_ν`.
  obtain ⟨ν, hν0, hm⟩ : ∃ ν, B.repr d ν ≠ 0 ∧ (stableMsymmBasis K n).repr d ν = B.repr d ν := by
    open scoped TauCeti.PartitionLex in
    obtain ⟨ν, hν0, hν⟩ := B.exists_repr_ne_zero_and_apply_eq_smul (stableMsymmBasis K n).coord
      (fun ν ρ hρ ↦ by
        rw [stableMacdonaldPBasis_apply, Module.Basis.coord_apply]
        exact stableMsymmBasis_repr_stableMacdonaldP_eq_zero q t fun h ↦
          not_lt.2 (Nat.Partition.lex_le_of_dominates h) hρ)
      (B.repr.map_ne_zero_iff.1 hne)
    refine ⟨ν, hν0, ?_⟩
    simpa [B, stableMsymmBasis_repr_stableMacdonaldP_self (hsep ν)] using hν
  have hlν := hd ν (hm ▸ hν0)
  have hlt : ν < lam := Nat.Partition.strictlyDominates_iff_lt.1 hlν
  -- So `λ` strictly dominates `ν`, and `d` is orthogonal to `f ν = P_ν`.
  have hdν : macdonaldHallInner K q t (DirectSum.of _ n d)
      (DirectSum.of _ n (stableMacdonaldP q t ν)) = 0 := by
    rw [hd_def, map_sub (DirectSum.of (fun i ↦ stableSymmetricSubmodule K i) n),
      map_sub (macdonaldHallInner K q t), LinearMap.sub_apply,
      ← ih ν hlt, horth lam ν hlν, ih ν hlt,
      macdonaldHallInner_of_stableMacdonaldP_of_stableMacdonaldP_of_ne hq ht
        (hinj.ne (Nat.Partition.strictlyDominates_iff.1 hlν).2), sub_zero]
  have h0 := macdonaldHallInner_of_of_stableMacdonaldP hq ht hinj d ν
  rw [hdν, eq_comm, mul_eq_zero] at h0
  exact h0.elim hν0
    (macdonaldHallInner_of_stableMacdonaldP_of_stableMacdonaldP_self_ne_zero hq ht hinj ν)

end Field

end TauCeti.Macdonald
