/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.JackLaplaceBeltrami.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Discriminant
import TauCeti.RingTheory.MvPolynomial.Symmetric.JackLaplaceBeltrami.Alternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.PDeriv
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# The Schur polynomials are eigenfunctions of the Laplace–Beltrami operator at `α = 1`

At `α = 1`, Stanley's operator `D(α)` (`TauCeti.Jack.laplaceBeltrami`) multiplies the Schur
polynomial `s_λ` in `N` variables by a scalar:

`D(1) s_λ = (n(λ') - n(λ) + (N - 1) |λ|) s_λ`,

written here as `(∑ᵢ (λᵢ choose 2) + ∑ᵢ (N - 1 - i) λᵢ) s_λ` with the rows `i < N` numbered from `0`
(`TauCeti.Jack.laplaceBeltrami_one_apply_schurPoly`). This scalar is the diagonal coefficient of
`D(1)` on the monomial symmetric polynomial `m_λ`
(`TauCeti.Jack.exists_sum_smul_msymm_eq_laplaceBeltrami_msymm`). As `s_λ` is also `m_λ` plus a
combination of the `m_μ` with `μ` dominated by `λ`, it is a monic triangular eigenfunction of
`D(1)`. This is the input for the identification `P_λ^(1) = s_λ` of the Jack polynomials at
`α = 1`, which needs in addition that the eigenvalue at `λ` differs from those at the partitions
that `λ` strictly dominates.

The proof multiplies by a Vandermonde alternant. On symmetric polynomials, `a_δ · D(1) f` is
`H (a_δ f) - (∑ⱼ (j choose 2)) a_δ f`
(`TauCeti.Jack.alternant_mul_laplaceBeltrami_one_apply`), where `H = ∑ⱼ xⱼ² ∂ⱼ^(2)` multiplies
every alternant `a_β` by `∑ⱼ (βⱼ choose 2)`
(`TauCeti.sum_X_pow_mul_hasseDeriv_single_alternant`). For the descending staircase
`δ' = (N - 1, …, 1, 0)`, whose alternant is `± a_δ`, Jacobi's bialternant formula says that
`s_λ a_δ'` is the alternant `a_{λ + δ'}` (`TauCeti.diagramSchurPoly_mul_alternant`). So
`a_δ' · D(1) s_λ` is `∑ⱼ ((λⱼ + δ'ⱼ) choose 2) - ∑ⱼ (δ'ⱼ choose 2)` times `a_{λ + δ'}`. No
denominators occur: `a_δ'` is cancellable over every commutative ring.

## References

* R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77
  (1989), 76–115, §3, for the operator `D(α)`, its eigenvalue `α n(λ') - n(λ) + (N - 1) |λ|`, and
  the case `α = 1` of the Schur functions.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §10, for `P_λ^(1) = s_λ`, and Chapter I, §3, for the bialternant formula.
-/

public section

open MvPolynomial Finset YoungDiagram

namespace TauCeti.Jack

variable {R : Type*} [CommRing R] {n N : ℕ}

/-- The alternant form of `D(1)` (`TauCeti.Jack.alternant_mul_laplaceBeltrami_one_apply`) for the
descending staircase `δ'ⱼ = N - 1 - j` of the bialternant formula, whose alternant is `± a_δ`. -/
private theorem alternant_rev_mul_laplaceBeltrami_one_apply {f : MvPolynomial (Fin N) R}
    (hf : f.IsSymmetric) :
    TauCeti.alternant (Fin N) R (fun j ↦ (Fin.rev j : ℕ)) * laplaceBeltrami 1 f =
      ∑ j, X j ^ 2 * hasseDeriv (Finsupp.single j 2)
          (TauCeti.alternant (Fin N) R (fun j ↦ (Fin.rev j : ℕ)) * f) -
        (∑ j : Fin N, (Fin.rev j : ℕ).choose 2) •
          (TauCeti.alternant (Fin N) R (fun j ↦ (Fin.rev j : ℕ)) * f) := by
  have hδ : ∑ j : Fin N, (Fin.rev j : ℕ).choose 2 = ∑ j : Fin N, (j : ℕ).choose 2 :=
    Equiv.sum_comp Fin.revPerm fun j ↦ (j : ℕ).choose 2
  rw [hδ, TauCeti.alternant_rev_fin_val_eq_sign_smul, smul_mul_assoc, smul_mul_assoc,
    alternant_mul_laplaceBeltrami_one_apply hf]
  simp only [Units.smul_def, map_zsmul, mul_smul_comm, smul_sum, smul_sub,
    smul_comm _ (∑ j : Fin N, (j : ℕ).choose 2)]

/-- **The Schur polynomials are eigenfunctions of `D(1)`.** In `N` variables, Stanley's operator
`D(α)` at `α = 1` multiplies the Schur polynomial `s_λ` by `∑ᵢ (λᵢ choose 2) + ∑ᵢ (N - 1 - i) λᵢ`,
where `λᵢ` is the `i`-th largest part of `λ` (zero beyond the number of parts) and `i` runs over
`0, …, N - 1`. This is `n(λ') - n(λ) + (N - 1) |λ|` when `λ`
has at most `N` parts; otherwise `s_λ = 0`. -/
theorem laplaceBeltrami_one_apply_schurPoly (lam : n.Partition) :
    laplaceBeltrami 1 (schurPoly (Fin N) R lam) =
      (∑ i : Fin N, (((ofPartition lam).rowLen i).choose 2 : R) +
        ∑ i : Fin N, ((N - 1 - i : ℕ) * (ofPartition lam).rowLen i : R)) •
        schurPoly (Fin N) R lam := by
  set μ := ofPartition lam
  have hs : schurPoly (Fin N) R lam = diagramSchurPoly N R μ := by
    simpa using schurPoly_fin_toPartition (R := R) N (card_ofPartition lam)
  rw [hs]
  by_cases hμ : μ.colLen 0 ≤ N
  swap
  · rw [diagramSchurPoly_eq_zero_of_lt_colLen (not_le.1 hμ), map_zero, smul_zero]
  have hrev (j : Fin N) : (Fin.rev j : ℕ) = N - 1 - j := by
    rw [Fin.val_rev]
    omega
  -- Jacobi's bialternant formula: `a_δ' s_λ = a_{λ + δ'}`.
  have hbi : TauCeti.alternant (Fin N) R (fun j ↦ (Fin.rev j : ℕ)) * diagramSchurPoly N R μ =
      TauCeti.alternant (Fin N) R fun j ↦ μ.betaNumber N j := by
    simp only [hrev]
    rw [mul_comm, diagramSchurPoly_mul_alternant N μ hμ]
  -- Cancel the alternant `a_δ'`, which is regular over every commutative ring.
  refine (TauCeti.isRegular_alternant_rev_fin_val (R := R) (n := N)).left ?_
  beta_reduce
  rw [alternant_rev_mul_laplaceBeltrami_one_apply (isSymmetric_diagramSchurPoly N R μ),
    mul_smul_comm, hbi, sum_X_pow_mul_hasseDeriv_single_alternant, ← Nat.cast_smul_eq_nsmul R,
    ← Nat.cast_smul_eq_nsmul R, ← sub_smul]
  congr 1
  simp only [betaNumber_def, hrev, Nat.add_choose_two]
  push_cast [sum_add_distrib]
  rw [sum_congr rfl fun (j : Fin N) _ ↦ mul_comm ((μ.rowLen j : ℕ) : R) ((N - 1 - j : ℕ) : R)]
  ring

end TauCeti.Jack
