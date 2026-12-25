/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Partitions.JackContentSum
public import TauCeti.RingTheory.MvPolynomial.Symmetric.JackLaplaceBeltrami.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Discriminant
import TauCeti.RingTheory.MvPolynomial.Symmetric.JackLaplaceBeltrami.Alternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# The Schur polynomials are eigenfunctions of the Laplace–Beltrami operator at `α = 1`

At `α = 1`, Stanley's operator `D(α)` (`TauCeti.Jack.laplaceBeltrami`) multiplies the Schur
polynomial `s_λ` in `N` variables by a scalar:

`D(1) s_λ = (n(λ') - n(λ) + (N - 1) |λ|) s_λ`,

where `n(λ') - n(λ)` is the content sum `YoungDiagram.jackContentSum` of the diagram of `λ` at
`α = 1` (`TauCeti.Jack.laplaceBeltrami_one_apply_schurPoly`). When `λ` has more than `N` parts,
`s_λ = 0` in `N` variables and the identity says nothing about the scalar.

Suppose that `λ` has at most `N` parts. Then the scalar is the diagonal coefficient of `D(1)` on the
monomial symmetric polynomial `m_λ`
(`TauCeti.Jack.exists_sum_smul_msymm_eq_laplaceBeltrami_msymm`), and `s_λ` is `m_λ` plus a
combination of the `m_μ` with `μ` strictly dominated by `λ`. So `s_λ` is a monic triangular
eigenfunction of `D(1)`. This is the input for the identification `P_λ^(1) = s_λ` of the Jack
polynomials at `α = 1`, which needs in addition that the eigenvalue at `λ` differs from those at the
partitions that `λ` strictly dominates.

The proof, for `λ` with at most `N` parts, multiplies by the alternant `a_δ'` of the descending
staircase `δ' = (N - 1, …, 1, 0)`. On symmetric polynomials, `a_δ' · D(1) f` is
`H (a_δ' f) - (∑ⱼ (δ'ⱼ choose 2)) a_δ' f`
(`TauCeti.Jack.alternant_rev_mul_laplaceBeltrami_one_apply`), where `H = ∑ⱼ xⱼ² ∂ⱼ^(2)` multiplies
every alternant `a_β` by `∑ⱼ (βⱼ choose 2)`
(`TauCeti.sum_X_pow_mul_hasseDeriv_single_alternant`). Jacobi's bialternant formula, which needs the
bound on the number of parts, says that `s_λ a_δ'` is the alternant `a_{λ + δ'}`
(`TauCeti.diagramSchurPoly_mul_alternant`). So `a_δ' · D(1) s_λ` is
`∑ⱼ ((λⱼ + δ'ⱼ) choose 2) - ∑ⱼ (δ'ⱼ choose 2)` times `a_{λ + δ'}`. No denominators occur: `a_δ'` is
cancellable over every commutative ring.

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

/-- **The Schur polynomials are eigenfunctions of `D(1)`.** In `N` variables, Stanley's operator
`D(α)` at `α = 1` multiplies the Schur polynomial `s_λ` by `n(λ') - n(λ) + (N - 1) |λ|`, where
`n(λ') - n(λ)` is the content sum `YoungDiagram.jackContentSum` of `λ` at `α = 1`. When `λ` has more
than `N` parts, both sides vanish because `s_λ = 0`. -/
theorem laplaceBeltrami_one_apply_schurPoly (lam : n.Partition) :
    laplaceBeltrami 1 (schurPoly (Fin N) R lam) =
      ((ofPartition lam).jackContentSum 1 + (N - 1) * n : R) • schurPoly (Fin N) R lam := by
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
  -- The eigenvalue: `(λⱼ + δ'ⱼ choose 2) - (δ'ⱼ choose 2) = (λⱼ choose 2) + λⱼ δ'ⱼ`.
  have hn : ∑ j : Fin N, (μ.rowLen j : R) = n := by
    rw [← Nat.cast_sum, sum_fin_rowLen_ofPartition ((colLen_zero_ofPartition lam).symm.trans_le hμ)]
  have hδ (j : Fin N) : ((N - 1 - j : ℕ) : R) = N - 1 - j := by
    rw [Nat.cast_sub (Nat.le_sub_one_of_lt j.isLt), Nat.cast_pred j.pos]
  have hcross : ∑ j : Fin N, (μ.rowLen j : R) * ((N - 1 - j : ℕ) : R) =
      (N - 1) * n - ∑ j : Fin N, ((j : ℕ) * μ.rowLen j : R) := by
    rw [← hn, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by rw [hδ]; ring
  rw [jackContentSum_eq_sum_fin μ 1 hμ]
  simp only [betaNumber_def, hrev, Nat.add_choose_two]
  push_cast [sum_add_distrib]
  rw [hcross]
  ring

end TauCeti.Jack
