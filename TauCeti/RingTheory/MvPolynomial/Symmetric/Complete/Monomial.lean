/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.NatMatrixCount
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HsymmPart
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial

/-!
# The complete homogeneous symmetric polynomials in the monomial basis

For a partition `μ` of `n`, the product `h_μ = h_{μ₁} ⋯ h_{μ_k}` of complete homogeneous symmetric
polynomials expands in the monomial symmetric polynomials as

`h_μ = ∑_ν N_{μν} m_ν`,

where `N_{μν}` (`Nat.Partition.natMatrixCount`) is the number of matrices of natural numbers whose
row sums are the parts of `μ` and whose column sums are the parts of `ν`. In each factor `h_{μᵢ}`
choose a monomial of degree `μᵢ`; recording its exponents as the `i`-th row of a matrix, the
product of the chosen monomials is `x^e` exactly when the column sums of the matrix are `e`
(`TauCeti.coeff_prod_hsymm`). This is the expansion in every finite alphabet, over every
commutative semiring.

Comparing with the expansion through the Schur polynomials, `h_μ = ∑_ξ K_{ξμ} s_ξ` and
`s_ξ = ∑_ν K_{ξν} m_ν`, gives `N_{μν} = ∑_ξ K_{ξμ} K_{ξν}`
(`Nat.Partition.natMatrixCount_eq_sum_kostkaNumber_mul`), the numerical shadow of the
Robinson–Schensted–Knuth correspondence between matrices of natural numbers and pairs of
semistandard tableaux of the same shape.

## Main results

* `TauCeti.coeff_prod_hsymm`: the coefficient of `x^e` in `h_{r₁} ⋯ h_{r_k}` counts the matrices of
  natural numbers with row sums `r` and column sums `e`.
* `TauCeti.hsymmPart_eq_prod_hsymm_rowLen`: `h_μ` is the product of the `h_{μᵢ}` over the rows of
  the Young diagram of `μ`.
* `Nat.Partition.natMatrixCount_eq_sum_kostkaNumber_mul`: `N_{μν} = ∑_ξ K_{ξμ} K_{ξν}`.
* `TauCeti.hsymmPart_eq_sum_natMatrixCount_smul_msymm`: **`h_μ = ∑_ν N_{μν} m_ν`**.
* `TauCeti.coeff_hsymmPart_eq_natMatrixCount`: the coefficient of `h_μ` at any monomial `x^e` of
  degree `n` is `N_{μν}` for the partition `ν` of the exponents of `e`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 6: the transition matrix from the `h_μ` to the `m_ν` and its factorization through the
  Kostka matrix.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Proposition 7.5.1.
-/

public section

open MvPolynomial Finset

namespace TauCeti

open YoungDiagram (ofPartition)

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R] {n : ℕ}

/-- **The coefficients of a product of complete homogeneous symmetric polynomials count matrices**:
the coefficient of `x^e` in `h_{r₁} ⋯ h_{r_k}` is the number of matrices of natural numbers whose
`i`-th row sums to `rᵢ` (a row in the antidiagonal `Finset.piAntidiag` of `rᵢ`) and whose column
sums are the exponents of `e`. -/
theorem coeff_prod_hsymm {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℕ) (e : σ →₀ ℕ) :
    (∏ i, hsymm σ R (r i)).coeff e =
      #{A ∈ Fintype.piFinset fun i => piAntidiag univ (r i) | ∀ j, ∑ i, A i j = e j} := by
  simp_rw [hsymm_eq_sum_piAntidiag R, prod_univ_sum, coeff_sum, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [prod_comm]
  simp_rw [prod_pow_eq_pow_sum]
  rw [coeff_prod_X_pow, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine if_congr ?_ rfl rfl
  simp [Finsupp.ext_iff, eq_comm]

/-- **`h_μ` as a product over rows**: the product of the complete homogeneous symmetric
polynomials of the parts of `μ` is the product of the `h_{μᵢ}` over the rows of the Young diagram
of `μ`, one row for each part. -/
theorem hsymmPart_eq_prod_hsymm_rowLen (μ : n.Partition) :
    hsymmPart σ R μ = ∏ i : Fin μ.parts.card, hsymm σ R ((ofPartition μ).rowLen i) := by
  set l := (ofPartition μ).rowLens with hl
  have hlen : l.length = μ.parts.card := by
    rw [hl, YoungDiagram.length_rowLens, YoungDiagram.colLen_zero_ofPartition]
  rw [← Fintype.prod_equiv (finCongr hlen) (fun i => hsymm σ R l[i.val]) _ fun i => by
    rw [finCongr_apply, Fin.val_cast, ← YoungDiagram.getD_rowLens]
    exact congrArg (hsymm σ R) (List.getD_eq_getElem _ _ _).symm]
  rw [Fin.prod_univ_fun_getElem, hsymmPart, hl, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.sort_eq]

/-- The coefficient of `h_μ` at the monomial `x^ν` whose exponents are the parts of `ν`, in the
alphabet with one letter per part of `ν`, is `N_{μν}`. -/
private theorem coeff_hsymmPart_rowLenWeight (μ ν : n.Partition) :
    (hsymmPart (Fin ν.parts.card) R μ).coeff (rowLenWeight ν.parts.card (ofPartition ν)) =
      μ.natMatrixCount ν := by
  rw [hsymmPart_eq_prod_hsymm_rowLen, coeff_prod_hsymm, Nat.Partition.natMatrixCount_eq_card]
  simp only [rowLenWeight_apply]

/-- **`N_{μν} = ∑_ξ K_{ξμ} K_{ξν}`**: the number of matrices of natural numbers with margins `μ`
and `ν` is the number of pairs of semistandard tableaux of a common shape, with contents `μ` and
`ν`. -/
theorem _root_.Nat.Partition.natMatrixCount_eq_sum_kostkaNumber_mul (μ ν : n.Partition) :
    μ.natMatrixCount ν = ∑ ξ : n.Partition, kostkaNumber ξ μ * kostkaNumber ξ ν := by
  have hd := degree_rowLenWeight_ofPartition ν le_rfl
  have h := coeff_hsymmPart_rowLenWeight (R := ℕ) μ ν
  rw [Nat.cast_id] at h
  rw [← h, hsymmPart_eq_sum_kostkaNumber_smul_schurPoly, coeff_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, coeff_schurPoly_eq_kostkaNumber ℕ ξ hd,
    weightPartition_rowLenWeight ν le_rfl, Nat.cast_id, Nat.cast_id, smul_eq_mul]

variable (σ R) in
/-- **The monomial expansion of `h_μ`**: `h_μ = ∑_ν N_{μν} m_ν`, the coefficients being the
numbers of matrices of natural numbers with row sums the parts of `μ` and column sums the parts of
`ν`. The sum runs over every partition of `n`: those with more parts than the alphabet has letters
contribute nothing, their monomial symmetric polynomial vanishing there. -/
theorem hsymmPart_eq_sum_natMatrixCount_smul_msymm (μ : n.Partition) :
    hsymmPart σ R μ = ∑ ν : n.Partition, (μ.natMatrixCount ν : R) • msymm σ R ν := by
  simp_rw [hsymmPart_eq_sum_kostkaNumber_smul_schurPoly σ μ,
    schurPoly_eq_sum_kostkaNumber_smul_msymm R, smul_sum, smul_smul,
    Nat.Partition.natMatrixCount_eq_sum_kostkaNumber_mul, Nat.cast_sum, Nat.cast_mul, sum_smul]
  exact sum_comm

/-- **The coefficients of `h_μ` are the numbers `N_{μν}`**: the coefficient of `h_μ` at a monomial
`x^e` of degree `n` is `N_{μν}` for the partition `ν` of the exponents of `e`. -/
theorem coeff_hsymmPart_eq_natMatrixCount (μ : n.Partition) {e : σ →₀ ℕ} (he : e.degree = n) :
    (hsymmPart σ R μ).coeff e = μ.natMatrixCount (weightPartition e he) := by
  simp_rw [hsymmPart_eq_sum_natMatrixCount_smul_msymm σ R μ, coeff_sum,
    AddMonoidAlgebra.coeff_smul_apply, coeff_msymm R _ he, smul_eq_mul, mul_ite, mul_one,
    mul_zero, sum_ite_eq, mem_univ, ite_true]

end TauCeti
