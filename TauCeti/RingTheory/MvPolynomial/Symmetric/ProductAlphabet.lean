/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Data.Matrix.Marginals
import TauCeti.RingTheory.MvPolynomial.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Monomial
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary.Monomial

/-!
# Symmetric polynomials in the products of two alphabets count matrices

Let `x = (xᵢ)_{i ∈ σ}` and `y = (yⱼ)_{j ∈ τ}` be two finite alphabets. The degree-`n` terms of the
Cauchy kernel `∏_{i,j} (1 - xᵢ yⱼ)⁻¹` and of the dual Cauchy kernel `∏_{i,j} (1 + xᵢ yⱼ)`, where
`xᵢ yⱼ` has degree `1`, are the complete homogeneous and the elementary symmetric polynomials
`hₙ` and `eₙ` in the products `xᵢ yⱼ`. A monomial in the products is a matrix `A` of natural
numbers, the exponent of `xᵢ yⱼ` being the entry `A i j`, and in the letters `x` and `y` it is
`x^a y^b` for `a` the row sums and `b` the column sums of `A`. So the coefficient of `x^a y^b` in
`hₙ(xᵢ yⱼ)`, for `a` of total degree `n`, is the number of matrices of natural numbers with row
sums `a` and column sums `b`, and in `eₙ(xᵢ yⱼ)` it is the number of those with entries `0` and
`1`.

The matrices with prescribed margins do not depend on the finite alphabets, as long as these contain
the letters that occur: `Finsupp.marginsEquivMatrix` compares them with finitely supported matrices
over arbitrary index types, so the counts can be compared across alphabets, finite or infinite.

## Main results

* `TauCeti.coeff_sumElim_aeval_hsymm_prod`: the coefficients of `hₙ(xᵢ yⱼ)`.
* `TauCeti.coeff_sumElim_aeval_esymm_prod`: the coefficients of `eₙ(xᵢ yⱼ)`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Propositions 7.4.3 and 7.5.3.
* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 4.
* The two results are the counterparts, one degree at a time, of `prod_inv_one_sub_coeff` in
  `EnumerativeCombinatorics/SymmetricFunction/Cauchy/KernelProduct.lean` and of
  `zeroOneMatrixCount_eq_card_filter_finsetExp` in
  `EnumerativeCombinatorics/SymmetricFunction/Cauchy/DualKernelProduct.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics)
  (Colin Defant, Apache-2.0, commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`). The proofs here are
  different: they read the count off the coefficients of the products `∏ᵢ h_{aᵢ}` and `∏ᵢ e_{aᵢ}`.
-/

public section

open MvPolynomial Finset

namespace TauCeti

variable {σ τ R : Type*} [Fintype σ] [CommSemiring R]

/-- In a sum `∑_l x^l ∏ᵢ P_{lᵢ}(y)` over the exponent vectors `l` of total degree `n`, the
coefficient of `x^a y^b` is that of `y^b` in `∏ᵢ P_{aᵢ}`, if `a` has degree `n`. -/
private theorem coeff_sumElim_sum_finsuppAntidiag [DecidableEq σ] (P : ℕ → MvPolynomial τ R) (n : ℕ)
    (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    (∑ l ∈ finsuppAntidiag univ n, ∏ i, (X (Sum.inl i) : MvPolynomial (σ ⊕ τ) R) ^ l i *
        aeval (fun j => X (Sum.inr j)) (P (l i))).coeff (a.sumElim b) =
      if a.degree = n then (∏ i, P (a i)).coeff b else 0 := by
  have h (l : σ →₀ ℕ) : ∏ i, (X (Sum.inl i) : MvPolynomial (σ ⊕ τ) R) ^ l i *
      aeval (fun j => X (Sum.inr j)) (P (l i)) =
      rename Sum.inl (monomial l 1) * rename Sum.inr (∏ i, P (l i)) := by
    simp [prod_mul_distrib, monomial_eq, Finsupp.prod_fintype, rename_eq_aeval,
      Function.comp_def]
  simp_rw [h, coeff_sum, coeff_sumElim_rename_inl_mul_rename_inr, coeff_monomial, ite_mul, one_mul,
    zero_mul, sum_ite_eq, mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  simp

variable [Fintype τ]

/-- **The coefficients of the Cauchy kernel in two finite alphabets count matrices**: the
coefficient of `x^a y^b` in the complete homogeneous symmetric polynomial `hₙ` of the products
`xᵢ yⱼ` is the number, cast to `R`, of matrices of natural numbers with row sums `a` and column sums
`b`, if `a` has total degree `n`, and `0` otherwise. -/
theorem coeff_sumElim_aeval_hsymm_prod [DecidableEq σ] [DecidableEq τ] (n : ℕ) (a : σ →₀ ℕ)
    (b : τ →₀ ℕ) :
    (aeval (fun p : σ × τ => (X (Sum.inl p.1) * X (Sum.inr p.2) : MvPolynomial (σ ⊕ τ) R))
        (hsymm (σ × τ) R n)).coeff (a.sumElim b) =
      if a.degree = n then (Nat.card {A : Matrix σ τ ℕ // A.HasMarginals a b} : R) else 0 := by
  rw [aeval_hsymm_prod_eq_sum_finsuppAntidiag (fun i => X (Sum.inl i)) (fun j => X (Sum.inr j)),
    coeff_sumElim_sum_finsuppAntidiag, coeff_prod_hsymm, card_marginMatrices]

/-- **The coefficients of the dual Cauchy kernel in two finite alphabets count `0`-`1` matrices**:
the coefficient of `x^a y^b` in the elementary symmetric polynomial `eₙ` of the products `xᵢ yⱼ` is
the number, cast to `R`, of matrices with entries `0` and `1`, row sums `a` and column sums `b`, if
`a` has total degree `n`, and `0` otherwise. -/
theorem coeff_sumElim_aeval_esymm_prod (n : ℕ) (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    (aeval (fun p : σ × τ => (X (Sum.inl p.1) * X (Sum.inr p.2) : MvPolynomial (σ ⊕ τ) R))
        (esymm (σ × τ) R n)).coeff (a.sumElim b) =
      if a.degree = n then
        (Nat.card {A : Matrix σ τ ℕ // A.HasMarginals a b ∧ ∀ i j, A i j ≤ 1} : R) else 0 := by
  classical
  -- Exchange the two alphabets, to group the products by the letters of the first.
  rw [← rename_esymm (τ × σ) R n (Equiv.prodComm τ σ), aeval_rename]
  simp only [Function.comp_def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    mul_comm (X (Sum.inl _))]
  rw [aeval_esymm_prod_eq_sum_finsuppAntidiag (fun j => X (Sum.inr j)) (fun i => X (Sum.inl i)),
    coeff_sumElim_sum_finsuppAntidiag, coeff_prod_esymm, natCard_hasMarginals_and_le_one]

end TauCeti
