/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Nullstellensatz

/-!
# Products of linear polynomials `X i - C t`

For a finite set `s` of variables and finite sets `T i` of constants, the polynomial
`∏ i ∈ s, ∏ t ∈ T i, (X i - C t)` has total degree at most `∑ i ∈ s, #(T i)` and coefficient `1`
at the monomial `∏ i ∈ s, X i ^ #(T i)`. These are the degree and leading-coefficient computations
behind applications of the Combinatorial Nullstellensatz to grids. We also bound the total degree
of an affine-linear polynomial `∑ i ∈ s, C (a i) * X i - C b`.

## Main results

* `MvPolynomial.coeff_prod_prod_X_sub_C`: the coefficient at `∑ i ∈ s, #(T i) • single i 1`
  is `1`.
* `MvPolynomial.totalDegree_prod_prod_X_sub_C_le`: the total degree is at most `∑ i ∈ s, #(T i)`.
* `MvPolynomial.totalDegree_sum_C_mul_X_sub_C_le`: an affine-linear polynomial has total degree
  at most `1`.
-/

public section

open Finset

namespace MvPolynomial

variable {σ R : Type*} [CommRing R]

/-- The product of the linear polynomials `X i - C t`, over `i ∈ s` and `t ∈ T i`, has
coefficient `1` at the monomial `∏ i ∈ s, X i ^ #(T i)`. -/
theorem coeff_prod_prod_X_sub_C (s : Finset σ) (T : σ → Finset R) :
    (∏ i ∈ s, ∏ t ∈ T i, (X i - C t : MvPolynomial σ R)).coeff
      (∑ i ∈ s, #(T i) • Finsupp.single i 1) = 1 := by
  nontriviality R
  let _ : LinearOrder σ := WellOrderingRel.isWellOrder.linearOrder
  let m : MonomialOrder σ := MonomialOrder.lex
  -- The single-coordinate calculations `hmonic` and `hdeg` adapt Mathlib's private lemmas
  -- `Alon.monic_P` and `Alon.degree_P` in `Mathlib.Combinatorics.Nullstellensatz`.
  have hmonic (i : σ) : m.Monic (∏ t ∈ T i, (X i - C t : MvPolynomial σ R)) :=
    MonomialOrder.Monic.prod fun t _ ↦ m.monic_X_sub_C i t
  have hdeg (i : σ) :
      m.degree (∏ t ∈ T i, (X i - C t : MvPolynomial σ R)) = #(T i) • Finsupp.single i 1 := by
    rw [m.degree_prod_of_regular fun t _ ↦ by
      rw [(m.monic_X_sub_C i t).leadingCoeff_eq_one]; exact isRegular_one]
    simp [m.degree_X_sub_C]
  simp_rw [← hdeg, m.coeff_prod_sum_degree, fun i ↦ (hmonic i).leadingCoeff_eq_one,
    prod_const_one]

/-- The product of the linear polynomials `X i - C t`, over `i ∈ s` and `t ∈ T i`, has total
degree at most `∑ i ∈ s, #(T i)`. -/
theorem totalDegree_prod_prod_X_sub_C_le (s : Finset σ) (T : σ → Finset R) :
    (∏ i ∈ s, ∏ t ∈ T i, (X i - C t : MvPolynomial σ R)).totalDegree ≤ ∑ i ∈ s, #(T i) := by
  cases subsingleton_or_nontrivial R with
  | inl _ => simp [Subsingleton.elim (∏ i ∈ s, ∏ t ∈ T i, (X i - C t : MvPolynomial σ R)) 0]
  | inr _ =>
    refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ ↦ ?_)
    refine (totalDegree_finsetProd _ _).trans ?_
    exact (sum_le_sum fun t _ ↦ (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le).trans
      (by simp)

/-- The affine-linear polynomial `∑ i ∈ s, C (a i) * X i - C b` has total degree at most `1`. -/
theorem totalDegree_sum_C_mul_X_sub_C_le (s : Finset σ) (a : σ → R) (b : R) :
    (∑ i ∈ s, C (a i) * X i - C b : MvPolynomial σ R).totalDegree ≤ 1 := by
  refine (totalDegree_sub_C_le _ _).trans (totalDegree_finsetSum_le fun i _ ↦ ?_)
  rw [C_mul_X_eq_monomial]
  exact (totalDegree_monomial_le _ _).trans (by simp)

end MvPolynomial
