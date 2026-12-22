/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Fintype.Fin
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.Polynomial.GaussianBinomial.Subsets

/-!
# The principal specialization of `e_r`, `h_r` and `p_r`

The principal specialization `ps_(n,q)` evaluates a polynomial in the alphabet `Fin n` at the
geometric progression `(1, q, …, q^(n-1))`, for `q` in a commutative `R`-algebra `S`. This file
computes it on the elementary, complete homogeneous and power sum symmetric polynomials, in terms
of the Gaussian binomial coefficient `[n r]_q = TauCeti.gaussianBinomial q n r`:

* `TauCeti.aeval_pow_esymm`: `e_r(1, q, …, q^(n-1)) = q^(r choose 2) [n r]_q`, where
  `r choose 2 = r(r-1)/2`;
* `TauCeti.aeval_pow_hsymm`: `h_r(1, q, …, q^(n-1)) = [n + r - 1 r]_q`, with the subtraction of
  natural numbers, so that the empty alphabet `n = 0` is included;
* `TauCeti.aeval_pow_psum`: `p_r(1, q, …, q^(n-1)) = ∑_(i < n) q^(r i)`.

The identities are denominator-free and hold over every commutative semiring. At `q = 1`
(`TauCeti.gaussianBinomial_one`) the first two count the `r`-subsets and the `r`-multisets of an
`n`-set. The value of `e_r` is the subset form `TauCeti.gaussianBinomial_eq_sum_powersetCard` of the
Gaussian binomial, and the value of `h_r` is governed by its column recursion
`TauCeti.gaussianBinomial_add_succ_eq_sum`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2, Examples.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Section 7.8.
-/

public section

open Finset MvPolynomial

namespace TauCeti

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] (q : S)

/-- **The principal specialization of `e_r`**: `e_r(1, q, …, q^(n-1)) = q^(r choose 2) [n r]_q`,
with `r choose 2 = r(r-1)/2`. -/
theorem aeval_pow_esymm (n r : ℕ) :
    aeval (fun i : Fin n => q ^ (i : ℕ)) (esymm (Fin n) R r) =
      q ^ r.choose 2 * gaussianBinomial q n r := by
  rw [gaussianBinomial_eq_sum_powersetCard, mul_sum, ← Nat.Iio_eq_range,
    ← Fin.map_valEmbedding_univ, powersetCard_map, sum_map, esymm, map_sum]
  refine sum_congr rfl fun t ht => ?_
  have hmin : r.choose 2 ≤ ∑ j ∈ t, (j : ℕ) := by
    have h := (t.map Fin.valEmbedding).sum_range_card_le_sum
    rw [card_map, (mem_powersetCard.mp ht).2, sum_range_id, sum_map] at h
    simpa [Nat.choose_two_right] using h
  simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, sum_map, Fin.valEmbedding_apply,
    map_prod, aeval_X, ← pow_add, Nat.add_sub_cancel' hmin, prod_pow_eq_pow_sum]

/-- Splitting off the variable `1` and scaling the others by `q`:
`h_r(1, q, …, q^n) = ∑_(i ≤ r) q^i h_i(1, q, …, q^(n-1))`. -/
private theorem aeval_pow_hsymm_succ (n r : ℕ) :
    aeval (fun i : Fin (n + 1) => q ^ (i : ℕ)) (hsymm (Fin (n + 1)) R r) =
      ∑ i ∈ range (r + 1), q ^ i * aeval (fun i : Fin n => q ^ (i : ℕ)) (hsymm (Fin n) R i) := by
  have h : PowerSeries.mk (fun r => aeval (fun i : Fin (n + 1) => q ^ (i : ℕ))
      (hsymm (Fin (n + 1)) R r)) = PowerSeries.rescale q (PowerSeries.mk fun r =>
        aeval (fun i : Fin n => q ^ (i : ℕ)) (hsymm (Fin n) R r)) * PowerSeries.mk 1 := by
    rw [mk_aeval_hsymm_eq_prod_mk_pow, mk_aeval_hsymm_eq_prod_mk_pow, map_prod,
      Fin.prod_univ_succ, mul_comm]
    congr 1
    · refine prod_congr rfl fun i _ => ?_
      ext; simp [pow_succ', mul_pow]
    · ext; simp
  have h' := congrArg (PowerSeries.coeff r) h
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ fun i j => PowerSeries.coeff i _ * PowerSeries.coeff j _]
    at h'
  simpa only [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, Pi.one_apply, mul_one] using h'

/-- `h_r(1, q, …, q^n) = [n + r n]_q`. -/
private theorem aeval_pow_hsymm_succ_eq (n r : ℕ) :
    aeval (fun i : Fin (n + 1) => q ^ (i : ℕ)) (hsymm (Fin (n + 1)) R r) =
      gaussianBinomial q (n + r) n := by
  induction n generalizing r with
  | zero =>
    rw [aeval_pow_hsymm_succ, sum_eq_single_of_mem 0 (by simp) fun i _ hi => ?_]
    · simp
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      simp [hsymm]
  | succ n ih =>
    rw [aeval_pow_hsymm_succ, Nat.add_right_comm, add_comm n r, gaussianBinomial_add_succ_eq_sum]
    exact sum_congr rfl fun i _ => by rw [ih, add_comm n i]

/-- **The principal specialization of `h_r`**: `h_r(1, q, …, q^(n-1)) = [n + r - 1 r]_q`.

The subtraction is that of natural numbers. At `n = 0` it reads `h_0 = [0 0]_q = 1` and, for
`r ≥ 1`, `h_r = [r - 1 r]_q = 0` in the empty alphabet. -/
theorem aeval_pow_hsymm (n r : ℕ) :
    aeval (fun i : Fin n => q ^ (i : ℕ)) (hsymm (Fin n) R r) =
      gaussianBinomial q (n + r - 1) r := by
  rcases n with _ | n
  · rcases r with _ | r
    · simp
    · simp [hsymm, gaussianBinomial_eq_zero_of_lt]
  · rw [aeval_pow_hsymm_succ_eq, Nat.add_right_comm, Nat.add_sub_cancel,
      ← gaussianBinomial_symm q (Nat.le_add_right n r), Nat.add_sub_cancel_left]

/-- **The principal specialization of `p_r`**: `p_r(1, q, …, q^(n-1)) = ∑_(i < n) q^(r i)`. -/
theorem aeval_pow_psum (n r : ℕ) :
    aeval (fun i : Fin n => q ^ (i : ℕ)) (psum (Fin n) R r) = ∑ i ∈ range n, q ^ (r * i) := by
  simpa [psum, ← pow_mul, mul_comm] using Fin.sum_univ_eq_sum_range (fun i => q ^ (r * i)) n

end TauCeti
