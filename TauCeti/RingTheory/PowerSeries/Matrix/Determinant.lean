/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.Algebra.BigOperators.Finset.Fiber.SumLowerBound

/-!
# Coefficients and order of a determinant of power series

Let `N` be a square matrix of size `L` with entries in `R⟦X⟧`. The determinant is multilinear in
the columns, so its coefficient of order `d` is the sum, over the ways `l` of writing `d` as a sum
`∑ j, l j` of one order per column, of the determinant of the matrix whose column `j` consists of
the coefficients of order `l j` of column `j` of `N` (`PowerSeries.coeff_det`).

Over an integral domain, suppose that the matrix `N.map (coeff k)` of the coefficients of order
`k` has rank at most `h` for every `k`. A term of the sum above vanishes when more than `h`
columns use the same order `k`, because these columns are then columns of `N.map (coeff k)` and
are linearly dependent. In a surviving term each order is used at most `h` times, so
`d = ∑ j, l j ≥ ∑ i < L, i / h` (`Finset.sum_range_div_le_sum_of_card_filter_le`). Hence
`X ^ (∑ i < L, i / h)` divides `det N` (`PowerSeries.X_pow_dvd_det_of_rank_map_coeff_le`), and
the exponent is at least `L (L - h) / (2 h)` (`Finset.mul_sub_le_two_mul_mul_sum_range_div`).

For `h = 1` this is the order `L (L - 1) / 2` of the interpolation determinants of M. Laurent:
the coefficient matrix of order `k` of `(fₗ (ζₘ x))ₗₘ` is `(aₗₖ ζₘᵏ)ₗₘ` when `fₗ = ∑ₖ aₗₖ zᵏ`, of
rank at most one. Larger `h` arise for functions of several variables evaluated along the lines
through the interpolation points, as in Waldschmidt's lower bound for linear forms in logarithms.

## Main results

* `PowerSeries.coeff_det`: the coefficient of order `d` of `det N` is
  `∑ l ∈ univ.finsuppAntidiag d, det (of fun i j ↦ coeff (l j) (N i j))`.
* `PowerSeries.X_pow_dvd_det_of_rank_map_coeff_le`: if every coefficient matrix `N.map (coeff k)`
  has rank at most `h`, then `X ^ (∑ i ∈ range L, i / h)` divides `det N`.

## References

* M. Laurent, *Linear forms in two logarithms and interpolation determinants*, Acta Arith. 66
  (1994), 181–199.
* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  §9.2.2.
-/

public section

open Finset Matrix

namespace PowerSeries

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Coefficients of a determinant of power series.** The coefficient of order `d` of `det N` is
the sum, over the ways `l` of distributing the order `d` over the columns, of the determinant of
the matrix whose column `j` holds the coefficients of order `l j` of column `j` of `N`. -/
theorem coeff_det {R : Type*} [CommRing R] (N : Matrix n n R⟦X⟧) (d : ℕ) :
    coeff d N.det =
      ∑ l ∈ univ.finsuppAntidiag d, (of fun i j ↦ coeff (l j) (N i j)).det := by
  simp only [det_apply, map_sum, Units.smul_def, map_zsmul, coeff_prod, smul_sum, of_apply]
  exact sum_comm

/-- **The order of a determinant of power series with low-rank coefficient matrices.** Over an
integral domain, if for every `k` the matrix `N.map (coeff k)` of the coefficients of order `k`
of the entries of `N` has rank at most `h`, then `X ^ (∑ i ∈ range L, i / h)` divides `det N`,
where `L` is the size of `N`. -/
theorem X_pow_dvd_det_of_rank_map_coeff_le {K : Type*} [CommRing K] [IsDomain K]
    (N : Matrix n n K⟦X⟧) {h : ℕ} (hN : ∀ k, (N.map (coeff k)).rank ≤ h) :
    X ^ (∑ i ∈ range (Fintype.card n), i / h) ∣ N.det := by
  refine X_pow_dvd_iff.2 fun d hd ↦ ?_
  rw [coeff_det]
  refine sum_eq_zero fun l hl ↦ ?_
  by_contra hne
  have hli := linearIndependent_cols_of_det_ne_zero hne
  -- Columns of the same order `k` are columns of `N.map (coeff k)`, so at most `h` of them occur.
  have hfib (k : ℕ) : #{j | l j = k} ≤ h := by
    have hsub : LinearIndependent K fun j : {j // l j = k} ↦ (N.map (coeff k)).col j := by
      have := hli.comp (Subtype.val : {j // l j = k} → n) Subtype.val_injective
      convert this using 1
      ext j i
      simp [Function.swap, j.property]
    rw [← Fintype.card_subtype, linearIndependent_iff_card_eq_finrank_span.1 hsub, Set.finrank]
    refine le_trans ?_ (hN k)
    rw [← finrank_span_range_col]
    have := Module.Finite.span_of_finite K (Set.finite_range (N.map (coeff k)).col)
    exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))
  have hsum := sum_range_div_le_sum_of_card_filter_le univ l hfib
  rw [card_univ, (mem_finsuppAntidiag.1 hl).1] at hsum
  omega

end PowerSeries
