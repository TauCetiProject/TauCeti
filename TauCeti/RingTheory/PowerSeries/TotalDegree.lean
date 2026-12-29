/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Total degrees of the coefficients of power series over polynomial rings

Let `f` be a power series in `t` whose coefficients are multivariate polynomials. If the coefficient
of `t ^ p` has total degree at most `c p` for every `p`, then `f` is a series in `t` and in products
`t v_{i_1} ⋯ v_{i_c}` of `t` with at most `c` variables. This condition is preserved by products and
powers. For bounds that do not grow with `p`, see `MvPolynomial.totalDegree_coeff_mul_le` and
`MvPolynomial.totalDegree_coeff_pow_le`.

## Main results

* `PowerSeries.totalDegree_coeff_mul_le`: the bound `c p` for a product.
* `PowerSeries.totalDegree_coeff_pow_le`: the bound `c p` for a power.
-/

public section

open MvPolynomial

namespace PowerSeries

variable {σ R : Type*} [CommSemiring R] {f g : (MvPolynomial σ R)⟦X⟧} {c : ℕ}

/-- If the coefficients of `t ^ p` in `f` and in `g` have total degree at most `c p` for all `p`,
then so do the coefficients of `f * g`. -/
theorem totalDegree_coeff_mul_le (hf : ∀ p, (coeff p f).totalDegree ≤ c * p)
    (hg : ∀ p, (coeff p g).totalDegree ≤ c * p) (p : ℕ) :
    (coeff p (f * g)).totalDegree ≤ c * p := by
  rw [coeff_mul]
  refine totalDegree_finsetSum_le fun x hx ↦ (totalDegree_mul _ _).trans ?_
  rw [← Finset.mem_antidiagonal.1 hx, mul_add]
  exact add_le_add (hf _) (hg _)

/-- If the coefficient of `t ^ p` in `f` has total degree at most `c p` for all `p`, then so do the
coefficients of the powers of `f`. -/
theorem totalDegree_coeff_pow_le (hf : ∀ p, (coeff p f).totalDegree ≤ c * p) (n p : ℕ) :
    (coeff p (f ^ n)).totalDegree ≤ c * p := by
  induction n generalizing p with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ]
    exact totalDegree_coeff_mul_le ih hf p

end PowerSeries
