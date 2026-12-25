/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Derivation.MapCoeffs
public import TauCeti.RingTheory.PowerSeries.Swap

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination

/-!
# The diagonal of an iterated power series, and divided differences

An element of `R⟦X⟧⟦X⟧` is a power series `G(u, v)` in the inner variable `u` and the outer
variable `v`; the coefficient of `uⁱ vʲ` is `coeff i (coeff j G)`. This file defines its restriction
to the diagonal, `PowerSeries.diagonal G = G(X, X)`, a ring homomorphism to `R⟦X⟧`, and the
**divided difference**

`Δf(u, v) = (f(u) - f(v)) / (u - v) = ∑ i, j, f_{i + j + 1} uⁱ vʲ`

of a power series `f`. On the diagonal `Δf` is the derivative `f'`, and more generally
`(k + 1) (∂ᵤᵏ Δf)(X, X) = f⁽ᵏ⁺¹⁾`.

If `f'(0)` is a unit then so is `Δf`, and the restriction to the diagonal of the second derivative
of `F = 1 / Δf` is given by `6 (∂ᵤ² F)(X, X) = 3 f''² / f'³ - 2 f''' / f'²`. This is `-2 / f'`
times the Schwarzian derivative of `f`: the Schwarzian is the first nontrivial term in the
expansion of `(u - v) / (f(u) - f(v))` along the diagonal.

## Main definitions

* `PowerSeries.diagonal`: the ring homomorphism `G(u, v) ↦ G(X, X)`.
* `PowerSeries.dividedDifference`: the divided difference `(f(u) - f(v)) / (u - v)`.

## Main results

* `PowerSeries.C_X_sub_X_mul_dividedDifference`: `(u - v) Δf = f(u) - f(v)`.
* `PowerSeries.add_one_mul_diagonal_iterate_dividedDifference`: the restrictions to the diagonal
  of the derivatives of `Δf`.
* `PowerSeries.six_mul_diagonal_derivative_derivative`: the restriction to the diagonal of the
  second derivative of `1 / Δf`.
-/

public section

noncomputable section

namespace PowerSeries

section Diagonal

variable {R : Type*} [CommSemiring R]

/-- The restriction `G(X, X)` of a power series `G(u, v)` in two variables to the diagonal: the
coefficient of `Xⁿ` is the sum of the coefficients of the `uⁱ vʲ` with `i + j = n`. -/
def diagonal : R⟦X⟧⟦X⟧ →+* R⟦X⟧ where
  toFun G := mk fun n ↦ ∑ p ∈ Finset.antidiagonal n, coeff p.1 (coeff p.2 G)
  map_one' := by
    ext n
    rw [coeff_mk, Finset.sum_eq_single (n, 0)]
    · simp
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      have hj : j ≠ 0 := by rintro rfl; exact hne (by simpa using hij)
      simp [coeff_one, hj]
    · simp
  map_zero' := by ext; simp
  map_add' G H := by ext; simp [Finset.sum_add_distrib]
  map_mul' G H := by
    ext n
    simp only [coeff_mk, coeff_mul, map_sum, Finset.sum_mul_sum, ← Finset.sum_product',
      Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun x ↦ ⟨(x.2.2.1 + x.2.1.1, x.2.2.2 + x.2.1.2), ((x.2.2.1, x.2.1.1), (x.2.2.2, x.2.1.2))⟩)
      (fun x ↦ ⟨(x.2.1.1 + x.2.2.1, x.2.1.2 + x.2.2.2), ((x.2.1.2, x.2.2.2), (x.2.1.1, x.2.2.1))⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨i, j⟩, ⟨b, d⟩, ⟨a, c⟩⟩ h
      simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_antidiagonal, and_true] at h ⊢
      omega
    · rintro ⟨⟨i, j⟩, ⟨a, b⟩, ⟨c, d⟩⟩ h
      simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_antidiagonal, and_true] at h ⊢
      omega
    · rintro ⟨⟨i, j⟩, ⟨b, d⟩, ⟨a, c⟩⟩ h
      simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_antidiagonal] at h
      obtain ⟨-, rfl, rfl⟩ := h
      rfl
    · rintro ⟨⟨i, j⟩, ⟨a, b⟩, ⟨c, d⟩⟩ h
      simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_antidiagonal] at h
      obtain ⟨-, rfl, rfl⟩ := h
      rfl
    · simp

@[simp]
theorem coeff_diagonal (G : R⟦X⟧⟦X⟧) (n : ℕ) :
    coeff n (diagonal G) = ∑ p ∈ Finset.antidiagonal n, coeff p.1 (coeff p.2 G) := by
  simp [diagonal]

/-- Exchanging the two variables does not change the restriction to the diagonal. -/
@[simp]
theorem diagonal_swap (G : R⟦X⟧⟦X⟧) : diagonal (swap G) = diagonal G := by
  ext n
  simp only [coeff_diagonal, coeff_coeff_swap]
  exact Finset.Nat.sum_antidiagonal_swap (f := fun p ↦ coeff p.1 (coeff p.2 G))

/-- The restriction to the diagonal of a power series in the inner variable. -/
@[simp]
theorem diagonal_C (f : R⟦X⟧) : diagonal (C f) = f := by
  ext n
  rw [coeff_diagonal, Finset.sum_eq_single (n, 0)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hj : j ≠ 0 := by rintro rfl; exact hne (by simpa using hij)
    simp [coeff_C, hj]
  · simp

/-- The restriction to the diagonal of a power series in the outer variable. -/
@[simp]
theorem diagonal_map_C (f : R⟦X⟧) : diagonal (map C f) = f := by
  rw [← swap_C, diagonal_swap, diagonal_C]

@[simp]
theorem diagonal_X : diagonal (X : R⟦X⟧⟦X⟧) = X := by
  rw [← map_X (C (R := R)), diagonal_map_C]

end Diagonal

section DividedDifference

variable {R : Type*} [CommRing R]

/-- The divided difference `(f(u) - f(v)) / (u - v)` of a power series `f`, a power series in the
two variables `u` and `v`. -/
def dividedDifference (f : R⟦X⟧) : R⟦X⟧⟦X⟧ :=
  mk fun j ↦ mk fun i ↦ coeff (i + j + 1) f

@[simp]
theorem coeff_coeff_dividedDifference (f : R⟦X⟧) (i j : ℕ) :
    coeff i (coeff j (dividedDifference f)) = coeff (i + j + 1) f := by
  simp [dividedDifference]

/-- The defining property `(u - v) Δf = f(u) - f(v)` of the divided difference. -/
theorem C_X_sub_X_mul_dividedDifference (f : R⟦X⟧) :
    (C X - X) * dividedDifference f = C f - map C f := by
  ext j i
  rw [sub_mul, map_sub, map_sub, map_sub, coeff_C_mul]
  have h0 (g : R⟦X⟧⟦X⟧) : coeff 0 (X * g) = 0 := coeff_zero_X_mul g
  rcases i with _ | i <;> rcases j with _ | j <;>
    simp [coeff_succ_X_mul, coeff_zero_X_mul, coeff_C, Nat.add_right_comm, ← add_assoc, h0,
      -coeff_zero_eq_constantCoeff]

-- The derivative of a power series in two variables with respect to the inner variable.
local notation "∂" => Derivation.mapCoeffsPowerSeries (derivative : Derivation R R⟦X⟧ R⟦X⟧)

/-- The iterated derivatives of `(u - v) Δf = f(u) - f(v)` with respect to `u`:
`(u - v) ∂ᵏ⁺¹ Δf + (k + 1) ∂ᵏ Δf = f⁽ᵏ⁺¹⁾(u)`. -/
theorem C_X_sub_X_mul_iterate_dividedDifference_add (f : R⟦X⟧) (k : ℕ) :
    (C X - X) * ∂^[k + 1] (dividedDifference f) +
        ((k : R⟦X⟧⟦X⟧) + 1) * ∂^[k] (dividedDifference f) =
      C (d⁄dX^[k + 1] f) := by
  induction k with
  | zero =>
    have h := congrArg ∂ (C_X_sub_X_mul_dividedDifference f)
    have h0 : ∂ (map C f) = 0 := by ext; simp
    simp only [Derivation.leibniz, map_sub, Derivation.mapCoeffsPowerSeries_C, derivative_X,
      Derivation.mapCoeffsPowerSeries_X, h0, smul_eq_mul, map_one] at h
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq]
    linear_combination h
  | succ k ih =>
    have h := congrArg ∂ ih
    have hk : ∂ ((k : R⟦X⟧⟦X⟧) + 1) = 0 := by simp
    simp only [Derivation.leibniz, map_add, map_sub, Derivation.mapCoeffsPowerSeries_C,
      derivative_X, Derivation.mapCoeffsPowerSeries_X, smul_eq_mul, map_one,
      ← Function.iterate_succ_apply' ∂, ← Function.iterate_succ_apply' (d⁄dX : R⟦X⟧ → R⟦X⟧)] at h hk
    push_cast
    linear_combination h - ∂^[k] (dividedDifference f) * hk

/-- On the diagonal, `(k + 1) ∂ᵤᵏ Δf` is the derivative of `f` of order `k + 1`. -/
theorem add_one_mul_diagonal_iterate_dividedDifference (f : R⟦X⟧) (k : ℕ) :
    ((k : R⟦X⟧) + 1) * diagonal (∂^[k] (dividedDifference f)) = d⁄dX^[k + 1] f := by
  simpa using congrArg diagonal (C_X_sub_X_mul_iterate_dividedDifference_add f k)

/-- On the diagonal, the divided difference of `f` is the derivative of `f`. -/
@[simp]
theorem diagonal_dividedDifference (f : R⟦X⟧) : diagonal (dividedDifference f) = d⁄dX f := by
  simpa using add_one_mul_diagonal_iterate_dividedDifference f 0

/-- The divided difference of `f` is invertible if the linear coefficient of `f` is. -/
theorem isUnit_dividedDifference {f : R⟦X⟧} (hf : IsUnit (coeff 1 f)) :
    IsUnit (dividedDifference f) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff]
  simpa [← coeff_zero_eq_constantCoeff_apply, -coeff_zero_eq_constantCoeff] using hf

/-- If `F` is the inverse of the divided difference `Δf`, then on the diagonal
`6 ∂ᵤ² F = 3 f''² / f'³ - 2 f''' / f'²`. The inverse of `f'` is written as `diagonal F`. -/
theorem six_mul_diagonal_derivative_derivative {f : R⟦X⟧} {F : R⟦X⟧⟦X⟧}
    (h : F * dividedDifference f = 1) :
    6 * diagonal (∂ (∂ F)) =
      3 * diagonal F ^ 3 * (d⁄dX (d⁄dX f)) ^ 2 - 2 * diagonal F ^ 2 * d⁄dX (d⁄dX (d⁄dX f)) := by
  have h0 : diagonal F * d⁄dX f = 1 := by simpa using congrArg diagonal h
  have e1 := congrArg ∂ h
  have e2 := congrArg ∂ e1
  simp only [Derivation.leibniz, map_add, smul_eq_mul, Derivation.map_one_eq_zero, map_zero]
    at e1 e2
  replace e1 := congrArg diagonal e1
  replace e2 := congrArg diagonal e2
  have h1 := add_one_mul_diagonal_iterate_dividedDifference f 1
  have h2 := add_one_mul_diagonal_iterate_dividedDifference f 2
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, map_add, map_mul,
    map_zero, diagonal_dividedDifference, Nat.cast_one, Nat.cast_ofNat] at e1 e2 h1 h2
  set e := diagonal F
  set H₁ := diagonal (∂ (dividedDifference f))
  set H₂ := diagonal (∂ (∂ (dividedDifference f)))
  rw [← h2, ← h1]
  linear_combination (6 * e) * e2 - (12 * e ^ 2 * H₁) * e1 +
    (12 * e * H₁ * diagonal (∂ F) - 6 * diagonal (∂ (∂ F))) * h0

end DividedDifference

end PowerSeries
