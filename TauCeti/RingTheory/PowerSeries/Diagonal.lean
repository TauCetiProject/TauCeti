/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Derivation.MapCoeffs
public import TauCeti.RingTheory.PowerSeries.Swap

import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.PowerSeries.Evaluation

/-!
# Restriction of an iterated power series to the diagonal, and divided differences

An element of `R⟦X⟧⟦X⟧` is a power series `G(u, v)` in the inner variable `u` and the outer
variable `v`; the coefficient of `uⁱ vʲ` is `coeff i (coeff j G)`. This file defines its restriction
to the diagonal `u = v`, `PowerSeries.restrictDiagonal G = G(X, X)`, a ring homomorphism to `R⟦X⟧`.
This is not the diagonal `∑ₙ gₙₙ Xⁿ` of the coefficients of `G`, for which see
`MvPowerSeries.diagonal` in `TauCeti.RingTheory.PowerSeries.Hadamard`. The file also defines the
**divided difference**

`Δf(u, v) = (f(u) - f(v)) / (u - v) = ∑ i, j, f_{i + j + 1} uⁱ vʲ`

of a power series `f`. On the diagonal `Δf` is the derivative `f'`, and more generally
`(k + 1) (∂ᵤᵏ Δf)(X, X) = f⁽ᵏ⁺¹⁾`.

If `f'(0)` is a unit then so is `Δf`, and the restriction to the diagonal of the second derivative
of `F = 1 / Δf` is given by `6 (∂ᵤ² F)(X, X) = 3 f''² / f'³ - 2 f''' / f'²`. This is `-2 / f'`
times the Schwarzian derivative `f''' / f' - (3 / 2) (f'' / f')²` of `f`, if `2` is invertible.

## Main definitions

* `PowerSeries.restrictDiagonal`: the ring homomorphism `G(u, v) ↦ G(X, X)`.
* `PowerSeries.dividedDifference`: the divided difference `(f(u) - f(v)) / (u - v)`.

## Main results

* `PowerSeries.C_X_sub_X_mul_dividedDifference`: `(u - v) Δf = f(u) - f(v)`.
* `PowerSeries.add_one_mul_restrictDiagonal_iterate_derivative_dividedDifference`: the
  restrictions to the diagonal of the derivatives of `Δf`.
* `PowerSeries.six_mul_restrictDiagonal_derivative_derivative`: the restriction to the diagonal of
  the second derivative of `1 / Δf`.
-/

public section

noncomputable section

namespace PowerSeries

section Diagonal

variable {R : Type*} [CommRing R]

/-- The restriction `G(X, X)` of a power series `G(u, v)` in two variables to the diagonal: the
value at `v = X` of `G`, as a power series in `v` over `R⟦X⟧`. The coefficient of `Xⁿ` is the sum of
the coefficients of the `uⁱ vʲ` with `i + j = n` (`PowerSeries.coeff_restrictDiagonal`). -/
def restrictDiagonal : R⟦X⟧⟦X⟧ →+* R⟦X⟧ :=
  adicEval₂Hom (RingHom.id R⟦X⟧) (Ideal.span {X}) (Ideal.mem_span_singleton_self X)

@[simp]
theorem coeff_restrictDiagonal (G : R⟦X⟧⟦X⟧) (n : ℕ) :
    coeff n (restrictDiagonal G) = ∑ p ∈ Finset.antidiagonal n, coeff p.1 (coeff p.2 G) := by
  have h := adicEval₂Hom_sub_sum_mem (RingHom.id R⟦X⟧) (Ideal.span {X})
    (Ideal.mem_span_singleton_self X) G (n + 1)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  have hn := X_pow_dvd_iff.1 h n n.lt_succ_self
  rw [map_sub, sub_eq_zero, map_sum] at hn
  rw [restrictDiagonal, hn, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [RingHom.id_apply, coeff_mul_X_pow', ite_eq_left (Finset.mem_range_succ_iff.1 hj),
    Prod.fst_swap, Prod.snd_swap]

/-- Exchanging the two variables does not change the restriction to the diagonal. -/
@[simp]
theorem restrictDiagonal_swap (G : R⟦X⟧⟦X⟧) : restrictDiagonal (swap G) = restrictDiagonal G := by
  ext n
  simp only [coeff_restrictDiagonal, coeff_coeff_swap]
  exact Finset.Nat.sum_antidiagonal_swap (f := fun p ↦ coeff p.1 (coeff p.2 G))

/-- The restriction to the diagonal of a power series in the inner variable. -/
@[simp]
theorem restrictDiagonal_C (f : R⟦X⟧) : restrictDiagonal (C f) = f := by
  rw [restrictDiagonal, adicEval₂Hom_C, RingHom.id_apply]

/-- The restriction to the diagonal of a power series in the outer variable. -/
@[simp]
theorem restrictDiagonal_map_C (f : R⟦X⟧) : restrictDiagonal (map C f) = f := by
  rw [← swap_C, restrictDiagonal_swap, restrictDiagonal_C]

@[simp]
theorem restrictDiagonal_X : restrictDiagonal (X : R⟦X⟧⟦X⟧) = X := by
  rw [restrictDiagonal, adicEval₂Hom_X]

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
theorem C_X_sub_X_mul_iterate_derivative_dividedDifference_add (f : R⟦X⟧) (k : ℕ) :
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
theorem add_one_mul_restrictDiagonal_iterate_derivative_dividedDifference (f : R⟦X⟧) (k : ℕ) :
    ((k : R⟦X⟧) + 1) * restrictDiagonal (∂^[k] (dividedDifference f)) = d⁄dX^[k + 1] f := by
  simpa using congrArg restrictDiagonal (C_X_sub_X_mul_iterate_derivative_dividedDifference_add f k)

/-- On the diagonal, the divided difference of `f` is the derivative of `f`. -/
@[simp]
theorem restrictDiagonal_dividedDifference (f : R⟦X⟧) :
    restrictDiagonal (dividedDifference f) = d⁄dX f := by
  simpa using add_one_mul_restrictDiagonal_iterate_derivative_dividedDifference f 0

/-- The divided difference of `f` is invertible if the linear coefficient of `f` is. -/
theorem isUnit_dividedDifference {f : R⟦X⟧} (hf : IsUnit (coeff 1 f)) :
    IsUnit (dividedDifference f) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff]
  simpa [← coeff_zero_eq_constantCoeff_apply, -coeff_zero_eq_constantCoeff] using hf

/-- If `F` is the inverse of the divided difference `Δf`, then on the diagonal
`6 ∂ᵤ² F = 3 f''² / f'³ - 2 f''' / f'²`. The inverse of `f'` is written as `restrictDiagonal F`. -/
theorem six_mul_restrictDiagonal_derivative_derivative {f : R⟦X⟧} {F : R⟦X⟧⟦X⟧}
    (h : F * dividedDifference f = 1) :
    6 * restrictDiagonal (∂ (∂ F)) =
      3 * restrictDiagonal F ^ 3 * (d⁄dX (d⁄dX f)) ^ 2 -
        2 * restrictDiagonal F ^ 2 * d⁄dX (d⁄dX (d⁄dX f)) := by
  have h0 : restrictDiagonal F * d⁄dX f = 1 := by simpa using congrArg restrictDiagonal h
  have e1 := congrArg ∂ h
  have e2 := congrArg ∂ e1
  simp only [Derivation.leibniz, map_add, smul_eq_mul, Derivation.map_one_eq_zero, map_zero]
    at e1 e2
  replace e1 := congrArg restrictDiagonal e1
  replace e2 := congrArg restrictDiagonal e2
  have h1 := add_one_mul_restrictDiagonal_iterate_derivative_dividedDifference f 1
  have h2 := add_one_mul_restrictDiagonal_iterate_derivative_dividedDifference f 2
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, map_add, map_mul,
    map_zero, restrictDiagonal_dividedDifference, Nat.cast_one, Nat.cast_ofNat] at e1 e2 h1 h2
  set e := restrictDiagonal F
  set H₁ := restrictDiagonal (∂ (dividedDifference f))
  set H₂ := restrictDiagonal (∂ (∂ (dividedDifference f)))
  rw [← h2, ← h1]
  linear_combination (6 * e) * e2 - (12 * e ^ 2 * H₁) * e1 +
    (12 * e * H₁ * restrictDiagonal (∂ F) - 6 * restrictDiagonal (∂ (∂ F))) * h0

end DividedDifference

end PowerSeries
