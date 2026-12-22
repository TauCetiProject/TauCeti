/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Coefficientwise derivations of formal power series

This is the formal power series analogue of `Derivation.mapCoeffs` in
`Mathlib.RingTheory.Derivation.MapCoeffs`.

A derivation of the coefficient algebra extends coefficientwise to the entire formal power
series algebra. The extension satisfies the Leibniz rule and commutes with formal differentiation.
No convergence, rank, or characteristic assumption is required.
-/

public section

namespace Derivation

open PowerSeries

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- A derivation of the coefficient algebra, applied to every coefficient of a formal series. -/
noncomputable def mapCoeffsPowerSeries (D : Derivation R A A) :
    Derivation R (PowerSeries A) (PowerSeries A) :=
  let F : PowerSeries A →ₗ[R] PowerSeries A :=
    LinearMap.compLeft D.toLinearMap (Unit →₀ ℕ)
  { toLinearMap := F
    map_one_eq_zero' := by
      ext n
      -- PowerSeries is represented by its coefficient function; compLeft evaluates that function.
      change D (coeff n (1 : PowerSeries A)) = coeff n (0 : PowerSeries A)
      rw [map_zero]
      simp only [coeff_one]
      split_ifs <;> simp
    leibniz' f g := by
      simp only [smul_eq_mul]
      rw [mul_comm g (F f)]
      ext n
      have hlift (q : PowerSeries A) (k : ℕ) :
          coeff k (F q) = D (coeff k q) := rfl
      simp only [hlift, map_add, coeff_mul, map_sum, Derivation.leibniz,
        smul_eq_mul, Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro ij _
      exact mul_comm _ _ }

/-- Each coefficient of the extended derivation is the derivative of that coefficient. -/
@[simp]
theorem coeff_mapCoeffsPowerSeries (D : Derivation R A A) (f : PowerSeries A) (n : ℕ) :
    coeff n (D.mapCoeffsPowerSeries f) = D (coeff n f) := by
  rfl

/-- The coefficientwise derivation acts on a constant series by its coefficient derivation. -/
@[simp]
theorem mapCoeffsPowerSeries_C (D : Derivation R A A) (a : A) :
    D.mapCoeffsPowerSeries (C a) = C (D a) := by
  ext n
  simp only [coeff_mapCoeffsPowerSeries, coeff_C]
  split_ifs <;> simp

/-- The formal variable has constant coefficients, so its coefficientwise derivation is zero. -/
@[simp]
theorem mapCoeffsPowerSeries_X (D : Derivation R A A) :
    D.mapCoeffsPowerSeries X = 0 := by
  ext n
  simp only [coeff_mapCoeffsPowerSeries, coeff_X, map_zero]
  split_ifs <;> simp

/-- The coefficientwise derivation preserves a monomial's degree and differentiates its scalar. -/
@[simp]
theorem mapCoeffsPowerSeries_monomial (D : Derivation R A A) (n : ℕ) (a : A) :
    D.mapCoeffsPowerSeries (monomial n a) = monomial n (D a) := by
  ext k
  simp only [coeff_mapCoeffsPowerSeries, coeff_monomial]
  split_ifs <;> simp

/-- The constant coefficient of the extension is the derivative of the constant coefficient. -/
@[simp]
theorem constantCoeff_mapCoeffsPowerSeries (D : Derivation R A A) (f : PowerSeries A) :
    constantCoeff (D.mapCoeffsPowerSeries f) = D (constantCoeff f) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mapCoeffsPowerSeries,
    coeff_zero_eq_constantCoeff_apply]

/-- Coefficientwise derivation commutes with differentiation in the formal variable. -/
theorem mapCoeffsPowerSeries_derivative (D : Derivation R A A) (f : PowerSeries A) :
    D.mapCoeffsPowerSeries (derivative f) = derivative (D.mapCoeffsPowerSeries f) := by
  ext n
  simp only [coeff_mapCoeffsPowerSeries, coeff_derivative]
  simp only [← Nat.cast_add_one]
  rw [mul_comm, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, mul_comm]

end Derivation
