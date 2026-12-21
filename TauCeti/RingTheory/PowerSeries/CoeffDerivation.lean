/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Coefficientwise derivations of formal power series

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
    Derivation R (PowerSeries A) (PowerSeries A) where
  toFun f := PowerSeries.mk fun n ↦ D (coeff n f)
  map_add' f g := by
    ext n
    simp only [coeff_mk, map_add]
  map_smul' r f := by
    change PowerSeries.mk (fun n ↦ D (coeff n (r • f))) =
      r • PowerSeries.mk (fun n ↦ D (coeff n f))
    ext n
    rw [coeff_mk, coeff_smul, coeff_smul, coeff_mk]
    exact D.map_smul r (coeff n f)
  map_one_eq_zero' := by
    change PowerSeries.mk (fun n ↦ D (coeff n (1 : PowerSeries A))) = 0
    ext n
    rw [coeff_mk, map_zero]
    simp only [coeff_one]
    split_ifs <;> simp
  leibniz' f g := by
    change PowerSeries.mk (fun n ↦ D (coeff n (f * g))) =
      f * PowerSeries.mk (fun n ↦ D (coeff n g)) +
        g * PowerSeries.mk (fun n ↦ D (coeff n f))
    rw [mul_comm g (PowerSeries.mk (fun n ↦ D (coeff n f)))]
    ext n
    rw [coeff_mk, map_add]
    simp only [coeff_mul, coeff_mk, map_sum, Derivation.leibniz, smul_eq_mul,
      Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro ij _
    exact mul_comm _ _

/-- Each coefficient of the extended derivation is the derivative of that coefficient. -/
@[simp]
theorem coeff_mapCoeffsPowerSeries (D : Derivation R A A) (f : PowerSeries A) (n : ℕ) :
    coeff n (D.mapCoeffsPowerSeries f) = D (coeff n f) := by
  simp [mapCoeffsPowerSeries]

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
