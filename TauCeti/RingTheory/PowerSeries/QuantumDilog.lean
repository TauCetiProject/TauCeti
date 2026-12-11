/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse

import TauCeti.Algebra.Ring.Units
import TauCeti.RingTheory.PowerSeries.Rescale
import Mathlib.Tactic.Ring

/-!
# The formal quantum dilogarithm

When every `q ^ j - q ^ (-j)`, `j > 0`, is a unit of `R`, `PowerSeries.quantumDilog q` is the
unique `Ψ_q(T) ∈ 1 + T R⟦T⟧` with `Ψ_q(q² T) = (1 + q T) Ψ_q(T)`
(`PowerSeries.rescale_sq_quantumDilog`, `PowerSeries.eq_quantumDilog_of_rescale_sq`). Rescaling
gives `Ψ_q(q ^ (2 (s + 1)) T) = (1 + q ^ (2 s + 1) T) Ψ_q(q ^ (2 s) T)` for every `s : ℤ`
(`PowerSeries.rescale_zpow_quantumDilog`).

## References

* T. Nakanishi, *Cluster algebras and scattering diagrams*, §2.3, equation (2.21).
-/

public section

namespace PowerSeries

variable {R : Type*} [CommRing R]

private noncomputable def quantumDilogCoeff (u : Rˣ)
    (hq : ∀ j : ℕ, 0 < j → IsUnit (((u ^ (j : ℤ) : Rˣ) : R) - ((u ^ (-(j : ℤ)) : Rˣ) : R))) :
    ℕ → R
  | 0 => 1
  | j + 1 =>
      (((hq (j + 1) (Nat.succ_pos j)).unit⁻¹ : Rˣ) : R) *
        ((u ^ (-(j : ℤ)) : Rˣ) : R) * quantumDilogCoeff u hq j

/-- The quantum dilogarithm series `Ψ_q(T) ∈ 1 + T R⟦T⟧`, defined whenever every `q^j - q^{-j}`
(`j > 0`) is a unit in `R`. It satisfies `Ψ_q(q² T) = (1 + q T) Ψ_q(T)`. -/
noncomputable def quantumDilog (u : Rˣ)
    (hq : ∀ j : ℕ, 0 < j → IsUnit (((u ^ (j : ℤ) : Rˣ) : R) - ((u ^ (-(j : ℤ)) : Rˣ) : R))) :
    PowerSeries R :=
  PowerSeries.mk (quantumDilogCoeff u hq)

/-- The quantum dilogarithm has constant coefficient one. -/
@[simp]
theorem constantCoeff_quantumDilog (u : Rˣ)
    (hq : ∀ j : ℕ, 0 < j → IsUnit (((u ^ (j : ℤ) : Rˣ) : R) - ((u ^ (-(j : ℤ)) : Rˣ) : R))) :
    constantCoeff (quantumDilog u hq) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, quantumDilog, coeff_mk]
  rfl

-- `(q²) ^ (n + 1) - 1 = q ^ (n + 1) (q ^ (n + 1) - q ^ (-(n + 1)))`.
private theorem zpow_two_pow_sub_one (u : Rˣ) (n : ℕ) :
    ((u ^ (2 : ℤ) : Rˣ) : R) ^ (n + 1) - 1 =
      ((u ^ ((n + 1 : ℕ) : ℤ) : Rˣ) : R) *
        (((u ^ ((n + 1 : ℕ) : ℤ) : Rˣ) : R) - ((u ^ (-((n + 1 : ℕ) : ℤ)) : Rˣ) : R)) := by
  rw [zpow_neg, Units.val_mul_val_sub_val_inv, ← Units.val_pow_eq_pow_val,
    ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  rfl

-- The successor coefficients of `F(q² T)` and `(1 + q T) F(T)` agree exactly when
-- `((q²) ^ (n + 1) - 1) c_{n+1} = q c_n`.
private theorem coeff_succ_rescale_sq_eq_iff (u : Rˣ) (F : PowerSeries R) (n : ℕ) :
    coeff (n + 1) (rescale ((u ^ (2 : ℤ) : Rˣ) : R) F) =
        coeff (n + 1) ((1 + C (u : R) * X) * F) ↔
      (((u ^ (2 : ℤ) : Rˣ) : R) ^ (n + 1) - 1) * coeff (n + 1) F = u * coeff n F := by
  rw [coeff_rescale, add_mul, one_mul, map_add, mul_assoc, coeff_C_mul, ← pow_one X,
    coeff_X_pow_mul, sub_one_mul, sub_eq_iff_eq_add']

/-- The quantum dilogarithm satisfies the `q²`-difference equation
`Ψ_q(q² T) = (1 + q T) Ψ_q(T)`. -/
theorem rescale_sq_quantumDilog (u : Rˣ)
    (hq : ∀ j : ℕ, 0 < j → IsUnit (((u ^ (j : ℤ) : Rˣ) : R) - ((u ^ (-(j : ℤ)) : Rˣ) : R))) :
    rescale ((u ^ (2 : ℤ) : Rˣ) : R) (quantumDilog u hq) =
      (1 + C (u : R) * X) * quantumDilog u hq := by
  ext n
  cases n with
  | zero =>
    rw [coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, map_mul, map_add, map_one, map_mul, constantCoeff_X,
      mul_zero, add_zero, one_mul]
  | succ n =>
    rw [coeff_succ_rescale_sq_eq_iff, zpow_two_pow_sub_one u n, mul_assoc]
    simp only [quantumDilog, coeff_mk, quantumDilogCoeff]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
      mul_assoc _ _ (((hq (n + 1) (Nat.succ_pos n)).unit⁻¹ : Rˣ) : R),
      (hq (n + 1) (Nat.succ_pos n)).mul_val_inv, mul_one, ← Units.val_mul, ← zpow_add,
      show ((n + 1 : ℕ) : ℤ) + -(n : ℤ) = 1 by omega, zpow_one]

/-- `Ψ_q(T)` is the unique power series with constant coefficient `1` satisfying
`F(q² T) = (1 + q T) F(T)`. -/
theorem eq_quantumDilog_of_rescale_sq (u : Rˣ)
    (hq : ∀ j : ℕ, 0 < j → IsUnit (((u ^ (j : ℤ) : Rˣ) : R) - ((u ^ (-(j : ℤ)) : Rˣ) : R)))
    {F : PowerSeries R} (hF1 : constantCoeff F = 1)
    (hFq : rescale ((u ^ (2 : ℤ) : Rˣ) : R) F = (1 + C (u : R) * X) * F) :
    F = quantumDilog u hq := by
  ext n
  induction n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, hF1, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_quantumDilog]
  | succ n ih =>
    have hF := (coeff_succ_rescale_sq_eq_iff u F n).mp (congrArg (coeff (n + 1)) hFq)
    have hΨ := (coeff_succ_rescale_sq_eq_iff u _ n).mp
      (congrArg (coeff (n + 1)) (rescale_sq_quantumDilog u hq))
    have hu : IsUnit (((u ^ (2 : ℤ) : Rˣ) : R) ^ (n + 1) - 1) := by
      rw [zpow_two_pow_sub_one]
      exact (Units.isUnit _).mul (hq (n + 1) (Nat.succ_pos n))
    exact hu.mul_left_cancel (by rw [hF, hΨ, ih])

/-- Rescaling the difference equation by `q ^ (2 s)`: for every integral shift `s`,
`Ψ_q(q ^ (2 (s + 1)) T) = (1 + q ^ (2 s + 1) T) Ψ_q(q ^ (2 s) T)`. -/
theorem rescale_zpow_quantumDilog (u : Rˣ)
    (hq : ∀ j : ℕ, 0 < j → IsUnit (((u ^ (j : ℤ) : Rˣ) : R) - ((u ^ (-(j : ℤ)) : Rˣ) : R)))
    (s : ℤ) :
    rescale ((u ^ (2 * (s + 1)) : Rˣ) : R) (quantumDilog u hq) =
      (1 + C ((u ^ (2 * s + 1) : Rˣ) : R) * X) *
        rescale ((u ^ (2 * s) : Rˣ) : R) (quantumDilog u hq) := by
  have hmul : ((u ^ (2 * (s + 1)) : Rˣ) : R) =
      ((u ^ (2 : ℤ) : Rˣ) : R) * ((u ^ (2 * s) : Rˣ) : R) := by
    rw [← Units.val_mul, ← zpow_add, mul_add, mul_one, add_comm]
  have hlin : rescale ((u ^ (2 * s) : Rˣ) : R) (1 + C (u : R) * X) =
      1 + C ((u ^ (2 * s + 1) : Rˣ) : R) * X := by
    rw [map_add, map_one, map_mul, rescale_C, rescale_X, ← mul_assoc, ← map_mul, ← Units.val_mul,
      ← zpow_one_add, add_comm (1 : ℤ)]
  rw [hmul, rescale_mul, RingHom.comp_apply, rescale_sq_quantumDilog, map_mul, hlin]

end PowerSeries
