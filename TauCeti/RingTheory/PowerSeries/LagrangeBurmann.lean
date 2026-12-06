/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The Lagrange–Bürmann formula for formal power series

Let `Φ` be a formal power series over a commutative ring, write `1 / Φ` for `Ring.inverse Φ`,
and let `T` be the compositional inverse of `X / Φ`, so that `T (X / Φ) = X`; equivalently
`T = X Φ(T)`. Such a `T` exists only if `Φ` is a unit. The Lagrange–Bürmann formula expresses
the coefficients of a composite `G(T)` through powers of `Φ`:

`[Xⁿ] G(T) = [Xⁿ] G (1 - X Φ' / Φ) Φⁿ`, and `n [Xⁿ] G(T) = [Xⁿ⁻¹] G' Φⁿ` for `n ≥ 1`.

The proof expands `G(T)` in powers of `X / Φ` and uses that the logarithmic Jacobian
`1 - X Φ' / Φ` of `X / Φ` extracts exactly one coefficient from each power. All sums are finite,
so no convergence assumption enters. Over a field, `PowerSeries.inv_eq_ringInverse` identifies
`Ring.inverse Φ` with the power series inverse `Φ⁻¹`.

## Main results

* `PowerSeries.isUnit_of_subst_X_mul_inverse_eq_X`: a compositional inverse of `X / Φ` exists
  only if `Φ` is a unit.
* `PowerSeries.coeff_mul_X_mul_inverse_pow_mul_pow`: the logarithmic Jacobian of `X / Φ`
  against the powers `(X / Φ)ᵏ Φⁿ`.
* `PowerSeries.coeff_subst_eq_coeff_mul_pow`: the Lagrange–Bürmann formula
  `[Xⁿ] G(T) = [Xⁿ] G (1 - X Φ' / Φ) Φⁿ`.
* `PowerSeries.natCast_mul_coeff_subst_eq_coeff_derivative_mul_pow`: the Lagrange inversion
  formula `n [Xⁿ] G(T) = [Xⁿ⁻¹] G' Φⁿ`.
* `PowerSeries.natCast_mul_coeff_subst_eq_coeff_succ_one_add_X_mul_pow`: for `Φ = 1 + X C`,
  `n [Xⁿ] C(T) = [Xⁿ⁺¹] (1 + X C)ⁿ`.
* `PowerSeries.coeff_subst_X_mul_inverse_mul_mul_pow`: the identity behind the formula,
  `[Xⁿ] A(X / Φ) (1 - X Φ' / Φ) Φⁿ = [Xⁿ] A`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999,
  Theorem 5.4.2 and Corollary 5.4.3.

The proofs are adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>),
file `DLMFMathlib/RingTheory/PowerSeries/LagrangeBurmann.lean`.
-/

public section

open Finset

namespace PowerSeries

/-- Over a field, the power series inverse `φ⁻¹` is `Ring.inverse φ`: both are the inverse of `φ`
when its constant coefficient is nonzero, and `0` otherwise. -/
theorem inv_eq_ringInverse {K : Type*} [Field K] (φ : K⟦X⟧) : φ⁻¹ = Ring.inverse φ := by
  by_cases h : constantCoeff φ = 0
  · rw [PowerSeries.inv_eq_zero.mpr h, Ring.inverse_non_unit]
    rwa [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]
  · exact ((eq_inv_iff_mul_eq_one h).mpr (Ring.inverse_mul_cancel _
      (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)))).symm

variable {R : Type*} [CommRing R]

/-- If `T (X / Φ) = X` for some series `T`, where `X / Φ` is `X * Ring.inverse Φ`, then `Φ` is a
unit: otherwise `Ring.inverse Φ = 0` and the substitution would be constant. -/
theorem isUnit_of_subst_X_mul_inverse_eq_X {Φ T : R⟦X⟧}
    (hT : T.subst (X * Ring.inverse Φ) = X) : IsUnit Φ := by
  by_contra h
  have h1 := congrArg (coeff 1) hT
  rw [coeff_one_subst (by simp) T, Ring.inverse_non_unit _ h] at h1
  simp only [mul_zero, map_zero, coeff_one_X] at h1
  have := subsingleton_of_zero_eq_one h1
  exact h (isUnit_iff_constantCoeff.mpr (isUnit_of_subsingleton _))

/-- The logarithmic Jacobian `1 - X Φ' / Φ` of the coordinate `X / Φ` extracts one coefficient
from the powers of the coordinate: the coefficient of `Xⁿ` in `(1 - X Φ' / Φ) (X / Φ)ᵏ Φⁿ` is `1`
if `k = n` and `0` otherwise. Here `1 / Φ` is `Ring.inverse Φ`. -/
theorem coeff_mul_X_mul_inverse_pow_mul_pow {Φ : R⟦X⟧} (hΦ : IsUnit Φ) (k n : ℕ) :
    coeff n ((1 - X * d⁄dX Φ * Ring.inverse Φ) * (X * Ring.inverse Φ) ^ k * Φ ^ n) =
      if k = n then 1 else 0 := by
  rcases lt_or_ge n k with hnk | hkn
  -- Put X^k at the front so coeff_X_pow_mul' detects that degree n < k vanishes.
  · rw [mul_pow, show (1 - X * d⁄dX Φ * Ring.inverse Φ) * (X ^ k * Ring.inverse Φ ^ k) * Φ ^ n =
      X ^ k * ((1 - X * d⁄dX Φ * Ring.inverse Φ) * Ring.inverse Φ ^ k * Φ ^ n) by ring,
      coeff_X_pow_mul', ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
  have hΦk : Ring.inverse Φ ^ k * Φ ^ k = 1 := by
    rw [← mul_pow, Ring.inverse_mul_cancel _ hΦ, one_pow]
  have he : (1 - X * d⁄dX Φ * Ring.inverse Φ) * (X * Ring.inverse Φ) ^ k * Φ ^ (k + j) =
      X ^ k * (Φ ^ j - X * (d⁄dX Φ * (Ring.inverse Φ * Φ ^ j))) := by
    rw [mul_pow, pow_add]
    linear_combination (X ^ k * (Φ ^ j - X * (d⁄dX Φ * (Ring.inverse Φ * Φ ^ j)))) * hΦk
  rw [he, coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel_left]
  cases j with
  | zero => simp
  | succ j =>
    have hj : Ring.inverse Φ * Φ ^ (j + 1) = Φ ^ j := by
      rw [pow_succ', ← mul_assoc, Ring.inverse_mul_cancel _ hΦ, one_mul]
    rw [ite_eq_right (by omega), hj, map_sub, coeff_succ_X_mul,
      coeff_succ_pow_succ_eq_coeff_pow_mul_derivative, mul_comm, sub_self]

/-- Expanding a series `A` in powers of the coordinate `X / Φ` and weighting by the logarithmic
Jacobian recovers its coefficients: the coefficient of `Xⁿ` in `A(X / Φ) (1 - X Φ' / Φ) Φⁿ` is
the coefficient of `Xⁿ` in `A`. Here `1 / Φ` is `Ring.inverse Φ`. -/
theorem coeff_subst_X_mul_inverse_mul_mul_pow {Φ : R⟦X⟧} (hΦ : IsUnit Φ) (A : R⟦X⟧) (n : ℕ) :
    coeff n (A.subst (X * Ring.inverse Φ) * (1 - X * d⁄dX Φ * Ring.inverse Φ) * Φ ^ n) =
      coeff n A := by
  have hH : constantCoeff (X * Ring.inverse Φ) = 0 := by simp
  have hc (k : ℕ) : (1 - X * d⁄dX Φ * Ring.inverse Φ) * Φ ^ n * (X * Ring.inverse Φ) ^ k =
      (1 - X * d⁄dX Φ * Ring.inverse Φ) * (X * Ring.inverse Φ) ^ k * Φ ^ n := by ring
  -- Put the Jacobian weight before the substitution to match coeff_mul_subst_eq_sum_range.
  rw [show A.subst (X * Ring.inverse Φ) * (1 - X * d⁄dX Φ * Ring.inverse Φ) * Φ ^ n =
      (1 - X * d⁄dX Φ * Ring.inverse Φ) * Φ ^ n * A.subst (X * Ring.inverse Φ) by ring,
    coeff_mul_subst_eq_sum_range _ _ hH,
    sum_eq_single n (fun k _ hkn => ?_) (fun hn => absurd (self_mem_range_succ n) hn)]
  · rw [hc, coeff_mul_X_mul_inverse_pow_mul_pow hΦ, ite_eq_left rfl, smul_eq_mul, mul_one]
  · rw [hc, coeff_mul_X_mul_inverse_pow_mul_pow hΦ, ite_eq_right hkn, smul_zero]

/-- **The Lagrange–Bürmann formula.** If `T` is the compositional inverse of `X / Φ`, in the sense
that `T (X / Φ) = X` with `1 / Φ = Ring.inverse Φ`, then for every series `G` the coefficient of
`Xⁿ` in `G(T)` is the coefficient of `Xⁿ` in `G (1 - X Φ' / Φ) Φⁿ`. -/
theorem coeff_subst_eq_coeff_mul_pow {Φ T : R⟦X⟧} (hT : T.subst (X * Ring.inverse Φ) = X)
    (G : R⟦X⟧) (n : ℕ) :
    coeff n (G.subst T) = coeff n (G * (1 - X * d⁄dX Φ * Ring.inverse Φ) * Φ ^ n) := by
  have hΦ := isUnit_of_subst_X_mul_inverse_eq_X hT
  have hH : constantCoeff (X * Ring.inverse Φ) = 0 := by simp
  have hT0 : constantCoeff T = 0 := by
    simpa [constantCoeff_subst_of_constantCoeff_zero' (R := R) hH] using congrArg constantCoeff hT
  have hcomp : PowerSeries.subst (X * Ring.inverse Φ : R⟦X⟧) (G.subst T) = G := by
    rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hT0)
      (HasSubst.of_constantCoeff_zero' hH) G, hT, X_subst]
  rw [← coeff_subst_X_mul_inverse_mul_mul_pow hΦ (G.subst T) n, hcomp]

/-- **The Lagrange inversion formula.** If `T` is the compositional inverse of `X / Φ`, in the
sense that `T (X / Φ) = X` with `1 / Φ = Ring.inverse Φ`, so that `T = X Φ(T)`, then for every
series `G` and `n ≥ 1`, `n` times the coefficient of `Xⁿ` in `G(T)` is the coefficient of `Xⁿ⁻¹`
in `G' Φⁿ`. This holds over any commutative ring. -/
theorem natCast_mul_coeff_subst_eq_coeff_derivative_mul_pow {Φ T : R⟦X⟧}
    (hT : T.subst (X * Ring.inverse Φ) = X) (G : R⟦X⟧) {n : ℕ} (hn : n ≠ 0) :
    (n : R) * coeff n (G.subst T) = coeff (n - 1) (d⁄dX G * Φ ^ n) := by
  have hΦ := isUnit_of_subst_X_mul_inverse_eq_X hT
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  have hder := congrArg (coeff m) (Derivation.leibniz (d⁄dX) G (Φ ^ (m + 1)))
  rw [derivative_pow, Nat.add_sub_cancel, coeff_derivative,
    ← map_natCast (C (R := R)) (m + 1)] at hder
  have hΦm : Φ ^ (m + 1) * Ring.inverse Φ = Φ ^ m := by
    rw [pow_succ, mul_assoc, Ring.mul_inverse_cancel _ hΦ, mul_one]
  have he : G * (1 - X * d⁄dX Φ * Ring.inverse Φ) * Φ ^ (m + 1) =
      G * Φ ^ (m + 1) - X * (G * Φ ^ m * d⁄dX Φ) := by
    rw [← hΦm]; ring
  rw [coeff_subst_eq_coeff_mul_pow hT, he, map_sub, coeff_succ_X_mul, Nat.add_sub_cancel]
  have h2 : G * (C ((m + 1 : ℕ) : R) * Φ ^ m * d⁄dX Φ) =
      C ((m + 1 : ℕ) : R) * (G * Φ ^ m * d⁄dX Φ) := by ring
  simp only [smul_eq_mul] at hder
  rw [map_add, h2, coeff_C_mul] at hder
  push_cast at hder ⊢
  rw [mul_comm (d⁄dX G)]
  linear_combination hder

/-- **Lagrange inversion for `Φ = 1 + X C`.** If `T` is the compositional inverse of
`X / (1 + X C)`, so that `T = X (1 + T C(T))`, then for `n ≥ 1`, `n` times the coefficient of
`Xⁿ` in `C(T)` is the coefficient of `Xⁿ⁺¹` in `(1 + X C)ⁿ`; for `n = 0` both sides vanish. -/
theorem natCast_mul_coeff_subst_eq_coeff_succ_one_add_X_mul_pow {C T : R⟦X⟧}
    (hT : T.subst (X * Ring.inverse (1 + X * C)) = X) (n : ℕ) :
    (n : R) * coeff n (C.subst T) = coeff (n + 1) ((1 + X * C) ^ n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff_one]
  rw [natCast_mul_coeff_subst_eq_coeff_derivative_mul_pow hT C hn]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  have h := coeff_succ_pow_succ_eq_coeff_pow_mul_derivative (1 + X * C) (m + 1)
  have hd : d⁄dX (1 + X * C) = C + X * d⁄dX C := by simp [mul_comm]
  have hp : (1 + X * C) ^ (m + 1 + 1) =
      (1 + X * C) ^ (m + 1) + X * (C * (1 + X * C) ^ (m + 1)) := by ring
  have hdprod : (1 + X * C) ^ (m + 1) * (C + X * d⁄dX C) =
      C * (1 + X * C) ^ (m + 1) + X * (d⁄dX C * (1 + X * C) ^ (m + 1)) := by ring
  rw [hp, hd, hdprod] at h
  simp only [map_add, coeff_succ_X_mul] at h
  rw [Nat.add_sub_cancel]
  linear_combination -h

end PowerSeries
