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

Let `Φ` be a formal power series over a field with nonzero constant coefficient, and let `T` be
the compositional inverse of `X / Φ`, so that `T (X / Φ) = X`; equivalently `T = X Φ(T)`. The
Lagrange–Bürmann formula expresses the coefficients of a composite `G(T)` through powers of `Φ`:

`[Xⁿ] G(T) = [Xⁿ] G (1 - X Φ' / Φ) Φⁿ`, and `n [Xⁿ] G(T) = [Xⁿ⁻¹] G' Φⁿ` for `n ≥ 1`.

The proof expands `G(T)` in powers of `X / Φ` and uses that the logarithmic Jacobian
`1 - X Φ' / Φ` of `X / Φ` extracts exactly one coefficient from each power. All sums are finite,
so no convergence assumption enters.

## Main results

* `PowerSeries.coeff_mul_subst_eq_sum_range`: a finite coefficient formula for `g * f(q)`.
* `PowerSeries.constantCoeff_ne_zero_of_subst_X_mul_inv_eq_X`: a compositional inverse of
  `X / Φ` exists only if `Φ` has nonzero constant coefficient.
* `PowerSeries.coeff_mul_X_mul_inv_pow_mul_pow`: the logarithmic Jacobian of `X / Φ` against the
  powers `(X / Φ)ᵏ Φⁿ`.
* `PowerSeries.coeff_subst_eq_coeff_mul_pow`: the Lagrange–Bürmann formula
  `[Xⁿ] G(T) = [Xⁿ] G (1 - X Φ' / Φ) Φⁿ`.
* `PowerSeries.natCast_mul_coeff_subst_eq_coeff_derivative_mul_pow`: the Lagrange inversion
  formula `n [Xⁿ] G(T) = [Xⁿ⁻¹] G' Φⁿ`.
* `PowerSeries.natCast_mul_coeff_subst_eq_coeff_succ_one_add_X_mul_pow`: for `Φ = 1 + X C`,
  `n [Xⁿ] C(T) = [Xⁿ⁺¹] (1 + X C)ⁿ`.
* `PowerSeries.coeff_subst_X_mul_inv_mul_mul_pow`: the identity behind the formula,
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

/-- A finite coefficient formula for a weighted substitution: if `q` has zero constant
coefficient, then the coefficient of `Xⁿ` in `g * f(q)` only involves the first `n + 1`
coefficients of `f`. -/
theorem coeff_mul_subst_eq_sum_range {R : Type*} [CommRing R] (g f : R⟦X⟧) {q : R⟦X⟧}
    (hq : constantCoeff q = 0) (n : ℕ) :
    coeff n (g * f.subst q) = ∑ k ∈ range (n + 1), coeff k f * coeff n (g * q ^ k) := by
  set P : R⟦X⟧ := ∑ k ∈ range (n + 1), C (coeff k f) * q ^ k
  have hdvd : X ^ (n + 1) ∣ f.subst q - P := by
    rw [X_pow_dvd_iff]
    intro m hm
    simp only [P, map_sub, coeff_subst_eq_sum_range_of_lt f hq hm, map_sum, coeff_C_mul,
      smul_eq_mul, sub_self]
  obtain ⟨S, hS⟩ := hdvd
  rw [show f.subst q = P + X ^ (n + 1) * S by rw [← hS]; ring, mul_add, map_add,
    mul_left_comm, coeff_X_pow_mul', ite_eq_right (by omega), add_zero, mul_sum, map_sum]
  exact sum_congr rfl fun k _ => by rw [mul_left_comm, coeff_C_mul]

variable {K : Type*} [Field K]

/-- If `T (X / Φ) = X` for some series `T`, then `Φ` has nonzero constant coefficient: otherwise
`Φ⁻¹ = 0` and the substitution would be constant. -/
theorem constantCoeff_ne_zero_of_subst_X_mul_inv_eq_X {Φ T : K⟦X⟧}
    (hT : T.subst (X * Φ⁻¹) = X) : constantCoeff Φ ≠ 0 := by
  intro h
  have h1 := congrArg (coeff 1) hT
  rw [coeff_one_subst (by simp) T, PowerSeries.inv_eq_zero.mpr h] at h1
  simp at h1

/-- The logarithmic Jacobian `1 - X Φ' / Φ` of the coordinate `X / Φ` extracts one coefficient
from the powers of the coordinate: the coefficient of `Xⁿ` in `(1 - X Φ' / Φ) (X / Φ)ᵏ Φⁿ` is `1`
if `k = n` and `0` otherwise. -/
theorem coeff_mul_X_mul_inv_pow_mul_pow {Φ : K⟦X⟧} (hΦ : constantCoeff Φ ≠ 0) (k n : ℕ) :
    coeff n ((1 - X * d⁄dX Φ * Φ⁻¹) * (X * Φ⁻¹) ^ k * Φ ^ n) = if k = n then 1 else 0 := by
  rcases lt_or_ge n k with hnk | hkn
  · rw [mul_pow, show (1 - X * d⁄dX Φ * Φ⁻¹) * (X ^ k * Φ⁻¹ ^ k) * Φ ^ n =
      X ^ k * ((1 - X * d⁄dX Φ * Φ⁻¹) * Φ⁻¹ ^ k * Φ ^ n) by ring, coeff_X_pow_mul',
      ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
  have hΦk : Φ⁻¹ ^ k * Φ ^ k = 1 := by
    rw [← mul_pow, PowerSeries.inv_mul_cancel _ hΦ, one_pow]
  have he : (1 - X * d⁄dX Φ * Φ⁻¹) * (X * Φ⁻¹) ^ k * Φ ^ (k + j) =
      X ^ k * (Φ ^ j - X * (d⁄dX Φ * (Φ⁻¹ * Φ ^ j))) := by
    rw [mul_pow, pow_add]
    linear_combination (X ^ k * (Φ ^ j - X * (d⁄dX Φ * (Φ⁻¹ * Φ ^ j)))) * hΦk
  rw [he, coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel_left]
  cases j with
  | zero => simp
  | succ j =>
    have hj : Φ⁻¹ * Φ ^ (j + 1) = Φ ^ j := by
      rw [pow_succ', ← mul_assoc, PowerSeries.inv_mul_cancel _ hΦ, one_mul]
    rw [ite_eq_right (by omega), hj, map_sub, coeff_succ_X_mul,
      coeff_succ_pow_succ_eq_coeff_pow_mul_derivative, mul_comm, sub_self]

/-- Expanding a series `A` in powers of the coordinate `X / Φ` and weighting by the logarithmic
Jacobian recovers its coefficients: the coefficient of `Xⁿ` in `A(X / Φ) (1 - X Φ' / Φ) Φⁿ` is
the coefficient of `Xⁿ` in `A`. -/
theorem coeff_subst_X_mul_inv_mul_mul_pow {Φ : K⟦X⟧} (hΦ : constantCoeff Φ ≠ 0) (A : K⟦X⟧)
    (n : ℕ) :
    coeff n (A.subst (X * Φ⁻¹) * (1 - X * d⁄dX Φ * Φ⁻¹) * Φ ^ n) = coeff n A := by
  have hH : constantCoeff (X * Φ⁻¹) = 0 := by simp
  have hc (k : ℕ) : (1 - X * d⁄dX Φ * Φ⁻¹) * Φ ^ n * (X * Φ⁻¹) ^ k =
      (1 - X * d⁄dX Φ * Φ⁻¹) * (X * Φ⁻¹) ^ k * Φ ^ n := by ring
  rw [show A.subst (X * Φ⁻¹) * (1 - X * d⁄dX Φ * Φ⁻¹) * Φ ^ n =
      (1 - X * d⁄dX Φ * Φ⁻¹) * Φ ^ n * A.subst (X * Φ⁻¹) by ring,
    coeff_mul_subst_eq_sum_range _ _ hH,
    sum_eq_single n (fun k _ hkn => ?_) (fun hn => absurd (self_mem_range_succ n) hn)]
  · rw [hc, coeff_mul_X_mul_inv_pow_mul_pow hΦ, ite_eq_left rfl, mul_one]
  · rw [hc, coeff_mul_X_mul_inv_pow_mul_pow hΦ, ite_eq_right hkn, mul_zero]

/-- **The Lagrange–Bürmann formula.** If `Φ` has nonzero constant coefficient and `T` is the
compositional inverse of `X / Φ`, in the sense that `T (X / Φ) = X`, then for every series `G`
the coefficient of `Xⁿ` in `G(T)` is the coefficient of `Xⁿ` in `G (1 - X Φ' / Φ) Φⁿ`. -/
theorem coeff_subst_eq_coeff_mul_pow {Φ T : K⟦X⟧} (hT : T.subst (X * Φ⁻¹) = X) (G : K⟦X⟧)
    (n : ℕ) :
    coeff n (G.subst T) = coeff n (G * (1 - X * d⁄dX Φ * Φ⁻¹) * Φ ^ n) := by
  have hΦ := constantCoeff_ne_zero_of_subst_X_mul_inv_eq_X hT
  have hH : constantCoeff (X * Φ⁻¹) = 0 := by simp
  have hT0 : constantCoeff T = 0 := by
    simpa [constantCoeff_subst_of_constantCoeff_zero' (R := K) hH] using congrArg constantCoeff hT
  have hcomp : PowerSeries.subst (X * Φ⁻¹ : K⟦X⟧) (G.subst T) = G := by
    rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hT0)
      (HasSubst.of_constantCoeff_zero' hH) G, hT, X_subst]
  rw [← coeff_subst_X_mul_inv_mul_mul_pow hΦ (G.subst T) n, hcomp]

/-- **The Lagrange inversion formula.** If `Φ` has nonzero constant coefficient and `T` is the
compositional inverse of `X / Φ`, so that `T = X Φ(T)`, then for every series `G` and `n ≥ 1`,
`n` times the coefficient of `Xⁿ` in `G(T)` is the coefficient of `Xⁿ⁻¹` in `G' Φⁿ`. -/
theorem natCast_mul_coeff_subst_eq_coeff_derivative_mul_pow {Φ T : K⟦X⟧}
    (hT : T.subst (X * Φ⁻¹) = X) (G : K⟦X⟧) {n : ℕ} (hn : n ≠ 0) :
    (n : K) * coeff n (G.subst T) = coeff (n - 1) (d⁄dX G * Φ ^ n) := by
  have hΦ := constantCoeff_ne_zero_of_subst_X_mul_inv_eq_X hT
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  have hder := congrArg (coeff m) (Derivation.leibniz (d⁄dX) G (Φ ^ (m + 1)))
  rw [derivative_pow, Nat.add_sub_cancel, coeff_derivative,
    ← map_natCast (C (R := K)) (m + 1)] at hder
  have hΦm : Φ ^ (m + 1) * Φ⁻¹ = Φ ^ m := by
    rw [pow_succ, mul_assoc, PowerSeries.mul_inv_cancel _ hΦ, mul_one]
  have he : G * (1 - X * d⁄dX Φ * Φ⁻¹) * Φ ^ (m + 1) =
      G * Φ ^ (m + 1) - X * (G * Φ ^ m * d⁄dX Φ) := by
    rw [← hΦm]; ring
  rw [coeff_subst_eq_coeff_mul_pow hT, he, map_sub, coeff_succ_X_mul, Nat.add_sub_cancel]
  have h2 : G * (C ((m + 1 : ℕ) : K) * Φ ^ m * d⁄dX Φ) =
      C ((m + 1 : ℕ) : K) * (G * Φ ^ m * d⁄dX Φ) := by ring
  simp only [smul_eq_mul] at hder
  rw [map_add, h2, coeff_C_mul] at hder
  push_cast at hder ⊢
  rw [mul_comm (d⁄dX G)]
  linear_combination hder

/-- **Lagrange inversion for `Φ = 1 + X C`.** If `T` is the compositional inverse of
`X / (1 + X C)`, so that `T = X (1 + T C(T))`, then for `n ≥ 1`, `n` times the coefficient of
`Xⁿ` in `C(T)` is the coefficient of `Xⁿ⁺¹` in `(1 + X C)ⁿ`; for `n = 0` both sides vanish. -/
theorem natCast_mul_coeff_subst_eq_coeff_succ_one_add_X_mul_pow {C T : K⟦X⟧}
    (hT : T.subst (X * (1 + X * C)⁻¹) = X) (n : ℕ) :
    (n : K) * coeff n (C.subst T) = coeff (n + 1) ((1 + X * C) ^ n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff_one]
  rw [natCast_mul_coeff_subst_eq_coeff_derivative_mul_pow hT C hn]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  have h := coeff_succ_pow_succ_eq_coeff_pow_mul_derivative (1 + X * C) (m + 1)
  have hd : d⁄dX (1 + X * C) = C + X * d⁄dX C := by simp [mul_comm]
  rw [pow_succ, hd, mul_add, mul_add, mul_one, map_add, map_add,
    show (1 + X * C) ^ (m + 1) * (X * C) = X * (C * (1 + X * C) ^ (m + 1)) by ring,
    show (1 + X * C) ^ (m + 1) * (X * d⁄dX C) = X * (d⁄dX C * (1 + X * C) ^ (m + 1)) by ring,
    coeff_succ_X_mul, coeff_succ_X_mul, mul_comm ((1 + X * C) ^ (m + 1)) C] at h
  rw [Nat.add_sub_cancel]
  linear_combination -h

end PowerSeries
