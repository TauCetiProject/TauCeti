/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Substitution

import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Lagrange–Bürmann inversion over commutative rings

A formal power series satisfying `T = X * Φ.subst T` admits a substitution
coefficient formula over any commutative ring.

* `PowerSeries.coeff_succ_subst_eq_coeff_mul_pow_sub_of_eq_X_mul_subst` gives the
  coefficient itself, including in positive characteristic.
* `PowerSeries.natCast_mul_coeff_subst_eq_coeff_derivative_mul_pow_of_eq_X_mul_subst`
  gives the coefficient formula for an arbitrary outer series.
* `PowerSeries.natCast_mul_coeff_pow_eq_natCast_mul_coeff_pow_of_eq_X_mul_aeval`
  gives the power coefficient formula for a polynomial defining equation.
-/

public section

namespace PowerSeries

variable {R : Type*}

section CommSemiring

variable [CommSemiring R]

/- The coefficient transform and its recursion adapt the proof in Axiom's LogNarayana,
`LogNarayana/PowerSeries/LagrangeInversion.lean`, lines 68–158 of commit
`cf3bd805578d9dfb6ce497f38a2751bd47327e2e`
(<https://github.com/AxiomMath/LogNarayana/blob/cf3bd805578d9dfb6ce497f38a2751bd47327e2e/LogNarayana/PowerSeries/LagrangeInversion.lean#L68-L158>).
The consecutive-power identity is supplied by the existing power series derivative API. -/
private noncomputable def coefficientSeries (Φ G : R⟦X⟧) : R⟦X⟧ :=
  mk fun n => coeff n (G * Φ ^ n)

private theorem coefficientSeries_add (Φ G H : R⟦X⟧) :
    coefficientSeries Φ (G + H) = coefficientSeries Φ G + coefficientSeries Φ H := by
  ext n
  simp [coefficientSeries, add_mul]

private theorem coefficientSeries_C (Φ : R⟦X⟧) (r : R) :
    coefficientSeries Φ (C r) = C r * coefficientSeries Φ 1 := by
  ext n
  simp [coefficientSeries, coeff_C_mul]

private theorem coefficientSeries_X_mul (Φ G : R⟦X⟧) :
    coefficientSeries Φ (X * G) = X * coefficientSeries Φ (Φ * G) := by
  ext n
  cases n with
  | zero => simp [coefficientSeries]
  | succ n =>
    simp only [coefficientSeries, coeff_mk, mul_assoc, coeff_succ_X_mul, pow_succ]
    ring_nf

end CommSemiring

variable [CommRing R]

private theorem hasSubst_of_eq_X_mul_subst {Φ T : R⟦X⟧}
    (hT : T = X * Φ.subst T) : HasSubst T :=
  .of_constantCoeff_zero' (by simpa using congrArg constantCoeff hT)

private theorem coefficientSeries_eq {Φ T : R⟦X⟧} (hT : T = X * Φ.subst T) (G : R⟦X⟧) :
    coefficientSeries Φ G = coefficientSeries Φ 1 * G.subst T := by
  have hS := hasSubst_of_eq_X_mul_subst hT
  let M : R⟦X⟧ → R⟦X⟧ := fun A => coefficientSeries Φ A - coefficientSeries Φ 1 * A.subst T
  have hsplit (A : R⟦X⟧) :
      M A = C (constantCoeff A) * M 1 + X * M (Φ * mk (fun n => coeff (n + 1) A)) := by
    conv_lhs => rw [A.eq_X_mul_shift_add_const]
    simp only [M, coefficientSeries_add, coefficientSeries_C, coefficientSeries_X_mul,
      subst_add hS, subst_mul hS, subst_X hS, subst_C, subst_one T]
    change _ - coefficientSeries Φ 1 * (_ + C (constantCoeff A)) = _
    linear_combination -(coefficientSeries Φ 1 * (mk (fun n => coeff (n + 1) A)).subst T) * hT
  have hM : ∀ (n : ℕ) (A : R⟦X⟧), coeff n (M A) = 0 := by
    intro n
    induction n with
    | zero =>
      intro A
      rw [hsplit]
      simp [M, subst_one T]
    | succ n ih =>
      intro A
      rw [hsplit, map_add, coeff_succ_X_mul, ih]
      simp [M, subst_one T]
  apply sub_eq_zero.mp
  ext n
  simpa only [map_zero] using hM n G

private theorem coefficientSeries_one_mul {Φ T : R⟦X⟧} (hT : T = X * Φ.subst T) :
    coefficientSeries Φ 1 * (1 - X * (d⁄dX Φ).subst T) = 1 := by
  have h : coefficientSeries Φ 1 - X * coefficientSeries Φ (d⁄dX Φ) = 1 := by
    ext n
    cases n with
    | zero => simp [coefficientSeries]
    | succ n =>
      rw [map_sub, coeff_succ_X_mul]
      simp [coefficientSeries, coeff_succ_pow_succ_eq_coeff_pow_mul_derivative, mul_comm]
  rw [coefficientSeries_eq hT (d⁄dX Φ)] at h
  linear_combination h

/-- If `T = X Φ(T)`, the coefficient of `Xⁿ⁺¹` in `G(T)` is the coefficient there of
`G Φⁿ⁺¹` minus the coefficient of `Xⁿ` in `G Φ' Φⁿ`. -/
theorem coeff_succ_subst_eq_coeff_mul_pow_sub_of_eq_X_mul_subst
    {Φ T : R⟦X⟧} (hT : T = X * Φ.subst T) (G : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) (G.subst T) =
      coeff (n + 1) (G * Φ ^ (n + 1)) - coeff n (G * d⁄dX Φ * Φ ^ n) := by
  have h : G.subst T = coefficientSeries Φ G - X * coefficientSeries Φ (G * d⁄dX Φ) := by
    rw [coefficientSeries_eq hT G, coefficientSeries_eq hT (G * d⁄dX Φ),
      subst_mul (hasSubst_of_eq_X_mul_subst hT)]
    linear_combination -(G.subst T) * coefficientSeries_one_mul hT
  simpa only [map_sub, coeff_succ_X_mul, coefficientSeries, coeff_mk] using
    congrArg (coeff (n + 1)) h

/-- If `T = X Φ(T)`, then `n [Xⁿ] G(T) = [Xⁿ⁻¹] G' Φⁿ` for positive `n`. -/
theorem natCast_mul_coeff_subst_eq_coeff_derivative_mul_pow_of_eq_X_mul_subst
    {Φ T : R⟦X⟧} (hT : T = X * Φ.subst T) (G : R⟦X⟧) {n : ℕ} (hn : n ≠ 0) :
    (n : R) * coeff n (G.subst T) = coeff (n - 1) (d⁄dX G * Φ ^ n) := by
  have hS := hasSubst_of_eq_X_mul_subst hT
  let U := 1 - X * (d⁄dX Φ).subst T
  have hU : coefficientSeries Φ 1 * U = 1 := coefficientSeries_one_mul hT
  have hDT : X * (d⁄dX T) * U = T := by
    have h := congrArg (derivative (R := R)) hT
    rw [Derivation.leibniz, derivative_X, derivative_subst hS] at h
    simp only [smul_eq_mul, mul_one] at h
    dsimp [U]
    linear_combination X * h - hT
  have hkey : X * d⁄dX (G.subst T) = coefficientSeries Φ (X * d⁄dX G) := by
    rw [derivative_subst hS, coefficientSeries_eq hT, subst_mul hS, subst_X hS]
    linear_combination -(X * (d⁄dX T) * (d⁄dX G).subst T) * hU +
      (coefficientSeries Φ 1 * (d⁄dX G).subst T) * hDT
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  have hc := congrArg (coeff (m + 1)) hkey
  rw [coeff_succ_X_mul, coeff_derivative] at hc
  rw [Nat.add_sub_cancel]
  simpa only [coefficientSeries, coeff_mk, mul_assoc, coeff_succ_X_mul, Nat.cast_succ,
    mul_comm (coeff (m + 1) (G.subst T))] using hc

/-- Power coefficient form of Lagrange inversion for a polynomial defining equation. -/
theorem natCast_mul_coeff_pow_eq_natCast_mul_coeff_pow_of_eq_X_mul_aeval
    {φ : Polynomial R} {T : R⟦X⟧} (hT : T = X * Polynomial.aeval T φ)
    {k n : ℕ} (hkn : k ≤ n) :
    (n : R) * coeff n (T ^ k) = (k : R) * (φ ^ n).coeff (n - k) := by
  have hS : HasSubst T := .of_constantCoeff_zero' (by simpa using congrArg constantCoeff hT)
  have h : T = X * (φ : R⟦X⟧).subst T := by rwa [subst_coe hS]
  rcases eq_or_ne n 0 with rfl | hn
  · have : k = 0 := Nat.eq_zero_of_le_zero hkn
    subst k
    simp
  have hc := natCast_mul_coeff_subst_eq_coeff_derivative_mul_pow_of_eq_X_mul_subst h
    (X ^ k) hn
  rw [subst_pow hS, subst_X hS, derivative_X_pow] at hc
  rcases k with _ | k
  · simpa using hc
  · rw [Nat.add_sub_cancel, mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (by omega),
      show n - 1 - k = n - (k + 1) by omega, ← Polynomial.coe_pow, Polynomial.coeff_coe] at hc
    exact hc

end PowerSeries
