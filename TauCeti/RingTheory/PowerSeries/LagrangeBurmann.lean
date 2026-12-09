/-
Copyright (c) 2026 Bastiaan J Braams and The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The Lagrange–Bürmann formula for formal power series

Let `Φ` and `T` be formal power series over a commutative ring satisfying `T = X Φ(T)`.
The Lagrange–Bürmann formula expresses the coefficients of a composite `G(T)` through powers of
`Φ`, even when `Φ` is a nonunit.

## Main results

* `PowerSeries.eq_X_mul_subst_of_subst_X_mul_inv_eq_X` derives the implicit equation
  from a compositional inverse of `X / Φ` over a field.
* `PowerSeries.constantCoeff_eq_zero_of_eq_X_mul_subst` and
  `PowerSeries.hasSubst_of_eq_X_mul_subst` show that a solution `T` has zero constant coefficient
  and admits substitution, and `PowerSeries.subst_ne_zero_of_eq_X_mul_subst` that substituting it
  into a series with nonzero constant coefficient gives a nonzero series.
* `PowerSeries.mk_coeff_mul_pow_mul_one_sub_eq_subst_of_eq_X_mul_subst` gives the
  generating-function identity for `G(T)`.
* `PowerSeries.coeff_succ_subst_eq_coeff_mul_pow_sub_of_eq_X_mul_subst` gives the coefficient
  of `Xⁿ⁺¹` in `G(T)` as `[Xⁿ⁺¹] G Φⁿ⁺¹ - [Xⁿ] G Φ' Φⁿ`.
* `PowerSeries.coeff_subst_mul_derivative_of_eq_X_mul_subst` gives the coefficient of `Xⁿ` in
  `G(T) T'` as `[Xⁿ] G Φⁿ⁺¹`.
* `PowerSeries.natCast_mul_coeff_subst_eq_coeff_derivative_mul_pow_of_eq_X_mul_subst` gives
  `n [Xⁿ] G(T) = [Xⁿ⁻¹] G' Φⁿ` for `n ≥ 1`.
* `PowerSeries.natCast_mul_coeff_subst_eq_coeff_succ_one_add_X_mul_pow` gives
  `n [Xⁿ] C(T) = [Xⁿ⁺¹] (1 + X C)ⁿ` for `Φ = 1 + X C`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999,
  Theorem 5.4.2 and Corollary 5.4.3.

The specialization to `Φ = 1 + X C` is adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file
`DLMFMathlib/RingTheory/PowerSeries/LagrangeBurmann.lean`.
-/

public section

namespace PowerSeries

variable {R : Type*}

/-- If `T` is a compositional inverse of `X / Φ` over a field, then `T = X Φ(T)`. -/
theorem eq_X_mul_subst_of_subst_X_mul_inv_eq_X {K : Type*} [Field K] {Φ T : K⟦X⟧}
    (hT : T.subst (X * Φ⁻¹) = X) : T = X * Φ.subst T := by
  have hP0 : constantCoeff (X * Φ⁻¹) = 0 := by simp
  have hT0 : constantCoeff T = 0 := by
    simpa [constantCoeff_subst_of_constantCoeff_zero' hP0] using congrArg constantCoeff hT
  have hlin : coeff 1 T * coeff 1 (X * Φ⁻¹) = 1 := by
    simpa only [coeff_one_subst hP0, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply,
      coeff_one_X] using congrArg (coeff 1) hT
  have hΦ : constantCoeff Φ ≠ 0 := by
    intro h
    simp [coeff_succ_X_mul, h] at hlin
  have hS : HasSubst T := .of_constantCoeff_zero' hT0
  have hT1 : IsUnit (coeff 1 T) :=
    .of_mul_eq_one_right (coeff 1 (X * Φ⁻¹)) ((mul_comm _ _).trans hlin)
  have hcoord := T.subst_eq_X_of_subst_eq_X hT0 hT1 (.of_constantCoeff_zero' hP0) hT
  rw [subst_mul hS, subst_X hS] at hcoord
  rw [← hcoord, mul_assoc, ← subst_mul hS, PowerSeries.inv_mul_cancel _ hΦ, subst_one, mul_one]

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

/-- A solution of `T = X Φ(T)` has zero constant coefficient. -/
theorem constantCoeff_eq_zero_of_eq_X_mul_subst {Φ T : R⟦X⟧}
    (hT : T = X * Φ.subst T) : constantCoeff T = 0 := by
  simpa using congrArg constantCoeff hT

/-- A solution of `T = X Φ(T)` can be substituted into other power series. -/
theorem hasSubst_of_eq_X_mul_subst {Φ T : R⟦X⟧}
    (hT : T = X * Φ.subst T) : HasSubst T :=
  .of_constantCoeff_zero' (constantCoeff_eq_zero_of_eq_X_mul_subst hT)

/-- If `T = X Φ(T)`, substituting `T` into a series with nonzero constant coefficient gives a
nonzero series, since the substitution keeps the constant coefficient. -/
theorem subst_ne_zero_of_eq_X_mul_subst {Φ T F : R⟦X⟧} (hT : T = X * Φ.subst T)
    (hF : constantCoeff F ≠ 0) : F.subst T ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  rw [constantCoeff_subst_of_constantCoeff_zero' (constantCoeff_eq_zero_of_eq_X_mul_subst hT),
    map_zero] at this
  exact hF this

private theorem coefficientSeries_eq {Φ T : R⟦X⟧} (hT : T = X * Φ.subst T) (G : R⟦X⟧) :
    coefficientSeries Φ G = coefficientSeries Φ 1 * G.subst T := by
  have hS := hasSubst_of_eq_X_mul_subst hT
  let M : R⟦X⟧ → R⟦X⟧ := fun A => coefficientSeries Φ A - coefficientSeries Φ 1 * A.subst T
  have hsplit (A : R⟦X⟧) :
      M A = C (constantCoeff A) * M 1 + X * M (Φ * mk (fun n => coeff (n + 1) A)) := by
    conv_lhs => rw [A.eq_X_mul_shift_add_const]
    simp only [M, coefficientSeries_add, coefficientSeries_C, coefficientSeries_X_mul,
      subst_add hS, subst_mul hS, subst_X hS, subst_C, ← C_apply, subst_one T]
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

/-- If `T = X Φ(T)`, the series with coefficients `[Xⁿ] G Φⁿ`, multiplied by
`1 - X Φ'(T)`, equals `G(T)`. -/
theorem mk_coeff_mul_pow_mul_one_sub_eq_subst_of_eq_X_mul_subst
    {Φ T : R⟦X⟧} (hT : T = X * Φ.subst T) (G : R⟦X⟧) :
    mk (fun n => coeff n (G * Φ ^ n)) * (1 - X * (d⁄dX Φ).subst T) = G.subst T := by
  rw [← coefficientSeries, coefficientSeries_eq hT G, mul_right_comm,
    coefficientSeries_one_mul hT, one_mul]

/-- If `T = X Φ(T)`, the coefficient of `Xⁿ⁺¹` in `G(T)` is the coefficient there of
`G Φⁿ⁺¹` minus the coefficient of `Xⁿ` in `G Φ' Φⁿ`. -/
theorem coeff_succ_subst_eq_coeff_mul_pow_sub_of_eq_X_mul_subst
    {Φ T : R⟦X⟧} (hT : T = X * Φ.subst T) (G : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) (G.subst T) =
      coeff (n + 1) (G * Φ ^ (n + 1)) - coeff n (G * d⁄dX Φ * Φ ^ n) := by
  have hmul :
      coefficientSeries Φ G * (d⁄dX Φ).subst T = coefficientSeries Φ (G * d⁄dX Φ) := by
    rw [coefficientSeries_eq hT G, coefficientSeries_eq hT (G * d⁄dX Φ),
      subst_mul (hasSubst_of_eq_X_mul_subst hT), mul_assoc]
  have h := mk_coeff_mul_pow_mul_one_sub_eq_subst_of_eq_X_mul_subst hT G
  rw [← coefficientSeries, mul_sub, mul_one, mul_left_comm, hmul] at h
  simpa only [map_sub, coeff_succ_X_mul, coefficientSeries, coeff_mk] using
    congrArg (coeff (n + 1)) h.symm

/-- **Lagrange–Bürmann formula against the derivative.** If `T = X Φ(T)`, the coefficient of
`Xⁿ` in `G(T) T'` is the coefficient of `Xⁿ` in `G Φⁿ⁺¹`. This is the formal form of the residue
identity `res_w w⁻ⁿ⁻¹ G(T(w)) T'(w) = res_t t⁻ⁿ⁻¹ G(t) Φ(t)ⁿ⁺¹`. -/
theorem coeff_subst_mul_derivative_of_eq_X_mul_subst {Φ T : R⟦X⟧}
    (hT : T = X * Φ.subst T) (G : R⟦X⟧) (n : ℕ) :
    coeff n (G.subst T * d⁄dX T) = coeff n (G * Φ ^ (n + 1)) := by
  have hS := hasSubst_of_eq_X_mul_subst hT
  set V : R⟦X⟧ := 1 - X * (d⁄dX Φ).subst T
  have hV : IsUnit V := by
    rw [isUnit_iff_constantCoeff]
    simp [V]
  -- Differentiating `T = X Φ(T)` gives `T' (1 - X Φ'(T)) = Φ(T)`.
  have hD : d⁄dX T * V = Φ.subst T := by
    have h := congrArg (derivative (R := R)) hT
    rw [Derivation.leibniz, derivative_X, derivative_subst hS] at h
    simp only [smul_eq_mul, mul_one] at h
    linear_combination h
  -- Both `G(T) T'` and the series of coefficients of `G Φⁿ⁺¹` give `(G Φ)(T)` after
  -- multiplication by the unit `1 - X Φ'(T)`.
  have hM := mk_coeff_mul_pow_mul_one_sub_eq_subst_of_eq_X_mul_subst hT (G * Φ)
  rw [subst_mul hS] at hM
  have hEq : G.subst T * d⁄dX T = mk fun n => coeff n (G * Φ * Φ ^ n) :=
    hV.mul_left_injective (by
      dsimp only
      rw [mul_assoc, hD, ← hM])
  rw [hEq, coeff_mk, mul_assoc, ← pow_succ']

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

/-- **Lagrange inversion for `Φ = 1 + X C`.** If `T = X Φ(T)`, then for `n ≥ 1`, `n` times
the coefficient of `Xⁿ` in `C(T)` is the coefficient of `Xⁿ⁺¹` in `(1 + X C)ⁿ`. For `n = 0` both
sides vanish. -/
theorem natCast_mul_coeff_subst_eq_coeff_succ_one_add_X_mul_pow {C T : R⟦X⟧}
    (hT : T = X * (1 + X * C).subst T) (n : ℕ) :
    (n : R) * coeff n (C.subst T) = coeff (n + 1) ((1 + X * C) ^ n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff_one]
  rw [natCast_mul_coeff_subst_eq_coeff_derivative_mul_pow_of_eq_X_mul_subst hT C hn]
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
