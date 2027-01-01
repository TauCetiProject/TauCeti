/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.PowerSum
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# The generating series of the complete homogeneous, elementary and power sum symmetric functions

In the ring `Λ_R⟦t⟧` of power series over the symmetric functions, put
`H(t) = ∑ₙ hₙ tⁿ`, `E(t) = ∑ₙ eₙ tⁿ` and `P(t) = ∑_{n ≥ 1} pₙ tⁿ⁻¹`. In finitely many variables
`x₀, …, x_{d-1}` these are `∏ᵢ (1 - xᵢ t)⁻¹`, `∏ᵢ (1 + xᵢ t)` and `∑ᵢ xᵢ / (1 - xᵢ t)`, so

* `H(t) E(-t) = 1`, since `∏ᵢ (1 - xᵢ t)⁻¹ ∏ᵢ (1 - xᵢ t) = 1`;
* `H'(t) = P(t) H(t)`, since `P` is the logarithmic derivative of `H`;
* `E'(t) = P(-t) E(t)`, which follows from the first two by differentiating `H(t) E(-t) = 1`.

The first two are read off from finitely many variables, where they are the relation between the
`hₙ` and the `eₙ` and Newton's identities for the `hₙ`. The coefficients of `t^(m - 1)` in the
second and third are Newton's identities `m hₘ = ∑_{i = 1}^{m} pᵢ h_{m - i}` and
`m eₘ = ∑_{i = 1}^{m} (-1)^(i - 1) pᵢ e_{m - i}`.

Over a `ℚ`-algebra `R` the derivative relations integrate: `H(t) = exp (∑_{k ≥ 1} pₖ tᵏ / k)` and
`E(t) = exp (∑_{k ≥ 1} (-1)^(k - 1) pₖ tᵏ / k)`, the exponential being `PowerSeries.exp R`
substituted into a series over the `R`-algebra `Λ_R`.

## Main definitions

* `TauCeti.SymmetricFunction.hsymmSeries R`: `H(t) = ∑ₙ hₙ tⁿ`.
* `TauCeti.SymmetricFunction.esymmSeries R`: `E(t) = ∑ₙ eₙ tⁿ`.
* `TauCeti.SymmetricFunction.psumSeries R`: `P(t) = ∑_{n ≥ 1} pₙ tⁿ⁻¹`.

## Main results

* `TauCeti.SymmetricFunction.sum_antidiagonal_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm`
  and
  `TauCeti.SymmetricFunction.sum_antidiagonal_of_stableEsymm_mul_neg_one_pow_mul_of_stableHsymm`:
  the relations `∑_{i + j = m} hᵢ (-1)ʲ eⱼ = δ_{m0}` and `∑_{i + j = m} eᵢ (-1)ʲ hⱼ = δ_{m0}`.
* `TauCeti.SymmetricFunction.hsymmSeries_mul_rescale_esymmSeries`: `H(t) E(-t) = 1`, and
  `TauCeti.SymmetricFunction.rescale_hsymmSeries_mul_esymmSeries`: `H(-t) E(t) = 1`.
* `TauCeti.SymmetricFunction.derivative_hsymmSeries`: `H'(t) = P(t) H(t)`, and its coefficients
  `TauCeti.SymmetricFunction.mul_of_stableHsymm_eq_sum`, **Newton's identities** for the `hₙ`. In
  degree two this is `2 h₂ = p₁² + p₂` (`TauCeti.SymmetricFunction.two_mul_of_stableHsymm_two`).
* `TauCeti.SymmetricFunction.derivative_esymmSeries`: `E'(t) = P(-t) E(t)`.
* `TauCeti.SymmetricFunction.hsymmSeries_eq_subst_exp`,
  `TauCeti.SymmetricFunction.esymmSeries_eq_subst_exp`: over a `ℚ`-algebra,
  `H(t) = exp (∑_{k ≥ 1} pₖ tᵏ / k)` and `E(t) = exp (∑_{k ≥ 1} (-1)^(k - 1) pₖ tᵏ / k)`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2: the generating functions (2.2), (2.5) and (2.10), the relation (2.6)
  `H(t) E(-t) = 1`, and the logarithmic derivatives (2.10) and (2.10').
-/

public section

namespace TauCeti

namespace SymmetricFunction

open Finset DirectSum PowerSeries
open scoped PowerSeries

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- **The generating series of the complete homogeneous symmetric functions**,
`H(t) = ∑ₙ hₙ tⁿ`. -/
noncomputable def hsymmSeries : (SymmetricFunction R)⟦X⟧ :=
  PowerSeries.mk fun n => of _ n (stableHsymm R n)

/-- **The generating series of the elementary symmetric functions**, `E(t) = ∑ₙ eₙ tⁿ`. -/
noncomputable def esymmSeries : (SymmetricFunction R)⟦X⟧ :=
  PowerSeries.mk fun n => of _ n (stableEsymm R n)

/-- **The generating series of the power sum symmetric functions**,
`P(t) = ∑_{n ≥ 1} pₙ tⁿ⁻¹ = ∑ₙ pₙ₊₁ tⁿ`. It is the logarithmic derivative of `H(t)`
(`TauCeti.SymmetricFunction.derivative_hsymmSeries`). There is no power sum `p₀`. -/
noncomputable def psumSeries : (SymmetricFunction R)⟦X⟧ :=
  PowerSeries.mk fun n => of _ (n + 1) (stablePsum R n.succ_ne_zero)

variable {R}

/-- The coefficient of `tⁿ` in `H(t)` is `hₙ`. -/
@[simp]
theorem coeff_hsymmSeries (n : ℕ) : coeff n (hsymmSeries R) = of _ n (stableHsymm R n) :=
  coeff_mk _ _

/-- The coefficient of `tⁿ` in `E(t)` is `eₙ`. -/
@[simp]
theorem coeff_esymmSeries (n : ℕ) : coeff n (esymmSeries R) = of _ n (stableEsymm R n) :=
  coeff_mk _ _

/-- The coefficient of `tⁿ` in `P(t)` is `pₙ₊₁`. -/
@[simp]
theorem coeff_psumSeries (n : ℕ) :
    coeff n (psumSeries R) = of _ (n + 1) (stablePsum R n.succ_ne_zero) :=
  coeff_mk _ _

/-- The constant coefficient of `H(t)` is `h₀ = 1`. -/
@[simp]
theorem constantCoeff_hsymmSeries : constantCoeff (hsymmSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_hsymmSeries, stableHsymm_zero,
    of_stableSymmetricOne]

/-- The constant coefficient of `E(t)` is `e₀ = 1`. -/
@[simp]
theorem constantCoeff_esymmSeries : constantCoeff (esymmSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_esymmSeries, stableEsymm_zero,
    of_stableSymmetricOne]

/-- **The logarithmic derivative of `H(t)`**: `H'(t) = P(t) H(t)`. Its coefficient of `tᵐ⁻¹` is
Newton's identity `m hₘ = ∑_{i = 1}^{m} pᵢ h_{m - i}`. -/
theorem derivative_hsymmSeries : d⁄dX (hsymmSeries R) = psumSeries R * hsymmSeries R := by
  -- `t H'(t) = H(t) · t P(t)` holds in every finite alphabet (Newton's identities for the `hₙ`).
  have h : X * d⁄dX (hsymmSeries R) = hsymmSeries R * (X * psumSeries R) := by
    refine PowerSeries.ext fun n => ext_specialization fun d => ?_
    let φ : SymmetricFunction R →+* MvPolynomial (Fin d) R := specialization R d
    have hH : map φ (hsymmSeries R) = PowerSeries.mk fun n => MvPolynomial.hsymm (Fin d) R n := by
      ext k
      simp [φ]
    have hP : map φ (X * psumSeries R) =
        PowerSeries.mk fun n => if n = 0 then 0 else MvPolynomial.psum (Fin d) R n := by
      ext k
      rcases k with _ | k <;> simp [φ, coeff_succ_X_mul]
    -- The identity specialized to `d` variables is the finite one.
    have hφ : map φ (X * d⁄dX (hsymmSeries R)) = map φ (hsymmSeries R * (X * psumSeries R)) := by
      rw [map_mul, map_mul, map_X, ← derivative_map, hH, hP]
      exact X_mul_derivative_mk_hsymm (Fin d) R
    have hn := congrArg (coeff n) hφ
    rw [coeff_map, coeff_map] at hn
    exact hn
  rw [mul_left_comm (hsymmSeries R) X, mul_comm (hsymmSeries R)] at h
  exact X_mul_cancel h

variable (R) in
/-- **Newton's identities for the complete homogeneous symmetric functions**:
`(n + 1) h_(n + 1) = ∑_{i + j = n} hᵢ p_(j + 1)`, the coefficient of `tⁿ` in
`TauCeti.SymmetricFunction.derivative_hsymmSeries`. -/
theorem mul_of_stableHsymm_eq_sum (n : ℕ) :
    (n + 1 : SymmetricFunction R) * of _ (n + 1) (stableHsymm R (n + 1)) =
      ∑ x ∈ antidiagonal n, of _ x.1 (stableHsymm R x.1) *
        of _ (x.2 + 1) (stablePsum R x.2.succ_ne_zero) := by
  have h := congrArg (coeff n) (derivative_hsymmSeries (R := R))
  rw [coeff_derivative, coeff_mul, coeff_hsymmSeries] at h
  rw [mul_comm, h, ← Nat.sum_antidiagonal_swap]
  refine sum_congr rfl fun x _ => ?_
  rw [Prod.fst_swap, Prod.snd_swap, coeff_psumSeries, coeff_hsymmSeries, mul_comm]

variable (R) in
/-- **Newton's identity in degree two**: `2 h₂ = p₁² + p₂`. -/
theorem two_mul_of_stableHsymm_two :
    2 * (of _ 2 (stableHsymm R 2) : SymmetricFunction R) =
      of _ 1 (stablePsum R one_ne_zero) ^ 2 + of _ 2 (stablePsum R two_ne_zero) := by
  have h : 2 * (of _ 2 (stableHsymm R 2) : SymmetricFunction R) =
      of _ 2 (stablePsum R two_ne_zero) +
        of _ 1 (stableHsymm R 1) * of _ 1 (stablePsum R one_ne_zero) := by
    simpa [Finset.Nat.antidiagonal_succ, one_add_one_eq_two] using mul_of_stableHsymm_eq_sum R 1
  rw [h, ← stablePsum_one, sq, add_comm]

end CommSemiring

section CommRing

variable (R : Type*) [CommRing R]

/-- **The `h`–`e` relation** `H(t) E(-t) = 1` in the symmetric functions:
`∑_{i + j = m} hᵢ (-1)ʲ eⱼ = δ_{m0}`. -/
theorem sum_antidiagonal_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm (m : ℕ) :
    ∑ p ∈ antidiagonal m, of _ p.1 (stableHsymm R p.1) *
        ((-1 : SymmetricFunction R) ^ p.2 * of _ p.2 (stableEsymm R p.2)) =
      if m = 0 then 1 else 0 := by
  refine ext_specialization fun d => ?_
  rw [map_sum, apply_ite (specialization R d), map_one, map_zero,
    ← sum_antidiagonal_hsymm_mul_neg_one_pow_mul_esymm (σ := Fin d) R m]
  simp

variable {R}

/-- **`H(t) E(-t) = 1`**: the generating series of the complete homogeneous symmetric functions is
inverse to that of the elementary ones at `-t`. -/
theorem hsymmSeries_mul_rescale_esymmSeries :
    hsymmSeries R * rescale (-1) (esymmSeries R) = 1 := by
  ext m
  rw [coeff_mul, coeff_one,
    ← sum_antidiagonal_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm R m]
  simp [coeff_rescale]

/-- **`H(-t) E(t) = 1`**, the relation `H(t) E(-t) = 1` at `-t`. -/
theorem rescale_hsymmSeries_mul_esymmSeries :
    rescale (-1) (hsymmSeries R) * esymmSeries R = 1 := by
  have h := congrArg (rescale (-1 : SymmetricFunction R)) (hsymmSeries_mul_rescale_esymmSeries)
  rwa [map_mul, rescale_neg_one_rescale_neg_one, map_one] at h

variable (R) in
/-- The `h`–`e` relation with the roles of `e` and `h` exchanged:
`∑_{i + j = m} eᵢ (-1)ʲ hⱼ = δ_{m0}`, the coefficient of `tᵐ` in `E(t) H(-t) = 1`. -/
theorem sum_antidiagonal_of_stableEsymm_mul_neg_one_pow_mul_of_stableHsymm (m : ℕ) :
    ∑ p ∈ antidiagonal m, of _ p.1 (stableEsymm R p.1) *
        ((-1 : SymmetricFunction R) ^ p.2 * of _ p.2 (stableHsymm R p.2)) =
      if m = 0 then 1 else 0 := by
  have h := congrArg (coeff m) (rescale_hsymmSeries_mul_esymmSeries (R := R))
  rw [mul_comm, coeff_mul, coeff_one] at h
  rw [← h]
  simp [coeff_rescale]

/-- **The logarithmic derivative of `E(t)`**: `E'(t) = P(-t) E(t)`. Its coefficient of `tᵐ⁻¹` is
Newton's identity `m eₘ = ∑_{i = 1}^{m} (-1)^(i - 1) pᵢ e_{m - i}`. -/
theorem derivative_esymmSeries :
    d⁄dX (esymmSeries R) = rescale (-1) (psumSeries R) * esymmSeries R := by
  set H := hsymmSeries R
  set E := esymmSeries R
  set P := psumSeries R
  -- `G(t) = H(-t)` satisfies `G' = -P(-t) G` and `G E = 1`; differentiate `G E = 1`.
  have hG' : d⁄dX (rescale (-1) H) = -(rescale (-1) P * rescale (-1) H) := by
    rw [derivative_rescale, derivative_hsymmSeries, map_mul, map_neg, map_one, neg_one_mul]
  have hGE : rescale (-1) H * E = 1 := rescale_hsymmSeries_mul_esymmSeries
  have h := congrArg (d⁄dX) hGE
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul, hG'] at h
  -- The Leibniz rule gives `G E' = G P(-t) E`; cancel the unit `G`.
  refine (IsUnit.of_mul_eq_one _ hGE).mul_left_cancel ?_
  linear_combination h

end CommRing

section Rat

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **`H(t) = exp (∑_{k ≥ 1} pₖ tᵏ / k)`** over a `ℚ`-algebra. -/
theorem hsymmSeries_eq_subst_exp :
    hsymmSeries R = (exp R).subst (PowerSeries.mk fun k =>
      algebraMap ℚ R (k : ℚ)⁻¹ • psumOrZero R k : (SymmetricFunction R)⟦X⟧) := by
  have hL := derivative_mk_inv_smul (A := R) (S := SymmetricFunction R) (psumOrZero R)
  simp only [ne_eq, Nat.add_one_ne_zero, not_false_eq_true, psumOrZero_of_ne_zero] at hL
  refine eq_subst_exp_of_derivative_eq_mul (by simp [← coeff_zero_eq_constantCoeff_apply])
    constantCoeff_hsymmSeries ?_
  rw [derivative_hsymmSeries, hL, psumSeries]

/-- **`E(t) = exp (∑_{k ≥ 1} (-1)^(k - 1) pₖ tᵏ / k)`** over a `ℚ`-algebra. -/
theorem esymmSeries_eq_subst_exp :
    esymmSeries R = (exp R).subst (PowerSeries.mk fun k =>
      algebraMap ℚ R ((-1) ^ (k + 1) / k) • psumOrZero R k : (SymmetricFunction R)⟦X⟧) := by
  have hL := derivative_mk_inv_smul (A := R) (S := SymmetricFunction R) fun k =>
    algebraMap ℚ R ((-1) ^ (k + 1)) • psumOrZero R k
  simp only [smul_smul, ← map_mul, ← div_eq_inv_mul] at hL
  refine eq_subst_exp_of_derivative_eq_mul (by simp [← coeff_zero_eq_constantCoeff_apply])
    constantCoeff_esymmSeries ?_
  rw [derivative_esymmSeries, hL]
  congr 1
  refine PowerSeries.ext fun n => ?_
  rw [coeff_rescale, coeff_psumSeries, coeff_mk, psumOrZero_of_ne_zero R n.succ_ne_zero,
    Algebra.smul_def]
  simp only [map_pow, map_neg, map_one]
  ring

end Rat

end SymmetricFunction

end TauCeti
