/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy

/-!
# The boost matrix elements `𝔓^τ_{mn}` of `SU(1,1)`

The function `𝔓^τ_{mn}(cosh t)` of Vilenkin–Klimyk (*Representation of Lie Groups and Special
Functions*, Vol. 1, §6.5.1 (1)–(4), p. 311, and §6.5.4 (1), p. 314) is the matrix element of the
boost `[[cosh(t/2), sinh(t/2)], [sinh(t/2), cosh(t/2)]]` in the circle model
of the principal series; that interpretation requires the two indices `m`, `n` to lie in the
same weight lattice, both in `ℤ` or both in `ℤ + 1/2`. It is defined here as a function of
`t ∈ ℝ`, for every degree `τ ∈ ℂ` and arbitrary real indices `m`, `n`, by the integral over the
fixed interval `[0, 2π]`

`𝔓^τ_{mn}(cosh t) = (2π)⁻¹ ∫₀^{2π} A(θ)^{τ+n} A(-θ)^{τ-n} e^{i(m-n)θ} dθ`,
`A(θ) = cosh(t/2) + sinh(t/2) e^{iθ}`.

Both bases have real part at least `e^{-|t|/2}`, so the principal powers are analytic in all
parameters.

## Main definitions and results

* `TauCeti.SU11.boostMatrixElement τ m n t`: the function `𝔓^τ_{mn}(cosh t)`.
* `TauCeti.SU11.boostMatrixElement_eq_fourierCoeff`: `𝔓^τ_{n+k,n}(cosh t)` is the Fourier
  coefficient of index `-k` of `θ ↦ A(θ)^{τ+n} A(-θ)^{τ-n}` on the circle `ℝ/2πℤ`.
* `TauCeti.SU11.boostMatrixElement_zero`: `𝔓^τ_{n+k,n}(1) = δ_{k0}`.
* `TauCeti.SU11.differentiable_boostMatrixElement_degree`: `τ ↦ 𝔓^τ_{mn}(cosh t)` is entire.
* `TauCeti.SU11.contDiff_boostMatrixElement_radius`: `t ↦ 𝔓^τ_{mn}(cosh t)` is real analytic.
* `TauCeti.SU11.boostMatrixElement_neg`: `𝔓^τ_{n+k,n}` at `-t` is `(-1)ᵏ` times its value at `t`.

## Implementation notes

Holomorphy in `τ` and in a complex neighbourhood of the real `t`-axis is differentiation under
the integral sign, `TauCeti.analyticOnNhd_intervalIntegral_of_continuousOn`. The parity is the
substitution `θ ↦ θ + π`, since `sinh(-t/2) e^{iθ} = sinh(t/2) e^{i(θ+π)}`.

The definition and the proofs are adapted from lean-SFVK
(<https://github.com/bjbraams/lean-SFVK>): `SFVK/SU11/Basic/BoostMatrixElements.lean`
(`SFVK.SU11.boostMatrixElement`, `SFVK.SU11.exp_neg_abs_le_re_boostBase`),
`SFVK/SU11/MatrixElements.lean` (`boostMatrixElement_zero`,
`differentiable_boostMatrixElement_degree`, `contDiff_boostMatrixElement_radius`),
`SFVK/SU11/MatrixElementKernels.lean` (`boostMatrixElement_eq_fourierCoeff`) and
`SFVK/SU11/MatrixElementSpecialFunctions.lean` (`boostMatrixElement_neg`).
-/

public section

open Complex MeasureTheory Set
open scoped ComplexConjugate Real ContDiff

namespace TauCeti.SU11

/-- The period `2π` of the circle `ℝ/2πℤ` on which the Fourier coefficients are taken. -/
local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- Vilenkin–Klimyk's `𝔓^τ_{mn}(cosh t)` as a function of `t`:
`(2π)⁻¹ ∫₀^{2π} (cosh(t/2) + sinh(t/2) e^{iθ})^{τ+n} (cosh(t/2) + sinh(t/2) e^{-iθ})^{τ-n}
e^{i(m-n)θ} dθ`, with principal complex powers of bases of positive real part. It is the
principal-series matrix element when `m`, `n` are both in `ℤ` or both in `ℤ + 1/2`; for other real
indices it is just this integral over `[0, 2π]`. -/
noncomputable def boostMatrixElement (τ : ℂ) (m n t : ℝ) : ℂ :=
  ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
    ((Real.cosh (t / 2) : ℂ) + Real.sinh (t / 2) * exp ((θ : ℂ) * I)) ^ (τ + n) *
      ((Real.cosh (t / 2) : ℂ) + Real.sinh (t / 2) * exp (-((θ : ℂ) * I))) ^ (τ - n) *
      exp (((m - n : ℝ) : ℂ) * θ * I)

/-- The defining integral of `boostMatrixElement` over the interval `[0, 2π]`. -/
theorem boostMatrixElement_def (τ : ℂ) (m n t : ℝ) :
    boostMatrixElement τ m n t =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
        ((Real.cosh (t / 2) : ℂ) + Real.sinh (t / 2) * exp ((θ : ℂ) * I)) ^ (τ + n) *
          ((Real.cosh (t / 2) : ℂ) + Real.sinh (t / 2) * exp (-((θ : ℂ) * I))) ^ (τ - n) *
          exp (((m - n : ℝ) : ℂ) * θ * I) := by
  rw [boostMatrixElement]

/-- On the closed unit disc, the base `cosh(t/2) + sinh(t/2) z` of the boost matrix elements has
real part at least `e^{-|t|/2}`. -/
theorem exp_neg_abs_le_re_cosh_add_sinh_mul (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Real.exp (-(|t| / 2)) ≤ ((Real.cosh (t / 2) : ℂ) + Real.sinh (t / 2) * z).re := by
  have hre : |z.re| ≤ 1 := (abs_re_le_norm z).trans hz
  have hm : |Real.sinh (t / 2) * z.re| ≤ |Real.sinh (t / 2)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hre
  have he : Real.exp (-(|t| / 2)) = Real.cosh (t / 2) - |Real.sinh (t / 2)| := by
    rw [← Real.cosh_abs (t / 2), Real.abs_sinh, Real.cosh_sub_sinh, abs_div, abs_two]
  rw [he]
  simp only [add_re, ofReal_re, re_ofReal_mul]
  linarith [neg_abs_le (Real.sinh (t / 2) * z.re)]

/-- On the closed unit disc the base `cosh(t/2) + sinh(t/2) z` lies in the slit plane, so its
complex powers are the principal ones and are analytic in the exponent. -/
theorem cosh_add_sinh_mul_mem_slitPlane (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (Real.cosh (t / 2) : ℂ) + Real.sinh (t / 2) * z ∈ slitPlane :=
  Or.inl ((Real.exp_pos _).trans_le (exp_neg_abs_le_re_cosh_add_sinh_mul t hz))

/-- `‖e^{±iθ}‖ ≤ 1`, in the form used for the two bases of the integrand. -/
private theorem norm_exp_mul_I_le (θ : ℝ) : ‖exp ((θ : ℂ) * I)‖ ≤ 1 ∧
    ‖exp (-((θ : ℂ) * I))‖ ≤ 1 := by
  rw [← neg_mul, ← ofReal_neg]
  exact ⟨(norm_exp_ofReal_mul_I θ).le, (norm_exp_ofReal_mul_I (-θ)).le⟩

/-- `𝔓^τ_{n+k,n}(cosh t)` is the Fourier coefficient of index `-k` of
`θ ↦ A(θ)^{τ+n} A(-θ)^{τ-n}` on the circle `ℝ/2πℤ`, with `A(θ) = cosh(t/2) + sinh(t/2) e^{iθ}`. -/
theorem boostMatrixElement_eq_fourierCoeff (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    boostMatrixElement τ (n + k) n t =
      fourierCoeff (fun θ : AddCircle (2 * π) ↦
        ((Real.cosh (t / 2) : ℂ) + Real.sinh (t / 2) * fourier 1 θ) ^ (τ + n) *
          ((Real.cosh (t / 2) : ℂ) + Real.sinh (t / 2) * conj (fourier 1 θ : ℂ)) ^ (τ - n))
        (-k) := by
  rw [boostMatrixElement_def, fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, real_smul,
    ofReal_div, ofReal_one, one_div]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hc (j : ℤ) : (fourier j (θ : AddCircle (2 * π)) : ℂ) = exp (j * θ * I) := by
    rw [fourier_coe_apply]
    congr 1
    field_simp
    push_cast
    ring
  simp only [hc, neg_neg, Int.cast_one, one_mul, smul_eq_mul, add_sub_cancel_left,
    ofReal_intCast]
  rw [← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  ring

/-- **Value at the identity.** `𝔓^τ_{n+k,n}(1) = δ_{k0}`: at `t = 0` both bases are `1`. -/
theorem boostMatrixElement_zero (τ : ℂ) (n : ℝ) (k : ℤ) :
    boostMatrixElement τ (n + k) n 0 = if k = 0 then 1 else 0 := by
  rw [boostMatrixElement_def]
  simp only [zero_div, Real.cosh_zero, Real.sinh_zero, ofReal_one, ofReal_zero, zero_mul,
    add_zero, one_cpow, one_mul, add_sub_cancel_left, ofReal_intCast]
  have hπ : ((2 * π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  split_ifs with hk
  · simp only [hk, Int.cast_zero, zero_mul, exp_zero, intervalIntegral.integral_const, sub_zero,
      real_smul, mul_one]
    exact inv_mul_cancel₀ hπ
  · have hkI : (k : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) I_ne_zero
    have h := integral_exp_mul_complex (a := 0) (b := 2 * π) hkI
    simp only [mul_comm _ I, ← mul_assoc] at h ⊢
    rw [h]
    simp only [ofReal_zero, mul_zero, exp_zero]
    rw [show I * k * ((2 * π : ℝ) : ℂ) = k * (2 * π * I) by push_cast; ring,
      exp_int_mul_two_pi_mul_I, sub_self, zero_div, mul_zero]

/-- **Holomorphy in the degree.** `τ ↦ 𝔓^τ_{mn}(cosh t)` is entire. -/
theorem differentiable_boostMatrixElement_degree (m n t : ℝ) :
    Differentiable ℂ fun τ ↦ boostMatrixElement τ m n t := by
  set A : ℝ → ℂ := fun θ ↦ (Real.cosh (t / 2) : ℂ) + Real.sinh (t / 2) * exp ((θ : ℂ) * I)
  set B : ℝ → ℂ := fun θ ↦ (Real.cosh (t / 2) : ℂ) + Real.sinh (t / 2) * exp (-((θ : ℂ) * I))
  have hA (θ : ℝ) : A θ ∈ slitPlane := cosh_add_sinh_mul_mem_slitPlane t (norm_exp_mul_I_le θ).1
  have hB (θ : ℝ) : B θ ∈ slitPlane := cosh_add_sinh_mul_mem_slitPlane t (norm_exp_mul_I_le θ).2
  have hc : Continuous fun p : ℂ × ℝ ↦
      A p.2 ^ (p.1 + n) * B p.2 ^ (p.1 - n) * exp (((m - n : ℝ) : ℂ) * p.2 * I) :=
    (((by fun_prop : Continuous fun p : ℂ × ℝ ↦ A p.2).cpow (by fun_prop) fun p ↦ hA p.2).mul
      ((by fun_prop : Continuous fun p : ℂ × ℝ ↦ B p.2).cpow (by fun_prop) fun p ↦ hB p.2)).mul
      (by fun_prop)
  have h := analyticOnNhd_intervalIntegral_of_continuousOn (ν := volume) (a := 0) (b := 2 * π)
    (Φ := fun (τ : ℂ) (θ : ℝ) ↦ A θ ^ (τ + n) * B θ ^ (τ - n) * exp (((m - n : ℝ) : ℂ) * θ * I))
    isOpen_univ hc.continuousOn fun θ _ ↦
      ((((differentiable_id.add_const (n : ℂ)).const_cpow
        (Or.inl (slitPlane_ne_zero (hA θ)))).mul
        ((differentiable_id.sub_const (n : ℂ)).const_cpow
          (Or.inl (slitPlane_ne_zero (hB θ))))).mul_const _).differentiableOn
  simpa only [boostMatrixElement_def, A, B] using
    differentiableOn_univ.mp (h.differentiableOn.const_mul (((2 * π : ℝ) : ℂ)⁻¹))

/-- **Real analyticity in `t`.** `t ↦ 𝔓^τ_{mn}(cosh t)` is real analytic on `ℝ`: the integrand
continues holomorphically to the neighbourhood `‖sinh(z/2)‖ < Re cosh(z/2)` of the real axis. -/
theorem contDiff_boostMatrixElement_radius (τ : ℂ) (m n : ℝ) :
    ContDiff ℝ ω fun t ↦ boostMatrixElement τ m n t := by
  set A : ℂ → ℝ → ℂ := fun z θ ↦ cosh (z / 2) + sinh (z / 2) * exp ((θ : ℂ) * I)
  set B : ℂ → ℝ → ℂ := fun z θ ↦ cosh (z / 2) + sinh (z / 2) * exp (-((θ : ℂ) * I))
  set U : Set ℂ := {z | ‖sinh (z / 2)‖ < (cosh (z / 2)).re}
  have hU : IsOpen U := isOpen_lt (by fun_prop) (by fun_prop)
  have hbranch {z : ℂ} (hz : z ∈ U) {w : ℂ} (hw : ‖w‖ ≤ 1) :
      cosh (z / 2) + sinh (z / 2) * w ∈ slitPlane := by
    have hb : |(sinh (z / 2) * w).re| ≤ ‖sinh (z / 2)‖ :=
      (abs_re_le_norm _).trans (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hw)
    refine Or.inl ?_
    simp only [add_re]
    linarith [neg_abs_le (sinh (z / 2) * w).re, show ‖sinh (z / 2)‖ < (cosh (z / 2)).re from hz]
  have hA {z : ℂ} (hz : z ∈ U) (θ : ℝ) : A z θ ∈ slitPlane := hbranch hz (norm_exp_mul_I_le θ).1
  have hB {z : ℂ} (hz : z ∈ U) (θ : ℝ) : B z θ ∈ slitPlane := hbranch hz (norm_exp_mul_I_le θ).2
  have hc : ContinuousOn (fun p : ℂ × ℝ ↦
      A p.1 p.2 ^ (τ + n) * B p.1 p.2 ^ (τ - n) * exp (((m - n : ℝ) : ℂ) * p.2 * I))
      (U ×ˢ uIcc 0 (2 * π)) :=
    ((((by fun_prop : Continuous fun p : ℂ × ℝ ↦ A p.1 p.2).continuousOn.cpow continuousOn_const
      fun p (hp : p ∈ U ×ˢ uIcc 0 (2 * π)) ↦ hA hp.1 p.2).mul
      ((by fun_prop : Continuous fun p : ℂ × ℝ ↦ B p.1 p.2).continuousOn.cpow continuousOn_const
        fun p (hp : p ∈ U ×ˢ uIcc 0 (2 * π)) ↦ hB hp.1 p.2)).mul (by fun_prop))
  have hd (θ : ℝ) : DifferentiableOn ℂ (fun z ↦
      A z θ ^ (τ + n) * B z θ ^ (τ - n) * exp (((m - n : ℝ) : ℂ) * θ * I)) U :=
    (((by fun_prop : Differentiable ℂ (A · θ)).differentiableOn.cpow_const fun _ hz ↦ hA hz θ).mul
      ((by fun_prop : Differentiable ℂ (B · θ)).differentiableOn.cpow_const
        fun _ hz ↦ hB hz θ)).mul_const _
  have h := analyticOnNhd_intervalIntegral_of_continuousOn (ν := volume) (Φ := fun (z : ℂ)
      (θ : ℝ) ↦ A z θ ^ (τ + n) * B z θ ^ (τ - n) * exp (((m - n : ℝ) : ℂ) * θ * I)) hU hc
    fun θ _ ↦ hd θ
  -- the real axis lies in `U`, and on it the integrand is that of `boostMatrixElement`
  have hreal (x : ℝ) : (x : ℂ) ∈ U := by
    have hp : |Real.sinh (x / 2)| < Real.cosh (x / 2) := by
      rw [← Real.cosh_abs (x / 2), Real.abs_sinh, ← sub_pos, Real.cosh_sub_sinh]
      exact Real.exp_pos _
    simpa only [U, mem_ofPred_eq, ← ofReal_ofNat, ← ofReal_div, ← ofReal_sinh, ← ofReal_cosh,
      ofReal_re, norm_real, Real.norm_eq_abs] using hp
  have hfun (t : ℝ) : boostMatrixElement τ m n t = ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
      A t θ ^ (τ + n) * B t θ ^ (τ - n) * exp (((m - n : ℝ) : ℂ) * θ * I) := by
    simp only [boostMatrixElement_def, A, B, ← ofReal_ofNat, ← ofReal_div, ← ofReal_sinh,
      ← ofReal_cosh]
  rw [contDiff_iff_contDiffAt]
  intro x
  simp only [hfun]
  exact (((analyticAt_const.mul (h x (hreal x))).restrictScalars (𝕜 := ℝ)).comp
    (ofRealCLM.analyticAt x)).contDiffAt

/-- **Parity.** The value of `𝔓^τ_{n+k,n}` at `-t` is `(-1)ᵏ` times its value at `t`. -/
theorem boostMatrixElement_neg (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    boostMatrixElement τ (n + k) n (-t) = (-1 : ℂ) ^ k * boostMatrixElement τ (n + k) n t := by
  set g : ℝ → ℂ := fun θ ↦
    ((Real.cosh (t / 2) : ℂ) + Real.sinh (t / 2) * exp ((θ : ℂ) * I)) ^ (τ + n) *
      ((Real.cosh (t / 2) : ℂ) + Real.sinh (t / 2) * exp (-((θ : ℂ) * I))) ^ (τ - n) *
      exp ((k : ℂ) * θ * I)
  have h2π : exp (((2 * π : ℝ) : ℂ) * I) = 1 := by push_cast; exact exp_two_pi_mul_I
  have hπ : exp ((π : ℂ) * I) = -1 := exp_pi_mul_I
  have hperiod : Function.Periodic g (2 * π) := fun θ ↦ by
    have e1 : exp (((θ + 2 * π : ℝ) : ℂ) * I) = exp ((θ : ℂ) * I) := by
      rw [ofReal_add, add_mul, exp_add, h2π, mul_one]
    have e2 : exp (-(((θ + 2 * π : ℝ) : ℂ) * I)) = exp (-((θ : ℂ) * I)) := by
      rw [ofReal_add, add_mul, neg_add, exp_add, exp_neg (((2 * π : ℝ) : ℂ) * I), h2π, inv_one,
        mul_one]
    have e3 : exp ((k : ℂ) * ((θ + 2 * π : ℝ) : ℂ) * I) = exp ((k : ℂ) * θ * I) := by
      rw [show (k : ℂ) * ((θ + 2 * π : ℝ) : ℂ) * I = k * θ * I + k * (2 * π * I) by
        push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    simp only [g, e1, e2, e3]
  have hshift (θ : ℝ) : g (θ + π) = (-1 : ℂ) ^ k *
      (((Real.cosh (-t / 2) : ℂ) + Real.sinh (-t / 2) * exp ((θ : ℂ) * I)) ^ (τ + n) *
        ((Real.cosh (-t / 2) : ℂ) + Real.sinh (-t / 2) * exp (-((θ : ℂ) * I))) ^ (τ - n) *
        exp ((k : ℂ) * θ * I)) := by
    have e1 : exp (((θ + π : ℝ) : ℂ) * I) = -exp ((θ : ℂ) * I) := by
      rw [ofReal_add, add_mul, exp_add, hπ, mul_neg_one]
    have e2 : exp (-(((θ + π : ℝ) : ℂ) * I)) = -exp (-((θ : ℂ) * I)) := by
      rw [ofReal_add, add_mul, neg_add, exp_add, exp_neg ((π : ℂ) * I), hπ, inv_neg, inv_one,
        mul_neg_one]
    have e3 : exp ((k : ℂ) * ((θ + π : ℝ) : ℂ) * I) = exp ((k : ℂ) * θ * I) * (-1) ^ k := by
      rw [show (k : ℂ) * ((θ + π : ℝ) : ℂ) * I = k * θ * I + k * (π * I) by push_cast; ring,
        exp_add, exp_intCast_mul, hπ]
    simp only [g, e1, e2, e3, neg_div, Real.cosh_neg, Real.sinh_neg, ofReal_neg, neg_mul, mul_neg]
    ring
  have hpar : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by
    rw [← mul_zpow]
    norm_num
  rw [boostMatrixElement_def, boostMatrixElement_def]
  simp only [add_sub_cancel_left, ofReal_intCast]
  have hint : ∫ θ in (0 : ℝ)..2 * π,
      ((Real.cosh (-t / 2) : ℂ) + Real.sinh (-t / 2) * exp ((θ : ℂ) * I)) ^ (τ + n) *
        ((Real.cosh (-t / 2) : ℂ) + Real.sinh (-t / 2) * exp (-((θ : ℂ) * I))) ^ (τ - n) *
        exp ((k : ℂ) * θ * I) = (-1 : ℂ) ^ k * ∫ θ in (0 : ℝ)..2 * π, g θ := by
    calc _ = ∫ θ in (0 : ℝ)..2 * π, (-1 : ℂ) ^ k * g (θ + π) :=
          intervalIntegral.integral_congr fun θ _ ↦ by rw [hshift, ← mul_assoc, hpar, one_mul]
      _ = (-1 : ℂ) ^ k * ∫ θ in (0 : ℝ)..2 * π, g θ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right,
          zero_add, add_comm, hperiod.intervalIntegral_add_eq π 0, zero_add]
  rw [hint]
  ring

end TauCeti.SU11
