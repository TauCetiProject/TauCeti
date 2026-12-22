/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import TauCeti.RepresentationTheory.SU11.MatrixElement
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.CoshLaw
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.RepresentationTheory.SU11.AdditionTheorem

/-!
# The multiplication formulas for the matrix elements of `SU(1,1)`

At the weights `0`, the Legendre addition theorem
(`TauCeti.SU11.hasSum_boostMatrixElement_zero_zero_addition`) expands
`φ ↦ 𝔓^τ_{00}(arcosh x(φ))`, with `x(φ) = cosh t₁ cosh t₂ + sinh t₁ sinh t₂ cos φ`, as a Fourier
series in `φ` whose coefficients are the products `𝔓^τ_{0k}(cosh t₁) 𝔓^τ_{k0}(cosh t₂)`. Reading
off a Fourier coefficient gives the multiplication formula; changing the variable from `φ` to the
boost parameter `s` of the product, `cosh s = x(φ)`, gives the product formula of the Legendre
functions `P_τ(cosh t) = 𝔓^τ_{00}(cosh t)` with the triangle kernel.

## Main results

* `TauCeti.SU11.boostMatrixElement_mul_boostMatrixElement`: the multiplication formula
  `𝔓^τ_{0k}(cosh t₁) 𝔓^τ_{k0}(cosh t₂) = (2π)⁻¹ ∫₀^{2π} e^{-ikφ} 𝔓^τ_{00}(x(φ)) dφ`, the argument
  written as `cosh` of the boost parameter `arcosh x(φ)`.
* `TauCeti.SU11.boostMatrixElement_zero_zero_mul_boostMatrixElement_zero_zero`: at `k = 0`, the
  same formula as a mean over the half period, `P_τ(cosh t₁) P_τ(cosh t₂) = π⁻¹ ∫₀^π P_τ(x(φ)) dφ`.
* `TauCeti.SU11.boostMatrixElement_product_kernel`: for `t₁, t₂ > 0`,
  `P_τ(cosh t₁) P_τ(cosh t₂) = π⁻¹ ∫_{|t₁-t₂|}^{t₁+t₂} P_τ(cosh s) sinh s Δ(s)^{-1/2} ds` with
  `Δ(s) = (cosh(t₁ + t₂) - cosh s)(cosh s - cosh(t₁ - t₂))`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §6.6.3 (1)–(8), pp. 327–329 (the multiplication formulas). Their basis is
  `e^{-ikθ}`; in the basis `e^{ikθ}` the phases change sign.

The statements and proofs are adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), file `SFVK/SU11/MatrixElements.lean`
(`boostMatrixElement_mul_boostMatrixElement`, `boostMatrixElement_product_kernel`).
-/

public noncomputable section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti.SU11

/-- The circle `ℝ / 2πℤ` carrying the angle `φ`. -/
local notation "𝕋" => AddCircle (2 * π)

local instance multiplicationTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- **Multiplication formula** (Vilenkin–Klimyk, Vol. 1, §6.6.3 (1)–(8)):
`𝔓^τ_{0k}(cosh t₁) 𝔓^τ_{k0}(cosh t₂) = (2π)⁻¹ ∫₀^{2π} e^{-ikφ} 𝔓^τ_{00}(x(φ)) dφ` with
`x(φ) = cosh t₁ cosh t₂ + sinh t₁ sinh t₂ cos φ ≥ 1`, written as `cosh` of the boost parameter
`arcosh x(φ)`, for every degree `τ ∈ ℂ` and all real `t₁`, `t₂`. -/
theorem boostMatrixElement_mul_boostMatrixElement (τ : ℂ) (k : ℤ) (t₁ t₂ : ℝ) :
    boostMatrixElement τ 0 k t₁ * boostMatrixElement τ k 0 t₂ =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..2 * π,
        exp (-(((k * φ : ℝ) : ℂ) * I)) *
          boostMatrixElement τ 0 0
            (Real.arcosh (Real.cosh t₁ * Real.cosh t₂ +
              Real.sinh t₁ * Real.sinh t₂ * Real.cos φ)) := by
  let f : 𝕋 → ℂ := fun φ => boostMatrixElement τ 0 0
    (Real.arcosh (Real.cosh t₁ * Real.cosh t₂ +
      Real.sinh t₁ * Real.sinh t₂ * (AddCircle.fourier 1 φ).re))
  let c : ℤ → ℂ := fun j => boostMatrixElement τ 0 j t₁ * boostMatrixElement τ j 0 t₂
  have hf (φ : 𝕋) : HasSum (fun j : ℤ => AddCircle.fourier j φ • c j) (f φ) := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective φ
    have hv : f (x : 𝕋) = boostMatrixElement τ 0 0 (Real.arcosh
        (Real.cosh t₁ * Real.cosh t₂ + Real.sinh t₁ * Real.sinh t₂ * Real.cos x)) := by
      simp only [f]
      rw [AddCircle.fourier_coe_two_pi, Int.cast_one, one_mul, exp_ofReal_mul_I_re]
    rw [hv]
    refine (hasSum_boostMatrixElement_zero_zero_addition τ t₁ t₂ x).congr_fun fun j => ?_
    rw [AddCircle.fourier_coe_two_pi, smul_eq_mul, ofReal_mul, ofReal_intCast]
    simp only [c]
    ring
  -- the Fourier coefficients of `f` are the products `c j`, unfolded at `j = k`
  have hc : AddCircle.fourierCoeff f k =
      boostMatrixElement τ 0 k t₁ * boostMatrixElement τ k 0 t₂ :=
    congrFun (AddCircle.fourierCoeff_eq_of_hasSum hf) k
  rw [← hc,
    AddCircle.fourierCoeff_eq_intervalIntegral f k 0, zero_add, real_smul, ofReal_div, ofReal_one,
    one_div]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [f, AddCircle.fourier_coe_two_pi, Int.cast_one, one_mul, exp_ofReal_mul_I_re,
    Int.cast_neg]
  push_cast
  congr 1
  ring_nf

/-- **Product formula on the half period** (Vilenkin–Klimyk, Vol. 1, §6.6.3): for every degree
`τ ∈ ℂ` and all real `t₁`, `t₂`,
`P_τ(cosh t₁) P_τ(cosh t₂) = π⁻¹ ∫₀^π P_τ(cosh t₁ cosh t₂ + sinh t₁ sinh t₂ cos φ) dφ`, with
`P_τ(cosh t) = 𝔓^τ_{00}(cosh t)` and the argument written as `cosh` of its boost parameter. -/
theorem boostMatrixElement_zero_zero_mul_boostMatrixElement_zero_zero (τ : ℂ) (t₁ t₂ : ℝ) :
    boostMatrixElement τ 0 0 t₁ * boostMatrixElement τ 0 0 t₂ =
      ((π : ℝ) : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..π,
        boostMatrixElement τ 0 0
          (Real.arcosh (Real.cosh t₁ * Real.cosh t₂ +
            Real.sinh t₁ * Real.sinh t₂ * Real.cos φ)) := by
  set g : ℝ → ℂ := fun φ ↦ boostMatrixElement τ 0 0
    (Real.arcosh (Real.cosh t₁ * Real.cosh t₂ + Real.sinh t₁ * Real.sinh t₂ * Real.cos φ))
  -- `g` is even and `2π`-periodic, so its integral over `[0, 2π]` is twice that over `[0, π]`
  have hper : Function.Periodic g (2 * π) := fun φ ↦ by simp only [g, Real.cos_add_two_pi]
  have heven : ∀ᵐ φ, g (-φ) = g φ := .of_forall fun φ ↦ by simp only [g, Real.cos_neg]
  have h := boostMatrixElement_mul_boostMatrixElement τ 0 t₁ t₂
  simp only [Int.cast_zero, zero_mul, ofReal_zero, neg_zero, exp_zero, one_mul] at h
  rw [h, hper.intervalIntegral_eq_two_smul_of_even heven, mul_div_cancel_left₀ π two_ne_zero,
    real_smul]
  push_cast
  field_simp

/-- **Product formula with the triangle kernel** (Vilenkin–Klimyk, Vol. 1, §6.6.3). For
`t₁, t₂ > 0` and every degree `τ ∈ ℂ`,
`P_τ(cosh t₁) P_τ(cosh t₂) = π⁻¹ ∫_{|t₁-t₂|}^{t₁+t₂} P_τ(cosh s) sinh s Δ(s)^{-1/2} ds` with
`P_τ(cosh t) = 𝔓^τ_{00}(cosh t)` and `Δ(s) = (cosh(t₁ + t₂) - cosh s)(cosh s - cosh(t₁ - t₂))`. -/
theorem boostMatrixElement_product_kernel (τ : ℂ) (t₁ t₂ : ℝ) (h₁ : 0 < t₁) (h₂ : 0 < t₂) :
    boostMatrixElement τ 0 0 t₁ * boostMatrixElement τ 0 0 t₂ =
      ((π : ℝ) : ℂ)⁻¹ * ∫ s in |t₁ - t₂|..(t₁ + t₂),
        boostMatrixElement τ 0 0 s *
          ((Real.sinh s / Real.sqrt ((Real.cosh (t₁ + t₂) - Real.cosh s) *
            (Real.cosh s - Real.cosh (t₁ - t₂))) : ℝ) : ℂ) := by
  rw [boostMatrixElement_zero_zero_mul_boostMatrixElement_zero_zero,
    intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le (abs_le.mpr ⟨by linarith, by linarith⟩),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    integral_Ioo_comp_cosh_law (fun u ↦ boostMatrixElement τ 0 0 (Real.arcosh u)) h₁ h₂]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [Real.arcosh_cosh ((abs_nonneg _).trans hs.1.le), real_smul, mul_comm]

end TauCeti.SU11
