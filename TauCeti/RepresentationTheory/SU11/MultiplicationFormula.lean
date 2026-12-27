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

/-!
# The multiplication formulas for the matrix elements of `SU(1,1)`

The matrix of `T(b_{t₁} g(φ, t₂, 0))`, for the principal series `T = principalSeries τ e`, is the
product of the matrices of `T(b_{t₁})` and `T(g(φ, t₂, 0))`
(`ContRepresentation.hasSum_matrixElement_mul`), so `e^{ieφ/2} D_{m'm}(b_{t₁} g(φ, t₂, 0))` is a
Fourier series in `φ` whose coefficients are the products
`𝔓^τ_{m',k-e/2}(cosh t₁) 𝔓^τ_{k-e/2,m}(cosh t₂)`. Reading off a Fourier coefficient gives the
multiplication formula. At the weights `0` the matrix element is `𝔓^τ_{00}(arcosh x(φ))`, with
`x(φ) = cosh t₁ cosh t₂ + sinh t₁ sinh t₂ cos φ` (`TauCeti.SU11.cosh_of_boost_mul_euler`);
changing the variable from `φ` to the boost parameter `s` of the product, `cosh s = x(φ)`, gives
the product formula of the Legendre functions `P_τ(cosh t) = 𝔓^τ_{00}(cosh t)` with the triangle
kernel.

## Main results

* `TauCeti.SU11.boostMatrixElement_mul_boostMatrixElement_eq_integral_matrixElement`: the
  multiplication formula for all weights, `𝔓^τ_{m',k-e/2}(cosh t₁) 𝔓^τ_{k-e/2,m}(cosh t₂)` as a
  Fourier coefficient of `φ ↦ D_{m'm}(b_{t₁} g(φ, t₂, 0))`.
* `TauCeti.SU11.boostMatrixElement_mul_boostMatrixElement`: at the weights `0`,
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

open Complex ContRepresentation MeasureTheory Set
open scoped Real

namespace TauCeti.SU11

/-- The circle `ℝ / 2πℤ` carrying the angle `φ`. -/
local notation "𝕋" => AddCircle (2 * π)

local instance multiplicationTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- **Multiplication formula** (Vilenkin–Klimyk, Vol. 1, §6.6.3 (1)–(8)): for every degree
`τ ∈ ℂ`, the weights `m' = n' - e/2`, `m = n - e/2`, `k - e/2` and all real `t₁`, `t₂`,
`𝔓^τ_{m',k-e/2}(cosh t₁) 𝔓^τ_{k-e/2,m}(cosh t₂)` is the Fourier coefficient
`(2π)⁻¹ ∫₀^{2π} e^{-i(k - e/2)φ} D_{m'm}(b_{t₁} g(φ, t₂, 0)) dφ` of the matrix element
`D_{m'm}` of the principal series `T = TauCeti.SU11.principalSeries τ e`. -/
theorem boostMatrixElement_mul_boostMatrixElement_eq_integral_matrixElement (τ : ℂ) (e : Fin 2)
    (n' n k : ℤ) (t₁ t₂ : ℝ) :
    boostMatrixElement τ (n' - (e : ℕ) / 2) (k - (e : ℕ) / 2) t₁ *
        boostMatrixElement τ (k - (e : ℕ) / 2) (n - (e : ℕ) / 2) t₂ =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..2 * π,
        exp (-((((k - (e : ℕ) / 2 : ℝ) * φ : ℝ) : ℂ) * I)) *
          matrixElement (principalSeries τ e) (AddCircle.fourierBasis (T := 2 * π)) n' n
            (boost t₁ * euler φ t₂ 0) := by
  set c : ℤ → ℂ := fun j ↦ boostMatrixElement τ (n' - (e : ℕ) / 2) (j - (e : ℕ) / 2) t₁ *
    boostMatrixElement τ (j - (e : ℕ) / 2) (n - (e : ℕ) / 2) t₂
  set D : ℝ → ℂ := fun φ ↦ matrixElement (principalSeries τ e)
    (AddCircle.fourierBasis (T := 2 * π)) n' n (boost t₁ * euler φ t₂ 0)
  -- the matrix of `T(b_{t₁} g(φ, t₂, 0))` is the product of those of `T(b_{t₁})` and
  -- `T(g(φ, t₂, 0))`; the phase `e^{ieφ/2}` makes it a `2π`-periodic Fourier series in `φ`
  have hD (φ : ℝ) : HasSum (fun j : ℤ ↦ AddCircle.fourier j (φ : 𝕋) • c j)
      (exp (((((e : ℕ) / 2 : ℝ) * φ : ℝ) : ℂ) * I) * D φ) := by
    refine ((hasSum_matrixElement_mul (principalSeries τ e) (AddCircle.fourierBasis (T := 2 * π))
      n' n (boost t₁) (euler φ t₂ 0)).mul_left _).congr_fun fun j ↦ ?_
    have hexp : exp ((j : ℂ) * (φ : ℂ) * I) = exp (((((e : ℕ) / 2 : ℝ) * φ : ℝ) : ℂ) * I) *
        exp ((((j - (e : ℕ) / 2 : ℝ) * φ : ℝ) : ℂ) * I) := by
      rw [← exp_add]
      congr 1
      push_cast
      ring
    rw [AddCircle.fourier_coe_two_pi, smul_eq_mul, principalSeries_matrixElement_boost,
      principalSeries_matrixElement_euler_eq, mul_zero, add_zero, hexp]
    ring
  let f : 𝕋 → ℂ := fun x ↦ ∑' j : ℤ, AddCircle.fourier j x • c j
  have hf (x : 𝕋) : HasSum (fun j : ℤ ↦ AddCircle.fourier j x • c j) (f x) := by
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (hD φ).summable.hasSum
  -- the Fourier coefficients of `f` are the products `c j`, unfolded at `j = k`
  refine (congrFun (AddCircle.fourierCoeff_eq_of_hasSum hf) k).symm.trans ?_
  rw [AddCircle.fourierCoeff_eq_intervalIntegral f k 0, zero_add, real_smul, ofReal_div, ofReal_one,
    one_div]
  congr 1
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  simp only [f]
  rw [(hD φ).tsum_eq, AddCircle.fourier_coe_two_pi, smul_eq_mul, ← mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

/-- **Multiplication formula at the weights `0`** (Vilenkin–Klimyk, Vol. 1, §6.6.3 (1)–(8)):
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
  have h := boostMatrixElement_mul_boostMatrixElement_eq_integral_matrixElement τ 0 0 0 k t₁ t₂
  -- at `e = 0` and `n' = n = 0` the weights are `0` and `k`
  simp only [Int.cast_zero, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero,
    zero_div, sub_zero] at h
  rw [h]
  congr 1
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  -- the matrix element at `b_{t₁} g(φ, t₂, 0) = g(α, t, γ)` is `𝔓^τ_{00}(cosh t)`
  obtain ⟨α, t, γ, -, ht, -, hg⟩ := exists_euler_eq (boost t₁ * euler φ t₂ 0)
  rw [← hg, principalSeries_matrixElement_euler_eq,
    ← cosh_of_boost_mul_euler t₁ t₂ φ α t γ hg.symm, Real.arcosh_cosh ht]
  simp only [Int.cast_zero, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero,
    zero_div, sub_zero, zero_mul, add_zero, ofReal_zero, exp_zero, one_mul]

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
