/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import TauCeti.RepresentationTheory.SU11.MatrixElement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The addition theorem for the matrix elements of `SU(1,1)`

The group law of `SU(1,1)` read in the Euler angles gives identities for the functions
`𝔓^τ_{mn}(cosh t)` (`TauCeti.SU11.boostMatrixElement`). If `b_{t₁} g(φ, t₂, 0) = g(α, t, γ)`, the
boost parameter of the product satisfies the hyperbolic law of cosines
`cosh t = cosh t₁ cosh t₂ + sinh t₁ sinh t₂ cos φ`, and the matrix elements of the principal series
in the trigonometric basis expand the matrix element of the product as a series over the
intermediate weight. At the weights `0` the coefficients of that series are the Fourier
coefficients of `φ ↦ 𝔓^τ_{00}` at the product, which gives the multiplication formula; changing
the variable from `φ` to the boost parameter `s` of the product gives the product formula of
the Legendre functions `P_τ(cosh t) = 𝔓^τ_{00}(cosh t)` with the triangle kernel.

## Main results

* `TauCeti.SU11.cosh_of_boost_mul_euler`: the hyperbolic law of cosines for the boost parameter
  of `b_{t₁} g(φ, t₂, 0)`.
* `TauCeti.SU11.hasSum_boostMatrixElement_addition`: the addition theorem
  `Σ_k 𝔓^τ_{m'k}(cosh t₁) e^{ikφ} 𝔓^τ_{km}(cosh t₂) = e^{i(m'α + mγ)} 𝔓^τ_{m'm}(cosh t)`, for every
  degree `τ`, weights in `e/2 + ℤ`, and the Euler angles `(α, t, γ)` of `b_{t₁} g(φ, t₂, 0)`.
* `TauCeti.SU11.boostMatrixElement_mul_boostMatrixElement`: the multiplication formula
  `𝔓^τ_{0k}(cosh t₁) 𝔓^τ_{k0}(cosh t₂) = (2π)⁻¹ ∫₀^{2π} e^{-ikφ} 𝔓^τ_{00}(x(φ)) dφ` with
  `x(φ) = cosh t₁ cosh t₂ + sinh t₁ sinh t₂ cos φ`, the argument written as `cosh` of the boost
  parameter `arcosh x(φ)`.
* `TauCeti.SU11.boostMatrixElement_zero_zero_mul_boostMatrixElement_zero_zero`: at `k = 0`, the
  same formula as a mean over the half period, `P_τ(cosh t₁) P_τ(cosh t₂) = π⁻¹ ∫₀^π P_τ(x(φ)) dφ`.
* `TauCeti.SU11.boostMatrixElement_product_kernel`: for `t₁, t₂ > 0`,
  `P_τ(cosh t₁) P_τ(cosh t₂) = π⁻¹ ∫_{|t₁-t₂|}^{t₁+t₂} P_τ(cosh s) sinh s Δ(s)^{-1/2} ds` with
  `Δ(s) = (cosh(t₁ + t₂) - cosh s)(cosh s - cosh(t₁ - t₂))`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §6.6.1 (1)–(2), pp. 326–327 (the addition theorem), and §6.6.3 (1)–(8),
  pp. 327–329 (the multiplication formulas). Their basis is `e^{-ikθ}`; in the basis `e^{ikθ}`
  the phases change sign.

The statements and proofs are adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), file `SFVK/SU11/MatrixElements.lean`
(`cosh_of_boost_mul_euler`, `hasSum_boostMatrixElement_addition`,
`boostMatrixElement_mul_boostMatrixElement`, `boostMatrixElement_product_kernel`).
-/

public noncomputable section

open Complex MeasureTheory Set ContRepresentation
open scoped ComplexConjugate Real

namespace TauCeti.SU11

/-- The circle `ℝ / 2πℤ` carrying the angle `φ`. -/
local notation "𝕋" => AddCircle (2 * π)

local instance additionTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- **The Euler angles of a product.** If `b_{t₁} g(φ, t₂, 0) = g(α, t, γ)` then
`cosh t = cosh t₁ cosh t₂ + sinh t₁ sinh t₂ cos φ`. -/
theorem cosh_of_boost_mul_euler (t₁ t₂ φ α t γ : ℝ)
    (h : boost t₁ * euler φ t₂ 0 = euler α t γ) :
    Real.cosh t = Real.cosh t₁ * Real.cosh t₂ + Real.sinh t₁ * Real.sinh t₂ * Real.cos φ := by
  set c₁ := Real.cosh (t₁ / 2)
  set c₂ := Real.cosh (t₂ / 2)
  set s₁ := Real.sinh (t₁ / 2)
  set s₂ := Real.sinh (t₂ / 2)
  set z : ℂ := exp (((φ / 2 : ℝ) : ℂ) * I)
  have hzn : normSq z = 1 := by
    rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  have hzsq : z * z = exp ((φ : ℂ) * I) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  have hcross : (((c₁ * c₂ : ℝ) : ℂ) * z * conj (((s₁ * s₂ : ℝ) : ℂ) * conj z)).re =
      c₁ * c₂ * (s₁ * s₂) * Real.cos φ := by
    rw [map_mul, conj_ofReal, conj_conj]
    have he : ((c₁ * c₂ : ℝ) : ℂ) * z * (((s₁ * s₂ : ℝ) : ℂ) * z) =
        (((c₁ * c₂ * (s₁ * s₂) : ℝ) : ℂ)) * (z * z) := by push_cast; ring
    rw [he, hzsq, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, exp_ofReal_mul_I_re]
  -- the upper-left entries of the two sides have the same modulus
  have he : normSq (((c₁ * c₂ : ℝ) : ℂ) * z + ((s₁ * s₂ : ℝ) : ℂ) * conj z) =
      Real.cosh (t / 2) ^ 2 := by
    have he := congrArg (normSq ∘ entryA) h
    simp only [Function.comp_apply, entryA_mul, entryA_boost, entryB_boost, entryA_euler,
      entryB_euler, add_zero, sub_zero, Circle.coe_exp] at he
    rw [normSq_mul, normSq_ofReal, ← sq, normSq_eq_norm_sq (exp _), norm_exp_ofReal_mul_I,
      one_pow, mul_one] at he
    rw [← he]
    congr 1
    simp only [z, c₁, c₂, s₁, s₂, star_def, map_mul, conj_ofReal]
    push_cast
    ring
  rw [normSq_add, hcross, normSq_mul, normSq_mul, normSq_ofReal, normSq_ofReal, hzn,
    normSq_conj, hzn, mul_one, mul_one] at he
  have ht (x : ℝ) : Real.cosh x = 2 * Real.cosh (x / 2) ^ 2 - 1 := by
    have hh := Real.cosh_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at hh
    linarith [Real.cosh_sq_sub_sinh_sq (x / 2)]
  have hs (x : ℝ) : Real.sinh x = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) := by
    simpa only [show 2 * (x / 2) = x by ring] using Real.sinh_two_mul (x / 2)
  rw [ht t, ht t₁, ht t₂, hs t₁, hs t₂]
  have h₁ : c₁ ^ 2 - s₁ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have h₂ : c₂ ^ 2 - s₂ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  linear_combination -2 * he - 2 * s₂ ^ 2 * h₁ + (2 - 2 * c₁ ^ 2) * h₂

/-- **Addition theorem** (Vilenkin–Klimyk, Vol. 1, §6.6.1 (1)–(2)). With
`b_{t₁} g(φ, t₂, 0) = g(α, t, γ)` and weights `m' = n' - e/2`, `m = n - e/2`,
`Σ_k 𝔓^τ_{m'k}(cosh t₁) e^{ikφ} 𝔓^τ_{km}(cosh t₂) = e^{i(m'α + mγ)} 𝔓^τ_{m'm}(cosh t)`, the sum over
the weights `k ∈ e/2 + ℤ`, for every degree `τ ∈ ℂ`. -/
theorem hasSum_boostMatrixElement_addition (τ : ℂ) (e : Fin 2) (n' n : ℤ) (t₁ t₂ φ α t γ : ℝ)
    (h : boost t₁ * euler φ t₂ 0 = euler α t γ) :
    HasSum (fun k : ℤ =>
        boostMatrixElement τ (n' - (e : ℕ) / 2) (k - (e : ℕ) / 2) t₁ *
          exp ((((k - (e : ℕ) / 2 : ℝ) * φ : ℝ) : ℂ) * I) *
          boostMatrixElement τ (k - (e : ℕ) / 2) (n - (e : ℕ) / 2) t₂)
      (exp ((((n' - (e : ℕ) / 2 : ℝ) * α + (n - (e : ℕ) / 2 : ℝ) * γ : ℝ) : ℂ) * I) *
        boostMatrixElement τ (n' - (e : ℕ) / 2) (n - (e : ℕ) / 2) t) := by
  have hs := hasSum_matrixElement_mul (principalSeries τ e) (AddCircle.fourierBasis (T := 2 * π))
    n' n (boost t₁) (euler φ t₂ 0)
  rw [h, principalSeries_matrixElement_euler_eq] at hs
  refine hs.congr_fun fun k => ?_
  rw [principalSeries_matrixElement_boost, principalSeries_matrixElement_euler_eq]
  simp only [mul_zero, add_zero]
  ring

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
  -- `𝔓^τ_{00}` is even in the boost parameter, so it only depends on its `cosh`
  have heven (s : ℝ) : boostMatrixElement τ 0 0 (Real.arcosh (Real.cosh s)) =
      boostMatrixElement τ 0 0 s := by
    rcases le_total 0 s with hs | hs
    · rw [Real.arcosh_cosh hs]
    · have h0 := boostMatrixElement_neg τ 0 0 s
      simp only [Int.cast_zero, add_zero, zpow_zero, one_mul] at h0
      rw [← Real.cosh_neg, Real.arcosh_cosh (neg_nonneg.2 hs), h0]
  let f : 𝕋 → ℂ := fun φ => boostMatrixElement τ 0 0
    (Real.arcosh (Real.cosh t₁ * Real.cosh t₂ +
      Real.sinh t₁ * Real.sinh t₂ * (AddCircle.fourier 1 φ).re))
  let c : ℤ → ℂ := fun j => boostMatrixElement τ 0 j t₁ * boostMatrixElement τ j 0 t₂
  have hf (φ : 𝕋) : HasSum (fun j : ℤ => AddCircle.fourier j φ • c j) (f φ) := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective φ
    obtain ⟨α, t, γ, -, -, -, h⟩ := exists_euler_eq (boost t₁ * euler x t₂ 0)
    have hs := hasSum_boostMatrixElement_addition τ 0 0 0 t₁ t₂ x α t γ h.symm
    simp only [Fin.val_zero, Nat.cast_zero, zero_div, sub_zero, Int.cast_zero, zero_mul,
      add_zero, ofReal_zero, exp_zero, one_mul] at hs
    have hv : f (x : 𝕋) = boostMatrixElement τ 0 0 t := by
      simp only [f]
      rw [AddCircle.fourier_coe_two_pi, Int.cast_one, one_mul, exp_ofReal_mul_I_re,
        ← cosh_of_boost_mul_euler t₁ t₂ x α t γ h.symm, heven]
    rw [hv]
    refine hs.congr_fun fun j => ?_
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

/-- The substitution `cosh s = cosh t₁ cosh t₂ + sinh t₁ sinh t₂ cos φ` for `t₁, t₂ > 0`, which maps
`φ ∈ (0, π)` decreasingly onto the boost parameters `s ∈ (|t₁ - t₂|, t₁ + t₂)` of the product
`b_{t₁} g(φ, t₂, 0)`. -/
private theorem integral_Ioo_comp_cosh_law (G : ℝ → ℂ) {t₁ t₂ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) :
    ∫ φ in Ioo 0 π, G (Real.cosh t₁ * Real.cosh t₂ + Real.sinh t₁ * Real.sinh t₂ * Real.cos φ) =
      ∫ s in Ioo |t₁ - t₂| (t₁ + t₂), G (Real.cosh s) *
        ((Real.sinh s / Real.sqrt ((Real.cosh (t₁ + t₂) - Real.cosh s) *
          (Real.cosh s - Real.cosh (t₁ - t₂))) : ℝ) : ℂ) := by
  set A := Real.cosh t₁ * Real.cosh t₂
  set B := Real.sinh t₁ * Real.sinh t₂
  set x : ℝ → ℝ := fun φ ↦ A + B * Real.cos φ
  set w : ℝ → ℝ := fun u ↦ (Real.sqrt ((A + B - u) * (u - (A - B))))⁻¹
  set H : ℝ → ℂ := fun u ↦ G u * (w u : ℂ)
  have hB : 0 < B := mul_pos (Real.sinh_pos_iff.mpr h₁) (Real.sinh_pos_iff.mpr h₂)
  have ha : Real.cosh |t₁ - t₂| = A - B := by rw [Real.cosh_abs, Real.cosh_sub]
  have hb : Real.cosh (t₁ + t₂) = A + B := Real.cosh_add t₁ t₂
  -- first substitution: `u = x φ` on `(0, π)`
  have hxa : StrictAntiOn x (Icc 0 π) := fun u hu v hv huv ↦
    add_lt_add_right (mul_lt_mul_of_pos_left (Real.strictAntiOn_cos hu hv huv) hB) A
  have hximage : x '' Ioo 0 π = Ioo (A - B) (A + B) := by
    rw [(by fun_prop : Continuous x).continuousOn.image_Ioo_of_strictAntiOn Real.pi_pos.le hxa]
    simp [x, sub_eq_add_neg]
  have hdx (φ : ℝ) : HasDerivAt x (-(B * Real.sin φ)) φ := by
    simpa only [x, mul_neg] using ((Real.hasDerivAt_cos φ).const_mul B).const_add A
  have hchange₁ := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun φ _ ↦ (hdx φ).hasDerivWithinAt) (hxa.injOn.mono Ioo_subset_Icc_self) H
  rw [hximage] at hchange₁
  have hφ : (∫ φ in Ioo (0 : ℝ) π, G (x φ)) = ∫ u in Ioo (A - B) (A + B), H u := by
    rw [hchange₁]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ ?_
    have hpos := mul_pos hB (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2)
    have hwp : Real.sqrt ((A + B - x φ) * (x φ - (A - B))) = B * Real.sin φ := by
      rw [← Real.sqrt_sq hpos.le]
      congr 1
      linear_combination -(B ^ 2) * (Real.sin_sq_add_cos_sq φ)
    rw [abs_neg, abs_of_pos hpos, real_smul]
    simp only [H, w]
    rw [hwp, ofReal_inv]
    have hposC : ((B * Real.sin φ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
    field_simp
  -- second substitution: `u = cosh s` on `(|t₁ - t₂|, t₁ + t₂)`
  have hab : |t₁ - t₂| ≤ t₁ + t₂ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsmono : StrictMonoOn Real.cosh (Icc |t₁ - t₂| (t₁ + t₂)) :=
    Real.cosh_strictMonoOn.mono fun s hs ↦ le_trans (abs_nonneg _) hs.1
  have hsimage : Real.cosh '' Ioo |t₁ - t₂| (t₁ + t₂) = Ioo (A - B) (A + B) := by
    rw [Real.continuous_cosh.continuousOn.image_Ioo_of_strictMonoOn hab hsmono, ha, hb]
  have hchange₂ := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun s _ ↦ (Real.hasDerivAt_cosh s).hasDerivWithinAt)
    (hsmono.injOn.mono Ioo_subset_Icc_self) H
  rw [hsimage] at hchange₂
  rw [hφ, hchange₂]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hsinh : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr ((abs_nonneg _).trans hs.1.le)
  rw [abs_of_nonneg hsinh, real_smul]
  simp only [H, w]
  rw [← hb, ← ha, Real.cosh_abs, ofReal_inv, ofReal_div]
  ring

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
  rw [Real.arcosh_cosh ((abs_nonneg _).trans hs.1.le)]

end TauCeti.SU11
