/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Basic
public import TauCeti.RepresentationTheory.Continuous.MatrixCoefficient.HilbertBasis
public import TauCeti.RepresentationTheory.SU11.PrincipalSeries
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.RCLike.Basic

/-!
# Matrix elements of the principal series of `SU(1,1)`

The matrix elements `D_{m'm}(g) = ⟪e_{m'}, T(g) e_m⟫` of the principal series
`T = TauCeti.SU11.principalSeries τ e` in the trigonometric basis `e^{inθ}` of `L²` of the circle,
with weights `m = n - e/2`, are computed in the Euler angles `g(α, t, γ) = k_α b_t k_γ`:
`D_{m'm}(g(α, t, γ)) = e^{i(m'α + mγ)} 𝔓^τ_{m'm}(cosh t)`, where `𝔓^τ_{m'm}(cosh t)` is
`TauCeti.SU11.boostMatrixElement τ m' m t`.

On the boost `b_t` the denominator of the fractional linear map is
`u = cosh(t/2) + sinh(t/2) e^{iθ}`, which has positive real part, and the image of `e^{iθ}` is
`e^{iθ} conj u / u`. The principal powers of `u` and `conj u` multiply, so the integrand of the
matrix element is `e^{-i(n' - n)θ} (conj u)^{τ + m} u^{τ - m}`, whose Fourier coefficient is the
integral defining `𝔓^τ_{m'm}(cosh t)`. The rotations act on `e_m` by the phase `e^{imα}`, which
gives the Euler factorization.

## Main results

* `TauCeti.SU11.principalMultiplier_mul_zpow`: where `u = b e^{iθ} + conj a` lies in the slit
  plane, `|u|^{2τ} (u/|u|)^e (conj u / u)^n = u^{τ - m} (conj u)^{τ + m}` with `m = n - e/2`.
* `TauCeti.SU11.principalSeries_matrixElement_boost`: `D_{m'm}(b_t) = 𝔓^τ_{m'm}(cosh t)`.
* `TauCeti.SU11.principalSeries_matrixElement_euler`: the Euler factorization
  `D_{m'm}(g(α, t, γ)) = e^{im'α} D_{m'm}(b_t) e^{imγ}`.
* `TauCeti.SU11.principalSeries_matrixElement_euler_eq`:
  `D_{m'm}(g(α, t, γ)) = e^{i(m'α + mγ)} 𝔓^τ_{m'm}(cosh t)`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §6.5.1 (1)–(4), p. 311, §6.5.2 (1)–(5), pp. 312–313, and §6.5.4 (1),
  p. 314. Their basis is `e^{-ikθ}`; in the basis `e^{ikθ}` the phase is `e^{+i(m'α + mγ)}`.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, (10.2.13)–(10.2.15),
  p. 357.

The computation is adapted from B. Braams, `lean-SFVK` (<https://github.com/bjbraams/lean-SFVK>),
file `SFVK/SU11/MatrixElementKernels.lean` (`principalSeries_matrixElement_boost_eq`,
`matrixElement_rotation_mul`, `matrixElement_mul_rotation`).
-/

public noncomputable section

open Complex MeasureTheory ContRepresentation
open scoped ComplexConjugate Real InnerProductSpace

namespace TauCeti.SU11

/-- The circle `ℝ / 2πℤ` carrying the angle `θ`. -/
local notation "𝕋" => AddCircle (2 * π)

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- **The multiplier as a product of principal powers.** Where the denominator
`u = b e^{iθ} + conj a` lies in the slit plane,
`|u|^{2τ} (u/|u|)^e (conj u / u)^n = u^{τ - m} (conj u)^{τ + m}` with `m = n - e/2`. -/
theorem principalMultiplier_mul_zpow (τ : ℂ) (e : Fin 2) (g : SU11) (θ : 𝕋) (n : ℤ)
    (hu : circleDenominator g (AddCircle.fourier 1 θ) ∈ slitPlane) :
    principalMultiplier τ e g θ *
        (conj (circleDenominator g (AddCircle.fourier 1 θ)) /
          circleDenominator g (AddCircle.fourier 1 θ)) ^ n =
      circleDenominator g (AddCircle.fourier 1 θ) ^ (τ - (n - (e : ℕ) / 2)) *
        conj (circleDenominator g (AddCircle.fourier 1 θ)) ^ (τ + (n - (e : ℕ) / 2)) := by
  simp only [principalMultiplier_def]
  set u := circleDenominator g (AddCircle.fourier 1 θ)
  have hu0 : u ≠ 0 := slitPlane_ne_zero hu
  have hc0 : conj u ≠ 0 := (map_ne_zero _).2 hu0
  have harg : u.arg ≠ π := (mem_slitPlane_iff_arg.1 hu).1
  have hnorm : (‖u‖ : ℂ) = exp (log u).re := by
    rw [← ofReal_exp, log_re, Real.exp_log (norm_pos_iff.2 hu0)]
  have hconj : conj u = exp (conj (log u)) := by rw [← log_conj u harg, exp_log hc0]
  have hA : (‖u‖ : ℂ) ^ (2 * τ) = exp ((log u).re * (2 * τ)) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu0)),
      ← ofReal_log (norm_nonneg _), log_re]
  have hB : (u / ‖u‖) ^ (e : ℕ) = exp ((e : ℕ) * (log u - (log u).re)) := by
    rw [exp_natCast_mul, exp_sub, exp_log hu0, ← hnorm]
  have hC : (conj u / u) ^ n = exp (n * (conj (log u) - log u)) := by
    rw [exp_intCast_mul, exp_sub, exp_log hu0, ← hconj]
  rw [hA, hB, hC, cpow_def_of_ne_zero hu0, cpow_def_of_ne_zero hc0, log_conj u harg,
    ← exp_add, ← exp_add, ← exp_add]
  congr 1
  obtain ⟨x, y, hxy⟩ : ∃ x y : ℝ, log u = x + y * I := ⟨_, _, (re_add_im _).symm⟩
  rw [hxy]
  simp only [map_add, map_mul, conj_ofReal, conj_I, add_re, mul_re, ofReal_re, ofReal_im, I_re,
    I_im]
  push_cast
  ring

/-- On the boost `b_t` the denominator at `e^{ix}` is `A_t(x) = cosh(t/2) + sinh(t/2) e^{ix}`. -/
theorem circleDenominator_boost_fourier (t x : ℝ) :
    circleDenominator (boost t) (AddCircle.fourier 1 (x : 𝕋)) = boostFactor t x := by
  rw [circleDenominator_def, entryA_boost, entryB_boost, conj_ofReal, AddCircle.fourier_coe_apply,
    boostFactor_def, add_comm]
  congr 3
  push_cast
  field_simp

/-- The integrand of the boost matrix element: on the circle, `conj (e^{in'θ}) T(b_t) e^{inθ}` is
`e^{-i(n' - n)θ} (conj u)^{τ + m} u^{τ - m}` with `u = A_t(θ)` and `m = n - e/2`. -/
private theorem conj_fourier_mul_principalAction_boost (τ : ℂ) (e : Fin 2) (n' n : ℤ) (t : ℝ)
    (θ : 𝕋) :
    conj (AddCircle.fourier n' θ) * principalAction τ e (boost t) (AddCircle.fourier n) θ =
      AddCircle.fourier (-(n' - n)) θ *
        (conj (circleDenominator (boost t) (AddCircle.fourier 1 θ)) ^ (τ + (n - (e : ℕ) / 2)) *
          circleDenominator (boost t) (AddCircle.fourier 1 θ) ^ (τ - (n - (e : ℕ) / 2))) := by
  have hre : 0 < (circleDenominator (boost t) (AddCircle.fourier 1 θ)).re := by
    induction θ using QuotientAddGroup.induction_on with
    | H x => rw [circleDenominator_boost_fourier]; exact re_boostFactor_pos t x
  have hz : ‖(AddCircle.fourier 1 θ : ℂ)‖ = 1 := norm_fourier_apply 1 θ
  have hz0 : (AddCircle.fourier 1 θ : ℂ) ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
  have hzc := TauCeti.RCLike.mul_conj_eq_one_iff.2 hz
  have hdisk : diskAct (boost t) (AddCircle.fourier 1 θ) = AddCircle.fourier 1 θ *
      (conj (circleDenominator (boost t) (AddCircle.fourier 1 θ)) /
        circleDenominator (boost t) (AddCircle.fourier 1 θ)) := by
    rw [diskAct_def, ← mul_div_assoc]
    congr 1
    simp only [circleDenominator_def, entryA_boost, entryB_boost, conj_ofReal, map_add, map_mul]
    linear_combination (-(Real.sinh (t / 2) : ℂ)) * hzc
  rw [principalAction_def, fourier_apply_eq_coe_toCircle_zpow n, ← AddCircle.fourier_one,
    fourier_circleAct, hdisk, mul_zpow, ← AddCircle.fourier_neg,
    fourier_apply_eq_coe_toCircle_zpow (-n'), ← AddCircle.fourier_one,
    fourier_apply_eq_coe_toCircle_zpow (-(n' - n)), ← AddCircle.fourier_one,
    show -(n' - n) = -n' + n by ring, zpow_add₀ hz0, mul_comm (conj _ ^ _),
    ← principalMultiplier_mul_zpow τ e (boost t) θ n (mem_slitPlane_iff.2 (.inl hre))]
  ring

/-- **Boost matrix elements of the principal series.** With `m' = n' - e/2` and `m = n - e/2`,
`D_{m'm}(b_t) = 𝔓^τ_{m'm}(cosh t)`. -/
theorem principalSeries_matrixElement_boost (τ : ℂ) (e : Fin 2) (n' n : ℤ) (t : ℝ) :
    matrixElement (principalSeries τ e) (AddCircle.fourierBasis (T := 2 * π)) n' n (boost t) =
      boostMatrixElement τ (n' - (e : ℕ) / 2) (n - (e : ℕ) / 2) t := by
  set m : ℝ := n - (e : ℕ) / 2
  have hq := (isQuasiInvariantWith_haarAddCircle.quasiMeasurePreserving_smul
    (boost t)⁻¹).ae_eq_comp (AddCircle.coeFn_fourierLp (T := 2 * π) 2 n)
  simp only [circleMulAction_smul, inv_inv] at hq
  have hint :
      matrixElement (principalSeries τ e) (AddCircle.fourierBasis (T := 2 * π)) n' n (boost t) =
        AddCircle.fourierCoeff (fun θ : 𝕋 ↦
          conj (circleDenominator (boost t) (AddCircle.fourier 1 θ)) ^ (τ + m) *
            circleDenominator (boost t) (AddCircle.fourier 1 θ) ^ (τ - m)) (n' - n) := by
    rw [matrixElement_def, AddCircle.coe_fourierBasis, L2.inner_def, AddCircle.fourierCoeff]
    refine integral_congr_ae ?_
    filter_upwards [principalSeries_ae_eq τ e (boost t) (AddCircle.fourierLp 2 n),
      AddCircle.coeFn_fourierLp 2 n', hq] with θ h₁ h₂ h₃
    simp only [Function.comp_apply] at h₃
    rw [h₁, h₂, RCLike.inner_apply', principalAction_def, h₃, ← principalAction_def,
      conj_fourier_mul_principalAction_boost]
    simp only [m]
    push_cast
    simp only [smul_eq_mul]
  rw [hint, show (n' : ℝ) - (e : ℕ) / 2 = m + ((n' - n : ℤ) : ℝ) by push_cast; ring,
    ← fourierCoeffOn_boostFactor_cpow_mul, AddCircle.fourierCoeffOn_eq_integral,
    AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
  simp only [sub_zero]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [circleDenominator_boost_fourier, conj_boostFactor]
  simp only [AddCircle.fourier_coe_apply, sub_zero]

/-- **Euler factorization of matrix elements.** With `e_m = e^{inθ}`, `m = n - e/2`,
`D_{m'm}(g(α, t, γ)) = e^{im'α} D_{m'm}(b_t) e^{imγ}`. -/
theorem principalSeries_matrixElement_euler (τ : ℂ) (e : Fin 2) (n' n : ℤ) (α t γ : ℝ) :
    let D := matrixElement (principalSeries τ e) (AddCircle.fourierBasis (T := 2 * π)) n' n
    D (euler α t γ) =
      Complex.exp (((n' : ℂ) - (e : ℂ) / 2) * α * Complex.I) * D (boost t) *
        Complex.exp (((n : ℂ) - (e : ℂ) / 2) * γ * Complex.I) := by
  intro D
  have hinv : (rotation α)⁻¹ = rotation (-α) :=
    inv_eq_of_mul_eq_one_right (by rw [← rotation_add, add_neg_cancel, rotation_zero])
  have hτ : -conj (-conj τ - 1) - 1 = τ := by
    simp only [map_sub, map_neg, conj_conj, map_one]
    ring
  have hleft := inner_principalSeries (-conj τ - 1) e (rotation α)⁻¹ (AddCircle.fourierLp 2 n')
    (principalSeries τ e (boost t) (principalSeries τ e (rotation γ) (AddCircle.fourierLp 2 n)))
  rw [hτ, inv_inv, hinv, principalSeries_rotation, inner_smul_left] at hleft
  simp only [D, matrixElement_def, AddCircle.coe_fourierBasis, euler_def, map_mul,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  rw [← hleft, principalSeries_rotation, map_smul, inner_smul_right, ← exp_conj]
  simp only [map_mul, map_sub, map_div₀, conj_ofReal, conj_I, map_intCast, map_natCast,
    map_ofNat]
  push_cast
  ring_nf

/-- **Principal-series matrix elements.** With `m' = n' - e/2` and `m = n - e/2`,
`D_{m'm}(g(α, t, γ)) = e^{i(m'α + mγ)} 𝔓^τ_{m'm}(cosh t)`. -/
theorem principalSeries_matrixElement_euler_eq (τ : ℂ) (e : Fin 2) (n' n : ℤ) (α t γ : ℝ) :
    matrixElement (principalSeries τ e) (AddCircle.fourierBasis (T := 2 * π)) n' n (euler α t γ) =
      Complex.exp ((((n' - (e : ℕ) / 2 : ℝ) * α + (n - (e : ℕ) / 2 : ℝ) * γ : ℝ) : ℂ) *
          Complex.I) *
        boostMatrixElement τ (n' - (e : ℕ) / 2) (n - (e : ℕ) / 2) t := by
  rw [principalSeries_matrixElement_euler, principalSeries_matrixElement_boost,
    mul_right_comm, ← exp_add]
  congr 2
  push_cast
  ring

end TauCeti.SU11
