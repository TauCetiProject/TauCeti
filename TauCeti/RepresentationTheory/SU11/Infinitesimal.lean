/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Infinitesimal
public import TauCeti.RepresentationTheory.SU11.ImaginaryAngle
public import TauCeti.RepresentationTheory.SU11.PrincipalSeries
import TauCeti.Analysis.Calculus.ContinuousMap.Basic
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Recurrences
import TauCeti.RepresentationTheory.SU11.MatrixElement

/-!
# Infinitesimal operators of the principal series of `SU(1,1)`

The principal series `T = TauCeti.SU11.principalSeries τ e` acts on `L²` of the circle, where the
characters `e_m = e^{inθ}`, `m = n - e/2`, are weight vectors of the rotations. This file computes
on them the derivatives `A₁`, `A₂`, `A₃` at the identity along the three one-parameter subgroups
`TauCeti.SU11.boost`, `TauCeti.SU11.boostY` and `TauCeti.SU11.rotation`. The operators
`J₊ = -A₁ + i A₂` and `J₋ = -A₁ - i A₂` raise and lower the weight `m` by one,
`J₊ e_m = (m - τ) e_{m+1}` and `J₋ e_m = -(m + τ) e_{m-1}`, while `J₃ = -i A₃` is
multiplication by `m`, and the Casimir operator `A₁² + A₂² - A₃²` is the scalar `τ(τ + 1)`.

On the boost `b_t`, the function `T(b_t) e_m` is a product of complex powers of
`u = cosh(t/2) + sinh(t/2) e^{iθ}` and `conj u`, whose derivative in `t` is
`½ (τ - m) T(b_t) e_{m+1} + ½ (τ + m) T(b_t) e_{m-1}` at every point of the circle. The right side
is continuous in `t` for the uniform norm, so this is the derivative in the uniform norm, hence in
`L²`. The boosts `boostY` are the conjugates of `boost` by a quarter turn, which multiplies
`e_{m±1}` by `±i` relative to `e_m`.

## Main results

* `TauCeti.SU11.hasDerivAt_principalSeries_boost`: the derivative of the orbit of `e_m` along the
  boosts, at every `t`; `TauCeti.SU11.hasDerivAt_principalSeries_boostY_zero` and
  `TauCeti.SU11.hasDerivAt_principalSeries_rotation_zero` are the derivatives at `0` along the
  other two subgroups.
* `TauCeti.SU11.contDiff_principalSeries_boost`, `TauCeti.SU11.contDiff_principalSeries_boostY`,
  `TauCeti.SU11.contDiff_principalSeries_rotation`: these orbits are smooth.
* `TauCeti.SU11.infinitesimal_boost_principalSeries`,
  `TauCeti.SU11.infinitesimal_boostY_principalSeries`,
  `TauCeti.SU11.infinitesimal_rotation_principalSeries`: the operators `A₁`, `A₂`, `A₃` on `e_m`.
* `TauCeti.SU11.principalSeries_raising`, `TauCeti.SU11.principalSeries_lowering`,
  `TauCeti.SU11.principalSeries_weight`: the operators `J₊`, `J₋`, `J₃` on `e_m`.
* `TauCeti.SU11.principalSeries_casimir`: the Casimir eigenvalue `τ(τ + 1)`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §6.4.1 (6)–(15), pp. 299–300, and §6.4.4, pp. 305–306. Their basis is
  `e^{-ikθ}`, so their `H₊`, `H₋`, `H₃` are `J₋`, `J₊`, `-J₃`.
* W. Miller, *Lie Theory and Special Functions*, Academic Press, 1968, §5-18, pp. 227–232.
-/

public noncomputable section

open Complex MeasureTheory ContRepresentation
open scoped Real ContDiff

namespace TauCeti.SU11

/-- The circle `ℝ / 2πℤ` carrying the angle `θ`. -/
local notation "𝕋" => AddCircle (2 * π)

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The character `e^{inθ}` as a vector of `L²` of the circle. -/
local notation "𝐞" => AddCircle.fourierLp (T := 2 * π) 2

/-! ### The boosts -/

/-- The boost `b_t` on the character `e^{inθ}` is the integrand of the boost matrix elements with
second index `-m`, `m = n - e/2`. -/
private theorem principalAction_boost_fourier_eq_boostIntegrand (τ : ℂ) (e : Fin 2) (n : ℤ)
    (t x : ℝ) :
    principalAction τ e (boost t) (AddCircle.fourier n) (x : 𝕋) =
      boostIntegrand τ (-(n - (e : ℕ) / 2)) n t x := by
  rw [principalAction_boost_fourier, circleDenominator_boost_fourier, conj_boostFactor,
    boostIntegrand_def, AddCircle.fourier_coe_two_pi]
  push_cast
  ring_nf

/-- **The boosts on characters are differentiable in `L²`.** With `m = n - e/2`, the orbit of
`e_m = e^{inθ}` along the boosts has the derivative
`½ (τ - m) T(b_t) e_{m+1} + ½ (τ + m) T(b_t) e_{m-1}` at every `t`. -/
theorem hasDerivAt_principalSeries_boost (τ : ℂ) (e : Fin 2) (n : ℤ) (t : ℝ) :
    HasDerivAt (fun s ↦ principalSeries τ e (boost s) (𝐞 n))
      (((τ - (n - (e : ℂ) / 2)) / 2) • principalSeries τ e (boost t) (𝐞 (n + 1)) +
        ((τ + (n - (e : ℂ) / 2)) / 2) • principalSeries τ e (boost t) (𝐞 (n - 1))) t := by
  set c : ℂ := (τ - (n - (e : ℂ) / 2)) / 2 with hc
  set d : ℂ := (τ + (n - (e : ℂ) / 2)) / 2 with hd
  let T (k : ℤ) (s : ℝ) : C(𝕋, ℂ) :=
    continuousMultiplierRepresentation (isMultiplierCocycle_principalMultiplier τ e)
      (continuous_principalMultiplier τ e) (boost s) (AddCircle.fourier k)
  have hT (k : ℤ) (s x : ℝ) :
      T k s (x : 𝕋) = boostIntegrand τ (-(k - (e : ℕ) / 2)) k s x := by
    rw [continuousMultiplierRepresentation_apply, ← principalAction_eq_multiplierAction,
      principalAction_boost_fourier_eq_boostIntegrand]
  have hcont (k : ℤ) : Continuous (T k) :=
    (continuous_continuousMultiplierRepresentation_apply _ _
      (continuous_uncurry_principalMultiplier τ e) _).comp continuous_boost
  -- The derivative in the uniform norm is computed pointwise on the circle.
  have hderiv : HasDerivAt (T n) (c • T (n + 1) t + d • T (n - 1) t) t := by
    refine ContinuousMap.hasDerivAt_of_apply (f' := fun s ↦ c • T (n + 1) s + d • T (n - 1) s)
      (.of_forall fun s θ ↦ ?_)
      (((hcont _).const_smul c).add ((hcont _).const_smul d)).continuousAt
    induction θ using QuotientAddGroup.induction_on with
    | H x =>
      simp only [_root_.add_apply, _root_.smul_apply, hT, smul_eq_mul]
      refine (hasDerivAt_boostIntegrand_radius τ _ n s x).congr_deriv ?_
      rw [hc, hd]
      push_cast
      ring_nf
  have hL := ((ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 2 * π)) ℂ).restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt t hderiv
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', map_add, map_smul, T,
    ← principalSeries_toLp] using hL

/-- The orbits of the characters `e^{inθ}` along the boosts are smooth in `L²`. -/
theorem contDiff_principalSeries_boost (τ : ℂ) (e : Fin 2) (n : ℤ) :
    ContDiff ℝ ∞ fun s ↦ principalSeries τ e (boost s) (𝐞 n) := by
  refine contDiff_infty.2 fun k ↦ ?_
  induction k generalizing n with
  | zero =>
    exact contDiff_zero.2 ((continuous_principalSeries_apply τ e _).comp continuous_boost)
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_principalSeries_boost τ e n t).differentiableAt, by simp, ?_⟩
    rw [funext fun t ↦ (hasDerivAt_principalSeries_boost τ e n t).deriv]
    exact ((ih _).const_smul _).add ((ih _).const_smul _)

/-- **The infinitesimal operator `A₁` along the boosts.** With `m = n - e/2`,
`A₁ e_m = ½ (τ - m) e_{m+1} + ½ (τ + m) e_{m-1}`. -/
theorem infinitesimal_boost_principalSeries (τ : ℂ) (e : Fin 2) (n : ℤ) :
    (principalSeries τ e).infinitesimal boost (𝐞 n) =
      ((τ - (n - (e : ℂ) / 2)) / 2) • 𝐞 (n + 1) + ((τ + (n - (e : ℂ) / 2)) / 2) • 𝐞 (n - 1) :=
  infinitesimal_eq_of_hasDerivAt <| by
    simpa only [boost_zero, map_one, one_apply_eq_self] using
      hasDerivAt_principalSeries_boost τ e n 0

/-! ### The boosts in the imaginary direction -/

/-- The boost `boostY t` is the conjugate of `boost t` by a quarter turn, and the quarter turn
acts on the character `e^{inθ}` by a phase. -/
private theorem principalSeries_boostY_fourierLp (τ : ℂ) (e : Fin 2) (n : ℤ) (t : ℝ) :
    principalSeries τ e (boostY t) (𝐞 n) =
      ((exp ((n - (e : ℂ) / 2) * (-(π / 2) : ℝ) * I) •
        principalSeries τ e (rotation (π / 2))).restrictScalars ℝ)
          (principalSeries τ e (boost t) (𝐞 n)) := by
  simp only [boostY_eq_euler, euler_def, map_mul, mul_apply_eq_comp,
    principalSeries_rotation, map_smul, ContinuousLinearMap.coe_restrictScalars',
    _root_.smul_apply]

/-- The orbits of the characters `e^{inθ}` along the boosts `boostY` are smooth in `L²`. -/
theorem contDiff_principalSeries_boostY (τ : ℂ) (e : Fin 2) (n : ℤ) :
    ContDiff ℝ ∞ fun s ↦ principalSeries τ e (boostY s) (𝐞 n) := by
  simp only [principalSeries_boostY_fourierLp]
  exact (ContinuousLinearMap.contDiff _).comp (contDiff_principalSeries_boost τ e n)

/-- The derivative at `0` of the orbit of `e_m = e^{inθ}`, `m = n - e/2`, along the boosts
`boostY` is `i (½ (τ - m) e_{m+1} - ½ (τ + m) e_{m-1})`. -/
theorem hasDerivAt_principalSeries_boostY_zero (τ : ℂ) (e : Fin 2) (n : ℤ) :
    HasDerivAt (fun s ↦ principalSeries τ e (boostY s) (𝐞 n))
      (I • (((τ - (n - (e : ℂ) / 2)) / 2) • 𝐞 (n + 1) -
        ((τ + (n - (e : ℂ) / 2)) / 2) • 𝐞 (n - 1))) 0 := by
  have h := hasDerivAt_principalSeries_boost τ e n 0
  simp only [boost_zero, map_one, one_apply_eq_self] at h
  simp only [principalSeries_boostY_fourierLp]
  refine (ContinuousLinearMap.hasFDerivAt _).comp_hasDerivAt (0 : ℝ) h |>.congr_deriv ?_
  -- The quarter turns multiply `e_{m+1}` by `i` and `e_{m-1}` by `-i`.
  have hup : exp ((n - (e : ℂ) / 2) * (-(π / 2) : ℝ) * I) *
      exp ((((n + 1 : ℤ) : ℂ) - (e : ℂ) / 2) * (π / 2 : ℝ) * I) = I := by
    refine (exp_add _ _).symm.trans (.trans ?_ exp_pi_div_two_mul_I)
    congr 1
    push_cast
    ring
  have hdown : exp ((n - (e : ℂ) / 2) * (-(π / 2) : ℝ) * I) *
      exp ((((n - 1 : ℤ) : ℂ) - (e : ℂ) / 2) * (π / 2 : ℝ) * I) = -I := by
    refine (exp_add _ _).symm.trans (.trans ?_ exp_neg_pi_div_two_mul_I)
    congr 1
    push_cast
    ring
  simp only [ContinuousLinearMap.coe_restrictScalars', _root_.smul_apply, map_add,
    map_smul, principalSeries_rotation]
  push_cast at hup hdown
  match_scalars
  · linear_combination ((τ - (n - (e : ℂ) / 2)) / 2) * hup
  · linear_combination ((τ + (n - (e : ℂ) / 2)) / 2) * hdown

/-- **The infinitesimal operator `A₂` along the boosts `boostY`.** With `m = n - e/2`,
`A₂ e_m = i (½ (τ - m) e_{m+1} - ½ (τ + m) e_{m-1})`. -/
theorem infinitesimal_boostY_principalSeries (τ : ℂ) (e : Fin 2) (n : ℤ) :
    (principalSeries τ e).infinitesimal boostY (𝐞 n) =
      I • (((τ - (n - (e : ℂ) / 2)) / 2) • 𝐞 (n + 1) -
        ((τ + (n - (e : ℂ) / 2)) / 2) • 𝐞 (n - 1)) :=
  infinitesimal_eq_of_hasDerivAt (hasDerivAt_principalSeries_boostY_zero τ e n)

/-! ### The rotations -/

/-- The orbits of the characters `e^{inθ}` along the rotations are smooth in `L²`. -/
theorem contDiff_principalSeries_rotation (τ : ℂ) (e : Fin 2) (n : ℤ) :
    ContDiff ℝ ∞ fun s ↦ principalSeries τ e (rotation s) (𝐞 n) := by
  simp only [principalSeries_rotation]
  exact ((contDiff_const.mul ofRealCLM.contDiff).mul contDiff_const).cexp.smul contDiff_const

/-- The derivative at `0` of the orbit of `e_m = e^{inθ}`, `m = n - e/2`, along the rotations is
`i m e_m`. -/
theorem hasDerivAt_principalSeries_rotation_zero (τ : ℂ) (e : Fin 2) (n : ℤ) :
    HasDerivAt (fun s ↦ principalSeries τ e (rotation s) (𝐞 n))
      ((I * (n - (e : ℂ) / 2)) • 𝐞 n) 0 := by
  simp only [principalSeries_rotation]
  have h := (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul ((n : ℂ) - (e : ℂ) / 2)).mul_const
    I).cexp
  refine (h.smul_const (𝐞 n)).congr_deriv ?_
  simp [mul_comm]

/-- **The infinitesimal operator `A₃` along the rotations.** With `m = n - e/2`,
`A₃ e_m = i m e_m`. -/
theorem infinitesimal_rotation_principalSeries (τ : ℂ) (e : Fin 2) (n : ℤ) :
    (principalSeries τ e).infinitesimal rotation (𝐞 n) = (I * (n - (e : ℂ) / 2)) • 𝐞 n :=
  infinitesimal_eq_of_hasDerivAt (hasDerivAt_principalSeries_rotation_zero τ e n)

/-! ### Ladder operators and the Casimir operator -/

/-- **The raising operator.** With `m = n - e/2`, the operator `J₊ = -A₁ + i A₂` acts by
`J₊ e_m = (m - τ) e_{m+1}`. -/
theorem principalSeries_raising (τ : ℂ) (e : Fin 2) (n : ℤ) :
    -(principalSeries τ e).infinitesimal boost (𝐞 n) +
        I • (principalSeries τ e).infinitesimal boostY (𝐞 n) =
      (n - (e : ℂ) / 2 - τ) • 𝐞 (n + 1) := by
  rw [infinitesimal_boost_principalSeries, infinitesimal_boostY_principalSeries, smul_smul,
    I_mul_I]
  module

/-- **The lowering operator.** With `m = n - e/2`, the operator `J₋ = -A₁ - i A₂` acts by
`J₋ e_m = -(m + τ) e_{m-1}`. -/
theorem principalSeries_lowering (τ : ℂ) (e : Fin 2) (n : ℤ) :
    -(principalSeries τ e).infinitesimal boost (𝐞 n) -
        I • (principalSeries τ e).infinitesimal boostY (𝐞 n) =
      (-(n - (e : ℂ) / 2 + τ)) • 𝐞 (n - 1) := by
  rw [infinitesimal_boost_principalSeries, infinitesimal_boostY_principalSeries, smul_smul,
    I_mul_I]
  module

/-- **The weight operator.** With `m = n - e/2`, the operator `J₃ = -i A₃` acts by
`J₃ e_m = m e_m`. -/
theorem principalSeries_weight (τ : ℂ) (e : Fin 2) (n : ℤ) :
    -(I • (principalSeries τ e).infinitesimal rotation (𝐞 n)) = (n - (e : ℂ) / 2) • 𝐞 n := by
  rw [infinitesimal_rotation_principalSeries, smul_smul, ← mul_assoc, I_mul_I]
  module

/-- **The Casimir eigenvalue.** The operator `A₁² + A₂² - A₃²` acts on every character `e^{inθ}`
by the scalar `τ(τ + 1)`. -/
theorem principalSeries_casimir (τ : ℂ) (e : Fin 2) (n : ℤ) :
    (principalSeries τ e).infinitesimal boost ((principalSeries τ e).infinitesimal boost (𝐞 n)) +
        (principalSeries τ e).infinitesimal boostY
          ((principalSeries τ e).infinitesimal boostY (𝐞 n)) -
        (principalSeries τ e).infinitesimal rotation
          ((principalSeries τ e).infinitesimal rotation (𝐞 n)) =
      (τ * (τ + 1)) • 𝐞 n := by
  have h₁ (k : ℤ) : DifferentiableAt ℝ (fun s ↦ principalSeries τ e (boost s) (𝐞 k)) 0 :=
    (hasDerivAt_principalSeries_boost τ e k 0).differentiableAt
  have h₂ (k : ℤ) : DifferentiableAt ℝ (fun s ↦ principalSeries τ e (boostY s) (𝐞 k)) 0 :=
    (hasDerivAt_principalSeries_boostY_zero τ e k).differentiableAt
  have h₃ : DifferentiableAt ℝ (fun s ↦ principalSeries τ e (rotation s) (𝐞 n)) 0 :=
    (hasDerivAt_principalSeries_rotation_zero τ e n).differentiableAt
  have hs₁ (c : ℂ) (k : ℤ) :
      DifferentiableAt ℝ (fun s ↦ principalSeries τ e (boost s) (c • 𝐞 k)) 0 := by
    simpa only [map_smul] using (h₁ k).fun_const_smul c
  have hs₂ (c : ℂ) (k : ℤ) :
      DifferentiableAt ℝ (fun s ↦ principalSeries τ e (boostY s) (c • 𝐞 k)) 0 := by
    simpa only [map_smul] using (h₂ k).fun_const_smul c
  rw [infinitesimal_boost_principalSeries, infinitesimal_add (hs₁ _ _) (hs₁ _ _),
    infinitesimal_smul _ (h₁ _), infinitesimal_smul _ (h₁ _),
    infinitesimal_boostY_principalSeries, smul_sub, smul_smul, smul_smul,
    infinitesimal_sub (hs₂ _ _) (hs₂ _ _), infinitesimal_smul _ (h₂ _),
    infinitesimal_smul _ (h₂ _), infinitesimal_rotation_principalSeries,
    infinitesimal_smul _ h₃]
  simp only [infinitesimal_boost_principalSeries, infinitesimal_boostY_principalSeries,
    infinitesimal_rotation_principalSeries, add_sub_cancel_right, sub_add_cancel]
  push_cast
  -- The coefficients of `e_{m+2}`, `e_m` and `e_{m-2}`.
  match_scalars
  · linear_combination
      ((τ - (n - (e : ℂ) / 2)) / 2 * ((τ - (n + 1 - (e : ℂ) / 2)) / 2)) * I_mul_I
  · linear_combination
      (-((τ - (n - (e : ℂ) / 2)) / 2 * ((τ + (n + 1 - (e : ℂ) / 2)) / 2)) -
        (τ + (n - (e : ℂ) / 2)) / 2 * ((τ - (n - 1 - (e : ℂ) / 2)) / 2) -
        (n - (e : ℂ) / 2) ^ 2) * I_mul_I
  · linear_combination
      ((τ + (n - (e : ℂ) / 2)) / 2 * ((τ + (n - 1 - (e : ℂ) / 2)) / 2)) * I_mul_I

end TauCeti.SU11
