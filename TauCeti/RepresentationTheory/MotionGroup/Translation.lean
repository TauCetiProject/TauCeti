/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.MotionGroup.Realization
import TauCeti.Analysis.Fourier.Monomial
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Infinitesimal translations of the circle model

Translation in direction `β` has generator given by multiplication by `i R cos(ψ - β)`.
It couples the Fourier mode `n` to its two neighbors. The sum of squares of the two
coordinate generators acts by the scalar `-R²`. The ladder identity holds pointwise
and in the norm of `L²`, so it can be used inside closed invariant subspaces.

See Vilenkin and Klimyk, *Representation of Lie Groups and Special Functions*, vol. 1,
§4.1.2 (4)–(9), p. 167, and Miller, *Lie Theory and Special Functions*, §3-7, p. 71.
For the pointwise results see also B. Braams, *lean-SFVK*,
`SFVK/MotionGroups/MatrixElements.lean`.
-/

public noncomputable section

open Complex AddCircle MeasureTheory Matrix.SpecialOrthogonalGroup
open scoped Real InnerProductSpace

namespace TauCeti.MotionGroup

local notation "𝕋" => AddCircle (2 * π)
local notation "E" => EuclideanSpace ℝ (Fin 2)
local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- On the translation subgroup the circle action is multiplication by an exponential
linear in the signed displacement `t`. -/
theorem circleAction_translation (R : ℂ) (t β : ℝ) (f : 𝕋 → ℂ) (ψ : 𝕋) :
    circleAction R (planePolar t β 0) f ψ =
      exp (t • (I * R * (⟪planePoint β, (circleSphereHomeomorph ψ : E)⟫_ℝ : ℂ))) * f ψ := by
  simp only [circleAction_apply, circleMultiplier_def, planePolar_left_toAdd, planePolar_right,
    planeRotation_zero, map_one, toAdd_one, sub_zero, real_inner_smul_left, ofReal_mul, real_smul]
  congr 2
  ring

/-- The directional cosine splits the character of index `n` into its two neighbors. -/
private theorem translationGenerator_mul_fourier (R : ℂ) (β : ℝ) (n : ℤ) (ψ : 𝕋) :
    I * R * (⟪planePoint β, (circleSphereHomeomorph ψ : E)⟫_ℝ : ℂ) * AddCircle.fourier n ψ =
      I * R / 2 * (exp (-(β * I)) * AddCircle.fourier (n + 1) ψ +
        exp (β * I) * AddCircle.fourier (n - 1) ψ) := by
  induction ψ using QuotientAddGroup.induction_on with | H ψ =>
  rw [← circleSphereHomeomorph_coe_eq_planePoint, inner_circleSphereHomeomorph,
    ← AddCircle.coe_sub, Function.Periodic.lift_coe, ofReal_cos, Complex.cos,
    ofReal_sub, neg_mul, sub_mul, neg_sub,
    sub_eq_add_neg n, AddCircle.fourier_add, AddCircle.fourier_add]
  simp only [fourier_coe_two_pi, Int.cast_one, Int.cast_neg, neg_mul,
    one_mul, sub_eq_add_neg, exp_add]
  ring

/-- **Ladder identity.** The derivative of a translated Fourier mode in direction `β`,
at zero displacement, is a linear combination of the two adjacent modes. -/
theorem hasDerivAt_circleAction_fourier (R : ℂ) (β : ℝ) (n : ℤ) (ψ : 𝕋) :
    HasDerivAt (fun t : ℝ ↦ circleAction R (planePolar t β 0) (AddCircle.fourier n) ψ)
      (I * R / 2 * (exp (-(β * I)) * AddCircle.fourier (n + 1) ψ +
        exp (β * I) * AddCircle.fourier (n - 1) ψ)) 0 := by
  rw [← translationGenerator_mul_fourier]
  simp only [circleAction_translation, Complex.exp_eq_exp_ℂ]
  simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
    (hasDerivAt_exp_smul_const (I * R * (⟪planePoint β, (circleSphereHomeomorph ψ : E)⟫_ℝ : ℂ))
      (0 : ℝ)).mul_const (AddCircle.fourier n ψ)

/-- The square of the generator along a direction acts by the square of the corresponding
linear form. -/
private theorem deriv_deriv_circleAction_translation (R : ℂ) (β : ℝ) (f : 𝕋 → ℂ) (ψ : 𝕋) :
    deriv (deriv fun t : ℝ ↦ circleAction R (planePolar t β 0) f ψ) 0 =
      (I * R * (⟪planePoint β, (circleSphereHomeomorph ψ : E)⟫_ℝ : ℂ)) ^ 2 * f ψ := by
  let z := I * R * (⟪planePoint β, (circleSphereHomeomorph ψ : E)⟫_ℝ : ℂ)
  have hd (t : ℝ) : deriv (fun s : ℝ ↦ circleAction R (planePolar s β 0) f ψ) t =
      NormedSpace.exp (t • z) * z * f ψ := by
    simp only [circleAction_translation, Complex.exp_eq_exp_ℂ]
    exact ((hasDerivAt_exp_smul_const z t).mul_const (f ψ)).deriv
  rw [funext hd, (((hasDerivAt_exp_smul_const z (0 : ℝ)).mul_const z).mul_const (f ψ)).deriv]
  simp [sq, z]

/-- **Casimir value.** The two coordinate translations have sum of second derivatives
`-R² f` at the identity, for every function on the circle. -/
theorem circleAction_casimir (R : ℂ) (f : 𝕋 → ℂ) (ψ : 𝕋) :
    deriv (deriv fun t : ℝ ↦ circleAction R (planePolar t 0 0) f ψ) 0 +
      deriv (deriv fun t : ℝ ↦ circleAction R (planePolar t (π / 2) 0) f ψ) 0 =
        -R ^ 2 * f ψ := by
  induction ψ using QuotientAddGroup.induction_on with | H ψ =>
  simp only [deriv_deriv_circleAction_translation, ← circleSphereHomeomorph_coe_eq_planePoint,
    inner_circleSphereHomeomorph, ← AddCircle.coe_sub, Function.Periodic.lift_coe, sub_zero,
    Real.cos_sub_pi_div_two, mul_pow, I_sq, ← add_mul, ← mul_add, ← ofReal_pow, ← ofReal_add,
    Real.cos_sq_add_sin_sq, ofReal_one, mul_one, neg_one_mul]

/-- **Ladder identity in L².** The translation orbit of a Fourier vector has a norm
derivative at the identity, for arbitrary complex frequency. -/
theorem IsCircleRealization.hasDerivAt_translation_fourierLp {R : ℂ}
    {U : ContRepresentation ℂ (MotionGroup 2) (Lp ℂ 2 (haarAddCircle (T := 2 * π)))}
    (hU : IsCircleRealization R U) (β : ℝ) (n : ℤ) :
    HasDerivAt (fun t : ℝ ↦ U (planePolar t β 0) (AddCircle.fourierLp 2 n))
      ((I * R / 2) • (exp (-(β * I)) • AddCircle.fourierLp 2 (n + 1) +
        exp (β * I) • AddCircle.fourierLp 2 (n - 1))) 0 := by
  -- Differentiate the exponential in the Banach algebra of continuous functions,
  -- then apply the continuous inclusion into L².
  let B : C(𝕋, ℂ) := ⟨fun ψ ↦ I * R * (⟪planePoint β, (circleSphereHomeomorph ψ : E)⟫_ℝ : ℂ),
    by fun_prop⟩
  let L : C(𝕋, ℂ) →L[ℂ] Lp ℂ 2 haarAddCircle := ContinuousMap.toLp 2 haarAddCircle ℂ
  have horbit (t : ℝ) : U (planePolar t β 0) (AddCircle.fourierLp 2 n) =
      L (NormedSpace.exp (t • B) * AddCircle.fourier n) := by
    refine Lp.ext ?_
    filter_upwards [hU.ae_eq (planePolar t β 0) (AddCircle.fourierLp 2 n),
      AddCircle.coeFn_fourierLp (T := 2 * π) 2 n,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarAddCircle
        (NormedSpace.exp (t • B) * AddCircle.fourier n)] with ψ h₁ h₂ h₃
    have he := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ ψ)
      (continuous_eval_const ψ) (t • B)
    simp only [ContinuousMap.evalAlgHom_apply, smul_apply] at he
    rw [h₁, h₃, circleAction_translation, h₂, mul_apply, he, Complex.exp_eq_exp_ℂ]
    rfl
  have hB : B * AddCircle.fourier n = (I * R / 2) •
      (exp (-(β * I)) • AddCircle.fourier (n + 1) + exp (β * I) • AddCircle.fourier (n - 1)) := by
    ext ψ
    simp only [mul_apply, add_apply, smul_apply,
      smul_eq_mul, B, ContinuousMap.coe_mk, translationGenerator_mul_fourier]
  simp only [horbit]
  have hd := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_exp_smul_const B (0 : ℝ)).mul_const (AddCircle.fourier n))
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', zero_smul,
    NormedSpace.exp_zero, one_mul, hB, map_smul, map_add] using hd

end TauCeti.MotionGroup
