/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import TauCeti.RepresentationTheory.Continuous.MatrixCoefficient.HilbertBasis
public import TauCeti.RepresentationTheory.MotionGroup.Translation
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.SpecialFunctions.Bessel.PlaneWave
import TauCeti.GroupTheory.SpecificGroups.MotionGroup.Complex

/-!
# Matrix elements of the circle model

Let `U` be a realization of the circle model `T_R` on `L²` of the circle, and let
`D_{mn}(g) = ⟪eₘ, U g eₙ⟫` be its matrix elements in the Fourier basis. For the motion
`planePolar r φ α`, which rotates by `α` and then translates by `r` in direction `φ`,

`D_{mn}(g(r, φ; α)) = i^{n-m} e^{i(n-m)φ} e^{-inα} J_{n-m}(R r)`.

Changing the sign of the frequency multiplies `D_{mn}` by `(-1)^{m-n}`. The derivative of
`t ↦ D_{mn}(g · g(t, β; 0))` at `t = 0` couples the two adjacent columns:
it is `(iR/2)(e^{-iβ} D_{m,n+1}(g) + e^{iβ} D_{m,n-1}(g))`.

## Main results

* `TauCeti.MotionGroup.IsCircleRealization.matrixElement_eq_fourierCoeff`: `D_{mn}(g)` is the
  `m`-th Fourier coefficient of the pointwise action of `g` on the `n`-th character.
* `TauCeti.MotionGroup.IsCircleRealization.matrixElement_planePolar`: the Bessel formula above.
* `TauCeti.MotionGroup.IsCircleRealization.matrixElement_neg`: the sign change `R ↦ -R`.
* `TauCeti.MotionGroup.IsCircleRealization.hasDerivAt_matrixElement_mul_translation`: the
  derivative along right translations.

All statements hold for every realization of `T_R` and every complex frequency `R`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  vol. 1, §4.1.2 (4)–(9), p. 167, and §4.1.3 (1)–(5), pp. 167–168.
* The statements and the first proofs are adapted from B. Braams, `lean-SFVK`,
  `SFVK/MotionGroups/MatrixElements.lean`, <https://github.com/bjbraams/lean-SFVK>.
-/

public noncomputable section

open Complex MeasureTheory Matrix.SpecialOrthogonalGroup ContRepresentation
open scoped Real InnerProductSpace

namespace TauCeti.MotionGroup

local notation "𝕋" => AddCircle (2 * π)
local notation "E" => EuclideanSpace ℝ (Fin 2)
local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
local notation "σ" => AddCircle.haarAddCircle (T := 2 * π)
local notation "𝔢" => AddCircle.fourierBasis (T := 2 * π)
local notation "H" => Lp ℂ 2 σ

variable {R : ℂ} {U : ContRepresentation ℂ (MotionGroup 2) H}

namespace IsCircleRealization

/-- The matrix element `D_{mn}(g)` of a realization is the `m`-th Fourier coefficient of the
pointwise circle action of `g` on the `n`-th character. -/
theorem matrixElement_eq_fourierCoeff (hU : IsCircleRealization R U) (m n : ℤ)
    (g : MotionGroup 2) :
    matrixElement U 𝔢 m n g =
      AddCircle.fourierCoeff (circleAction R g (AddCircle.fourier n)) m := by
  rw [matrixElement_def, ← HilbertBasis.repr_apply_apply, AddCircle.fourierBasis_repr,
    AddCircle.fourierCoeff, AddCircle.fourierCoeff, AddCircle.coe_fourierBasis]
  have hshift := (measurePreserving_sub_right σ (rotAngleHom g.right).toAdd).quasiMeasurePreserving
    |>.ae_eq_comp (AddCircle.coeFn_fourierLp (T := 2 * π) 2 n)
  refine integral_congr_ae ?_
  filter_upwards [hU.ae_eq g (AddCircle.fourierLp 2 n), hshift] with ψ h₁ h₂
  rw [h₁, circleAction_apply, circleAction_apply]
  simp only [Function.comp_apply] at h₂
  rw [h₂]

/-- **Matrix elements of `T_R`.** For every realization,
`D_{mn}(g(r, φ; α)) = i^{n-m} e^{i(n-m)φ} e^{-inα} J_{n-m}(R r)`. -/
theorem matrixElement_planePolar (hU : IsCircleRealization R U) (m n : ℤ) (r φ α : ℝ) :
    matrixElement U 𝔢 m n (planePolar r φ α) =
      I ^ (n - m) * exp ((n - m : ℤ) * φ * I) * exp (-(n * α * I)) *
        besselJ (n - m : ℤ) (R * r) := by
  have h : circleAction R (planePolar r φ α) (AddCircle.fourier n) = fun ψ ↦
      exp (I * R * (⟪r • (circleSphereHomeomorph (φ : 𝕋) : E),
        (circleSphereHomeomorph ψ : E)⟫_ℝ : ℂ)) * AddCircle.fourier n (ψ - (α : 𝕋)) := by
    funext ψ
    simp only [circleAction_apply, circleMultiplier_def, planePolar_left_toAdd, planePolar_right,
      rotAngleHom_planeRotation, toAdd_ofAdd, circleSphereHomeomorph_coe_eq_planePoint]
  rw [hU.matrixElement_eq_fourierCoeff, h, TauCeti.fourierCoeff_exp_inner_mul_fourier_sub,
    AddCircle.fourier_coe_two_pi, AddCircle.fourier_coe_two_pi]
  push_cast
  ring_nf

/-- **Sign change of the frequency.** For realizations of `T_R` and `T_{-R}`,
`D^{-R}_{mn} = (-1)^{m-n} D^R_{mn}`. -/
theorem matrixElement_neg {U' : ContRepresentation ℂ (MotionGroup 2) H}
    (hU : IsCircleRealization R U) (hU' : IsCircleRealization (-R) U') (m n : ℤ)
    (g : MotionGroup 2) :
    matrixElement U' 𝔢 m n g =
      (-1 : ℂ) ^ (m - n) * matrixElement U 𝔢 m n g := by
  obtain ⟨φ, α, hg⟩ := exists_planePolar g
  rw [hg, hU.matrixElement_planePolar, hU'.matrixElement_planePolar, neg_mul, besselJ_int_neg,
    ← neg_sub n m, zpow_neg, ← inv_zpow, inv_neg, inv_one]
  ring

/-- **Lie derivative of the matrix elements.** Along right translations in direction `β`,
`d/dt D_{mn}(g · g(t, β; 0)) |₀ = (iR/2)(e^{-iβ} D_{m,n+1}(g) + e^{iβ} D_{m,n-1}(g))`. -/
theorem hasDerivAt_matrixElement_mul_translation (hU : IsCircleRealization R U) (m n : ℤ)
    (β : ℝ) (g : MotionGroup 2) :
    HasDerivAt (fun t : ℝ ↦ matrixElement U 𝔢 m n (g * planePolar t β 0))
      (I * R / 2 * (exp (-(β * I)) * matrixElement U 𝔢 m (n + 1) g +
        exp (β * I) * matrixElement U 𝔢 m (n - 1) g)) 0 := by
  let L : H →L[ℂ] ℂ := (innerSL ℂ (𝔢 m : H)).comp (U g)
  have hd := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hU.hasDerivAt_translation_fourierLp β n)
  simpa only [matrixElement_def, map_mul, mul_apply_eq_comp, AddCircle.coe_fourierBasis,
    Function.comp_def, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, map_smul, map_add, inner_smul_right, inner_add_right, smul_eq_mul,
    L] using hd

end IsCircleRealization

end TauCeti.MotionGroup
