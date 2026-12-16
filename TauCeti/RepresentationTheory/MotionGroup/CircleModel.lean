/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Group.Action.TypeTags
public import TauCeti.GroupTheory.SpecificGroups.MotionGroup.Polar
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.FinTwo.Circle
public import TauCeti.RepresentationTheory.Multiplier.Basic
import TauCeti.Analysis.Matrix.EuclideanLin.Transpose

/-!
# The circle model of the plane motion group

A motion translates by `a` after rotating through `α`. In the circle model at complex
frequency `R`, it sends `f(ψ)` to `exp(i R ⟪a, e(ψ)⟫) f(ψ - α)`, where `e` is the unit
direction parametrized by `circleSphereHomeomorph`. The angular shift rotates the direction
of the next plane wave, giving the cocycle law for `circleMultiplier`. A half-turn exchanges
the models at `R` and `-R`.

See Vilenkin and Klimyk, *Representation of Lie Groups and Special Functions*, vol. 1,
§4.1.2 (1)–(3), p. 166 (their parameter is `i R`), and Miller, *Lie Theory and Special
Functions*, §3-8 (3.56), p. 73. For a prior formalization see B. Braams, *lean-SFVK*,
`SFVK/MotionGroups/Basic/CircleModel.lean`. We use `TauCeti.IsMultiplierCocycle` to
obtain the action laws and to pass to function spaces.
-/

public noncomputable section

open Complex Matrix.SpecialOrthogonalGroup
open scoped Real InnerProductSpace

local notation "𝕋" => AddCircle (2 * π)
local notation "E" => EuclideanSpace ℝ (Fin 2)

namespace TauCeti.MotionGroup


/-- Plane motions act on directions through their rotation component. -/
scoped instance circleMulAction : MulAction (MotionGroup 2) 𝕋 :=
  MulAction.compHom 𝕋 (rotAngleHom.comp SemidirectProduct.rightHom)

/-- The action on directions is addition of the rotation angle. -/
theorem circleMulAction_smul (g : MotionGroup 2) (ψ : 𝕋) :
    g • ψ = ψ + (rotAngleHom g.right).toAdd := by
  rw [add_comm]
  rfl

/-- Pullback by a motion subtracts its angle. -/
theorem circleMulAction_inv_smul (g : MotionGroup 2) (ψ : 𝕋) :
    g⁻¹ • ψ = ψ - (rotAngleHom g.right).toAdd := by
  rw [circleMulAction_smul, SemidirectProduct.inv_right, map_inv, toAdd_inv, sub_eq_add_neg]

scoped instance : ContinuousConstSMul (MotionGroup 2) 𝕋 where
  continuous_const_smul g := by
    simp only [circleMulAction_smul]
    exact continuous_id.add continuous_const

/-- The plane wave of frequency `R` associated with the translation of `g`. -/
def circleMultiplier (R : ℂ) (g : MotionGroup 2) (ψ : 𝕋) : ℂ :=
  exp (I * R * (⟪g.left.toAdd, (circleSphereHomeomorph ψ : E)⟫_ℝ : ℂ))

/-- Evaluation of the plane wave in terms of the translation and the unit direction. -/
theorem circleMultiplier_def (R : ℂ) (g : MotionGroup 2) (ψ : 𝕋) :
    circleMultiplier R g ψ =
      exp (I * R * (⟪g.left.toAdd, (circleSphereHomeomorph ψ : E)⟫_ℝ : ℂ)) := (rfl)

/-- The identity motion has trivial plane wave. -/
@[simp]
theorem circleMultiplier_one (R : ℂ) (ψ : 𝕋) : circleMultiplier R 1 ψ = 1 := by
  simp [circleMultiplier_def]

/-- A pure rotation has trivial plane wave. -/
@[simp]
theorem circleMultiplier_inr (R : ℂ) (k : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (ψ : 𝕋) : circleMultiplier R (SemidirectProduct.inr k) ψ = 1 := by
  simp [circleMultiplier_def]

/-- At zero frequency every plane wave is constant one. -/
@[simp]
theorem circleMultiplier_zero (g : MotionGroup 2) (ψ : 𝕋) : circleMultiplier 0 g ψ = 1 := by
  simp [circleMultiplier_def]

/-- The plane wave is continuous in the direction. -/
@[fun_prop]
theorem continuous_circleMultiplier (R : ℂ) (g : MotionGroup 2) :
    Continuous (circleMultiplier R g) := by
  rw [funext (circleMultiplier_def R g)]
  fun_prop

/-- The translation component of a product gives the plane-wave cocycle law. -/
theorem isMultiplierCocycle_circleMultiplier (R : ℂ) :
    IsMultiplierCocycle (circleMultiplier R) := by
  refine .mk' (circleMultiplier_one R) fun g h ψ ↦ ?_
  have hrot :
      ⟪(g.right : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin h.left.toAdd,
        (circleSphereHomeomorph ψ : E)⟫_ℝ =
      ⟪h.left.toAdd, (circleSphereHomeomorph (g⁻¹ • ψ) : E)⟫_ℝ := by
    rw [circleMulAction_smul, SemidirectProduct.inv_right,
      ← toEuclideanLin_circleSphereHomeomorph, ← Matrix.star_eq_inv,
      Matrix.specialUnitaryGroup.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.inner_toEuclideanLin_eq_inner_conjTranspose, Matrix.conjTranspose_conjTranspose]
  simp only [circleMultiplier_def, mul_left_toAdd, inner_add_left, hrot,
    ofReal_add, mul_add, exp_add]

/-- The action of the plane motion group on complex functions on the circle. -/
def circleAction (R : ℂ) : MotionGroup 2 → (𝕋 → ℂ) → 𝕋 → ℂ :=
  multiplierAction (circleMultiplier R)

/-- The circle action is the multiplier action of the plane wave. -/
theorem circleAction_eq_multiplierAction (R : ℂ) :
    circleAction R = multiplierAction (circleMultiplier R) := (rfl)

/-- A motion multiplies by a plane wave and shifts the argument backwards by its angle. -/
theorem circleAction_apply (R : ℂ) (g : MotionGroup 2) (f : 𝕋 → ℂ) (ψ : 𝕋) :
    circleAction R g f ψ = circleMultiplier R g ψ * f (ψ - (rotAngleHom g.right).toAdd) := by
  rw [circleAction_eq_multiplierAction, multiplierAction_apply, circleMulAction_inv_smul]

/-- The identity motion acts trivially. -/
@[simp]
theorem circleAction_one (R : ℂ) (f : 𝕋 → ℂ) : circleAction R 1 f = f := by
  rw [circleAction_eq_multiplierAction]
  exact (isMultiplierCocycle_circleMultiplier R).multiplierAction_one f

/-- The circle action respects multiplication of plane motions. -/
theorem circleAction_mul (R : ℂ) (g h : MotionGroup 2) (f : 𝕋 → ℂ) :
    circleAction R (g * h) f = circleAction R g (circleAction R h f) := by
  rw [circleAction_eq_multiplierAction]
  exact (isMultiplierCocycle_circleMultiplier R).multiplierAction_mul g h f

/-- A half-turn intertwines the frequencies `R` and `-R`. -/
theorem circleAction_neg (R : ℂ) (g : MotionGroup 2) (f : 𝕋 → ℂ) :
    circleAction (-R) g (fun ψ ↦ f (ψ + (π : 𝕋))) =
      fun ψ ↦ circleAction R g f (ψ + (π : 𝕋)) := by
  funext ψ
  simp only [circleAction_apply, circleMultiplier_def, circleSphereHomeomorph_add_pi,
    inner_neg_right, ofReal_neg, mul_neg, neg_mul, sub_add_eq_add_sub]

/-- The imaginary part of the frequency controls the modulus of the plane wave. -/
theorem norm_circleMultiplier (R : ℂ) (g : MotionGroup 2) (ψ : 𝕋) :
    ‖circleMultiplier R g ψ‖ =
      Real.exp (-R.im * ⟪g.left.toAdd, (circleSphereHomeomorph ψ : E)⟫_ℝ) := by
  simp [circleMultiplier_def, norm_exp, mul_re]

/-- The pointwise modulus of the circle action at complex frequency. -/
theorem norm_circleAction (R : ℂ) (g : MotionGroup 2) (f : 𝕋 → ℂ) (ψ : 𝕋) :
    ‖circleAction R g f ψ‖ =
      Real.exp (-R.im * ⟪g.left.toAdd, (circleSphereHomeomorph ψ : E)⟫_ℝ) *
        ‖f (ψ - (rotAngleHom g.right).toAdd)‖ := by
  rw [circleAction_apply, norm_mul, norm_circleMultiplier]

/-- A uniform bound for the plane wave in terms of the translation length. -/
theorem norm_circleMultiplier_le (R : ℂ) (g : MotionGroup 2) (ψ : 𝕋) :
    ‖circleMultiplier R g ψ‖ ≤ Real.exp (|R.im| * ‖g.left.toAdd‖) := by
  rw [norm_circleMultiplier, Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_neg]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simpa only [norm_eq_of_mem_sphere, mul_one] using
    abs_real_inner_le_norm g.left.toAdd (circleSphereHomeomorph ψ : E)

end TauCeti.MotionGroup
