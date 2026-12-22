/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Fourier.Laplace
public import TauCeti.GroupTheory.SpecificGroups.HyperbolicMotionGroup
public import TauCeti.RepresentationTheory.Multiplier.Basic

/-!
# The hyperbola model of `ISO(1,1)`

For a complex parameter `R` the pseudo-Euclidean motion group `TauCeti.ISO11` acts on functions of
`θ ∈ ℝ`, the parameter of the branch `x = (cosh θ, sinh θ)` of the hyperbola `x₁² - x₂² = 1`, by

`(T_R(g) Φ)(θ) = e^{-R (a₁ cosh θ - a₂ sinh θ)} Φ(θ - s)`, `g = (a, s)`.

The exponent is `-R [a, x]` for the form `[p, q] = p₁ q₁ - p₂ q₂`, which boosts preserve; this is
the cocycle law of the multiplier. Under the two-sided Laplace transform
`F(λ) = ∫ Φ(θ) e^{λθ} dθ` the boost `(0, s)` acts as multiplication by `e^{λs}`.

## Main definitions

* `TauCeti.ISO11.hyperbolaMultiplier R g θ`: the factor `e^{-R (a₁ cosh θ - a₂ sinh θ)}`.
* `TauCeti.ISO11.hyperbolaAction R g Φ`: the operators `T_R(g)` on functions `ℝ → ℂ`.

## Main results

* `TauCeti.ISO11.isMultiplierCocycle_hyperbolaMultiplier`: the cocycle law.
* `TauCeti.ISO11.hyperbolaAction_one`, `TauCeti.ISO11.hyperbolaAction_mul`: the representation law.
* `TauCeti.ISO11.norm_hyperbolaMultiplier`: the modulus of the multiplier, which depends only on
  the real part of `R`.
* `TauCeti.ISO11.fourierLaplace_hyperbolaAction_boost`: boosts act diagonally after the two-sided
  Laplace transform.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §4.2.3 (1)–(3), pp. 173–174, and §4.2.4 (1) and (3), p. 175.
* A. U. Klimyk and N. Ja. Vilenkin, *Representations of Lie Groups and Special Functions*, in
  A. A. Kirillov (ed.), *Representation Theory and Noncommutative Harmonic Analysis II*,
  Encyclopaedia of Mathematical Sciences 59, Springer, 1995, Part II, Ch. 1, §2.9, pp. 166–167.

The formula of the action is that of B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), `SFVK/MotionGroups/Basic/Hyperbola.lean`. As for the
circle model of the plane motion group, the action is built here from
`TauCeti.IsMultiplierCocycle`.
-/

public section

noncomputable section

open Complex MeasureTheory

namespace TauCeti.ISO11

/-- Motions act on the parameter of the hyperbola through their rapidity. -/
scoped instance hyperbolaMulAction : MulAction ISO11 ℝ := MulAction.compHom ℝ rapidityHom

/-- A motion adds its rapidity to the parameter of the hyperbola. -/
theorem hyperbolaMulAction_smul (g : ISO11) (θ : ℝ) : g • θ = θ + g.s := by
  rw [MulAction.compHom_smul_def, rapidityHom_apply, ofAdd_smul, vadd_eq_add, add_comm]

scoped instance : ContinuousSMul ISO11 ℝ where
  continuous_smul := by
    simp only [hyperbolaMulAction_smul]
    exact continuous_snd.add (continuous_s.comp continuous_fst)

/-- The inverse of a motion subtracts its rapidity from the parameter of the hyperbola. -/
theorem hyperbolaMulAction_inv_smul (g : ISO11) (θ : ℝ) : g⁻¹ • θ = θ - g.s := by
  rw [hyperbolaMulAction_smul, inv_s, sub_eq_add_neg]

/-- The multiplier `e^{-R (a₁ cosh θ - a₂ sinh θ)}` of the hyperbola model. -/
def hyperbolaMultiplier (R : ℂ) (g : ISO11) (θ : ℝ) : ℂ :=
  cexp (-R * (g.a.1 * Real.cosh θ - g.a.2 * Real.sinh θ : ℝ))

/-- The multiplier of the hyperbola model in terms of the translation. -/
theorem hyperbolaMultiplier_def (R : ℂ) (g : ISO11) (θ : ℝ) :
    hyperbolaMultiplier R g θ = cexp (-R * (g.a.1 * Real.cosh θ - g.a.2 * Real.sinh θ : ℝ)) :=
  (rfl)

/-- A pure boost has trivial multiplier. -/
@[simp]
theorem hyperbolaMultiplier_boost (R : ℂ) (s θ : ℝ) : hyperbolaMultiplier R ⟨0, s⟩ θ = 1 := by
  simp [hyperbolaMultiplier_def]

/-- The identity has trivial multiplier. -/
@[simp]
theorem hyperbolaMultiplier_one (R : ℂ) (θ : ℝ) : hyperbolaMultiplier R 1 θ = 1 := by
  simp [hyperbolaMultiplier_def]

/-- For `R = 0` every multiplier is trivial. -/
@[simp]
theorem hyperbolaMultiplier_zero (g : ISO11) (θ : ℝ) : hyperbolaMultiplier 0 g θ = 1 := by
  simp [hyperbolaMultiplier_def]

/-- The multiplier is continuous in the motion and the parameter of the hyperbola together. -/
theorem continuous_uncurry_hyperbolaMultiplier (R : ℂ) :
    Continuous (Function.uncurry (hyperbolaMultiplier R)) := by
  simp only [Function.uncurry_def, hyperbolaMultiplier_def]
  fun_prop

/-- The multiplier of a motion is continuous in the parameter of the hyperbola. -/
@[fun_prop]
theorem continuous_hyperbolaMultiplier (R : ℂ) (g : ISO11) : Continuous (hyperbolaMultiplier R g) :=
  (continuous_uncurry_hyperbolaMultiplier R).uncurry_left g

/-- The modulus of the multiplier is `e^{-Re R (a₁ cosh θ - a₂ sinh θ)}`. -/
theorem norm_hyperbolaMultiplier (R : ℂ) (g : ISO11) (θ : ℝ) :
    ‖hyperbolaMultiplier R g θ‖ =
      Real.exp (-R.re * (g.a.1 * Real.cosh θ - g.a.2 * Real.sinh θ)) := by
  rw [hyperbolaMultiplier_def, norm_exp, re_mul_ofReal, neg_re]

/-- For purely imaginary `R` the multiplier has modulus one. -/
theorem norm_hyperbolaMultiplier_of_re_eq_zero {R : ℂ} (hR : R.re = 0) (g : ISO11) (θ : ℝ) :
    ‖hyperbolaMultiplier R g θ‖ = 1 := by
  rw [norm_hyperbolaMultiplier, hR, neg_zero, zero_mul, Real.exp_zero]

/-- The multiplier of the hyperbola model is a multiplier cocycle for the action of motions on the
parameter of the hyperbola. -/
theorem isMultiplierCocycle_hyperbolaMultiplier (R : ℂ) :
    IsMultiplierCocycle (hyperbolaMultiplier R) := by
  refine .mk' (hyperbolaMultiplier_one R) fun g h θ ↦ ?_
  -- The boost of rapidity `g.s` preserves the form and moves the point `θ - g.s` to `θ`.
  have hform := lorentzBoost_fst_mul_fst_sub_snd_mul_snd g.s h.a
    (Real.cosh (θ - g.s), Real.sinh (θ - g.s))
  rw [lorentzBoost_cosh_sinh, sub_add_cancel] at hform
  have hadd : (g * h).a.1 * Real.cosh θ - (g * h).a.2 * Real.sinh θ =
      (g.a.1 * Real.cosh θ - g.a.2 * Real.sinh θ) +
        (h.a.1 * Real.cosh (θ - g.s) - h.a.2 * Real.sinh (θ - g.s)) := by
    rw [mul_a, Prod.fst_add, Prod.snd_add]
    linear_combination hform
  simp only [hyperbolaMulAction_inv_smul, hyperbolaMultiplier_def, hadd, ofReal_add, mul_add,
    exp_add]

/-- The hyperbola model `(T_R(g) Φ)(θ) = e^{-R (a₁ cosh θ - a₂ sinh θ)} Φ(θ - s)`, for
`g = (a, s)`. -/
def hyperbolaAction (R : ℂ) : ISO11 → (ℝ → ℂ) → ℝ → ℂ :=
  multiplierAction (hyperbolaMultiplier R)

/-- The hyperbola model is the multiplier action of `hyperbolaMultiplier`. -/
theorem hyperbolaAction_eq_multiplierAction (R : ℂ) :
    hyperbolaAction R = multiplierAction (hyperbolaMultiplier R) := (rfl)

/-- A motion multiplies by the multiplier and shifts the argument back by the rapidity. -/
theorem hyperbolaAction_apply (R : ℂ) (g : ISO11) (Φ : ℝ → ℂ) (θ : ℝ) :
    hyperbolaAction R g Φ θ = hyperbolaMultiplier R g θ * Φ (θ - g.s) := by
  rw [hyperbolaAction_eq_multiplierAction, multiplierAction_apply, hyperbolaMulAction_inv_smul]

/-- A pure boost acts by a shift of the argument. -/
@[simp]
theorem hyperbolaAction_boost (R : ℂ) (s : ℝ) (Φ : ℝ → ℂ) (θ : ℝ) :
    hyperbolaAction R ⟨0, s⟩ Φ θ = Φ (θ - s) := by
  rw [hyperbolaAction_apply, hyperbolaMultiplier_boost, one_mul]

/-- The identity acts trivially in the hyperbola model. -/
@[simp]
theorem hyperbolaAction_one (R : ℂ) (Φ : ℝ → ℂ) : hyperbolaAction R 1 Φ = Φ := by
  rw [hyperbolaAction_eq_multiplierAction]
  exact (isMultiplierCocycle_hyperbolaMultiplier R).multiplierAction_one Φ

/-- **Representation law of the hyperbola model**: `T_R(g h) = T_R(g) T_R(h)`. -/
theorem hyperbolaAction_mul (R : ℂ) (g h : ISO11) (Φ : ℝ → ℂ) :
    hyperbolaAction R (g * h) Φ = hyperbolaAction R g (hyperbolaAction R h Φ) := by
  rw [hyperbolaAction_eq_multiplierAction]
  exact (isMultiplierCocycle_hyperbolaMultiplier R).multiplierAction_mul g h Φ

/-- **Boosts act diagonally** in the Laplace realization: the two-sided Laplace transform turns the
boost `(0, s)` into multiplication by `e^{λs}`. No integrability is needed: both sides are `0` if
`Φ(θ) e^{λθ}` is not integrable. -/
theorem fourierLaplace_hyperbolaAction_boost (R : ℂ) (s : ℝ) (Φ : ℝ → ℂ) (lam : ℂ) :
    fourierLaplace (hyperbolaAction R ⟨0, s⟩ Φ) lam = cexp (lam * s) * fourierLaplace Φ lam := by
  rw [funext (hyperbolaAction_boost R s Φ), fourierLaplace_comp_sub_right]

end TauCeti.ISO11
