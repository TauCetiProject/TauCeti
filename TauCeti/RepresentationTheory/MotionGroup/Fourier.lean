/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.MotionGroup
public import TauCeti.RepresentationTheory.MotionGroup.CircleModel

/-!
# The Fourier picture of the quasi-regular representation of the plane motion group

The plane motion group acts on functions on `ℝ²` by `f ↦ f ∘ g⁻¹`. Restricting the Fourier
transform to the circle `|ξ| = |ρ|` of frequencies, parametrized as `ρ e(ψ)` with
`e = circleSphereHomeomorph`, turns this action into the circle model at frequency `-2πρ`:
`𝓕 (f ∘ g⁻¹) (ρ e(ψ)) = T_{-2πρ}(g) (ψ' ↦ 𝓕 f (ρ e(ψ'))) (ψ)`, for every `ρ : ℝ` and every
`f : ℝ² → ℂ` (for a non-integrable `f` both sides are `0`). The sign of the frequency comes
from Mathlib's Fourier kernel `e^{-2πi⟪x, ξ⟫}`.

## Main results

* `TauCeti.MotionGroup.fourier_comp_motionApply_circle`: the identity above.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §4.4.1 (1)–(7), pp. 193–195.
* B. Braams, `lean-SFVK`, file `SFVK/MotionGroups/Hankel.lean` (`fourier_comp_motionApply_circle`),
  <https://github.com/bjbraams/lean-SFVK>: the proof is adapted from there.
-/

public section

noncomputable section

open Complex Real Matrix.SpecialOrthogonalGroup
open scoped FourierTransform RealInnerProductSpace

local notation "𝕋" => AddCircle (2 * π)
local notation "E" => EuclideanSpace ℝ (Fin 2)

namespace TauCeti.MotionGroup

/-- **On the circle `|ξ| = |ρ|` the quasi-regular representation is the circle model at
frequency `-2πρ`.** For a plane motion `g`, the Fourier transform of `x ↦ f (g⁻¹ x)` at
`ρ e(ψ)` is the circle action `T_{-2πρ}(g)` applied to `ψ' ↦ 𝓕 f (ρ e(ψ'))`, at `ψ`. -/
theorem fourier_comp_motionApply_circle (g : MotionGroup 2) (f : E → ℂ) (ρ : ℝ) (ψ : 𝕋) :
    𝓕 (fun x => f (motionApply g⁻¹ x)) (ρ • (circleSphereHomeomorph ψ : E)) =
      circleAction (-(2 * π * ρ) : ℂ) g
        (fun ψ' => 𝓕 f (ρ • (circleSphereHomeomorph ψ' : E))) ψ := by
  -- The inverse rotation moves the direction `e(ψ)` back by the angle of `g`.
  have hrot : (↑(g.right⁻¹) : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
      (circleSphereHomeomorph ψ) =
        (circleSphereHomeomorph (ψ - (rotAngleHom g.right).toAdd) : E) := by
    rw [toEuclideanLin_circleSphereHomeomorph, map_inv, toAdd_inv, sub_eq_add_neg]
  rw [fourier_comp_motionApply, circleAction_apply, circleMultiplier_def, map_smul, hrot,
    real_inner_smul_right, smul_eq_mul]
  -- The two sides differ only in the arrangement of the exponent.
  push_cast
  congr 2
  ring

end TauCeti.MotionGroup
