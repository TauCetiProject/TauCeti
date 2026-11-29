/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Homeomorphism between `(0, 1)` and `ℝ`

Composing the affine order isomorphism `t ↦ π(t - 1/2)` from `(0, 1)` onto `(-π/2, π/2)` with
Mathlib's `Real.tanOrderIso` yields an orientation-preserving homeomorphism `(0, 1) ≃ₜ ℝ`.

## Main definitions

* `TauCeti.iooZeroOneOrderIsoPiHalf`: orientation-preserving order isomorphism
  `Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)` given by `t ↦ π(t - 1/2)`.
* `TauCeti.iooZeroOneHomeomorphReal`: orientation-preserving homeomorphism
  `Set.Ioo (0 : ℝ) 1 ≃ₜ ℝ` given by `t ↦ tan(π(t - 1/2))`.
-/

public section

open Set

namespace TauCeti

/-- Restriction of `affineHomeomorph Real.pi (-(Real.pi / 2)) Real.pi_ne_zero` to `(0, 1)`. -/
private noncomputable def iooZeroOneHomeomorphPiHalf :
    Ioo (0 : ℝ) 1 ≃ₜ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  (Homeomorph.image (affineHomeomorph Real.pi (-(Real.pi / 2)) Real.pi_ne_zero)
    (Ioo (0 : ℝ) 1)).trans <| Homeomorph.setCongr <| by
      rw [affineHomeomorph_image_Ioo (h := Real.pi_pos)]
      congr 1 <;> ring

/-- Orientation-preserving order isomorphism `(0, 1) ≃o (-π/2, π/2)` given by `t ↦ π(t - 1/2)`. -/
noncomputable def iooZeroOneOrderIsoPiHalf :
    Ioo (0 : ℝ) 1 ≃o Ioo (-(Real.pi / 2)) (Real.pi / 2) where
  toEquiv := iooZeroOneHomeomorphPiHalf.toEquiv
  map_rel_iff' {x y} := by
    change affineHomeomorph Real.pi (-(Real.pi / 2)) Real.pi_ne_zero (x : ℝ) ≤
        affineHomeomorph Real.pi (-(Real.pi / 2)) Real.pi_ne_zero (y : ℝ) ↔
      (x : ℝ) ≤ (y : ℝ)
    simp [Real.pi_pos]

@[simp] theorem coe_iooZeroOneOrderIsoPiHalf (x : Ioo (0 : ℝ) 1) :
    (iooZeroOneOrderIsoPiHalf x : ℝ) = Real.pi * ((x : ℝ) - 2⁻¹) := by
  change (affineHomeomorph Real.pi (-(Real.pi / 2)) Real.pi_ne_zero (x : ℝ)) = _
  simp; ring

@[simp] theorem coe_iooZeroOneOrderIsoPiHalf_symm (y : Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (iooZeroOneOrderIsoPiHalf.symm y : ℝ) = (y : ℝ) / Real.pi + 2⁻¹ := by
  change (affineHomeomorph Real.pi (-(Real.pi / 2)) Real.pi_ne_zero).symm (y : ℝ) = _
  simp [affineHomeomorph_symm_apply]
  field_simp [Real.pi_ne_zero]

/-- Orientation-preserving homeomorphism `(0, 1) ≃ₜ ℝ` given by `t ↦ tan(π(t - 1/2))`. -/
noncomputable def iooZeroOneHomeomorphReal : Ioo (0 : ℝ) 1 ≃ₜ ℝ :=
  (iooZeroOneOrderIsoPiHalf.trans Real.tanOrderIso).toHomeomorph

@[simp] theorem iooZeroOneHomeomorphReal_apply (x : Ioo (0 : ℝ) 1) :
    iooZeroOneHomeomorphReal x = Real.tan (Real.pi * ((x : ℝ) - 2⁻¹)) := by
  rw [iooZeroOneHomeomorphReal]
  change Real.tan (iooZeroOneOrderIsoPiHalf x : ℝ) = _
  simp

@[simp] theorem coe_iooZeroOneHomeomorphReal_symm (y : ℝ) :
    (iooZeroOneHomeomorphReal.symm y : ℝ) = Real.arctan y / Real.pi + 2⁻¹ := by
  rw [iooZeroOneHomeomorphReal]
  change (iooZeroOneOrderIsoPiHalf.symm (Real.tanOrderIso.symm y) : ℝ) = _
  rw [coe_iooZeroOneOrderIsoPiHalf_symm]
  rfl

end TauCeti
