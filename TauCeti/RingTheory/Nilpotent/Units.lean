/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Unipotent units

A unit differs from one by a nilpotent element exactly when its inverse does.
-/

public section

/-- Inversion preserves unipotence in any ring. -/
@[simp] theorem Units.isNilpotent_inv_sub_one_iff {R : Type*} [Ring R] (u : Rˣ) :
    IsNilpotent ((↑u⁻¹ : R) - 1) ↔ IsNilpotent ((u : R) - 1) := by
  have inv (g : Rˣ) (hg : IsNilpotent ((g : R) - 1)) : IsNilpotent ((↑g⁻¹ : R) - 1) := by
    have hc : Commute (↑g⁻¹ : R) ((g : R) - 1) :=
      (Commute.units_val (Commute.refl g).inv_left).sub_right (Commute.one_right _)
    rw [show (↑g⁻¹ : R) - 1 = -((↑g⁻¹ : R) * ((g : R) - 1)) by simp [mul_sub]]
    exact (hc.isNilpotent_mul_left hg).neg
  exact ⟨fun h ↦ inv_inv u ▸ inv u⁻¹ h, inv u⟩
