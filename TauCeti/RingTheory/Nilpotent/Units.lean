/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Ring.Action.ConjAct

/-!
# Unipotent units

A unit differs from one by a nilpotent element exactly when its inverse does, and exactly when each
of its conjugates does.
-/

public section

/-- Inversion preserves unipotence in any ring. -/
@[simp] theorem Units.isNilpotent_inv_sub_one_iff {R : Type*} [Ring R] (u : Rˣ) :
    IsNilpotent ((↑u⁻¹ : R) - 1) ↔ IsNilpotent ((u : R) - 1) := by
  have inv (g : Rˣ) (hg : IsNilpotent ((g : R) - 1)) : IsNilpotent ((↑g⁻¹ : R) - 1) := by
    have hc : Commute (↑g⁻¹ : R) ((g : R) - 1) :=
      (Commute.units_val (Commute.refl g).inv_left).sub_right (Commute.one_right _)
    simpa [mul_sub] using (hc.isNilpotent_mul_left hg).neg
  exact ⟨fun h ↦ inv_inv u ▸ inv u⁻¹ h, inv u⟩

/-- The conjugate of a ring element by a unit is unipotent if and only if the element is
unipotent. -/
@[simp]
theorem Units.isNilpotent_conj_sub_one_iff {R : Type*} [Ring R] (v : Rˣ) (w : R) :
    IsNilpotent ((v : R) * w * (v⁻¹ : Rˣ) - 1) ↔ IsNilpotent (w - 1) := by
  let conj : R →+* R := MulSemiringAction.toRingHom (ConjAct Rˣ) R (ConjAct.toConjAct v)
  have conj_apply (a : R) : conj a = v * a * (v⁻¹ : Rˣ) := ConjAct.units_smul_def _ a
  have hinj : Function.Injective conj := MulAction.injective (ConjAct.toConjAct v)
  have h : conj (w - 1) = v * w * (v⁻¹ : Rˣ) - 1 := by rw [map_sub, map_one, conj_apply]
  rw [← h, IsNilpotent.map_iff hinj]
