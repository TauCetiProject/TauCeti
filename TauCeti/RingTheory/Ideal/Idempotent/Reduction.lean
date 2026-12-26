/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Comparing idempotent ideals modulo a nilpotent ideal

Only the ideal on the smaller side of the proposed inclusion needs to be idempotent.
-/

public section

namespace Ideal

variable {A : Type*}

/-- An idempotent left ideal contained in the sum of a two-sided ideal and a
nilpotent left ideal is already contained in the two-sided ideal. -/
theorem le_of_le_sup_of_mul_self_eq [Semiring A] {I J K : Ideal A} [J.IsTwoSided]
    (hi : I * I = I) (hk : IsNilpotent K) (h : I ≤ J ⊔ K) : I ≤ J := by
  have aux (n : ℕ) : I ≤ J ⊔ K ^ n := by
    induction n with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top, sup_top_eq]; exact le_top
    | succ n ih =>
      rw [← hi, Submodule.pow_succ]
      refine (Ideal.mul_mono ih h).trans ?_
      rw [Ideal.mul_sup, Ideal.sup_mul _ _ K]
      exact sup_le (Ideal.mul_le_right.trans le_sup_left)
        (sup_le_sup Ideal.mul_le_left le_rfl)
  obtain ⟨n, hn⟩ := hk
  simpa only [show K ^ n = ⊥ from hn, sup_bot_eq] using aux n

/-- Reduction modulo a nilpotent ideal reflects inclusion of an idempotent
left ideal in any two-sided ideal. -/
theorem map_quotientMk_le_map_quotientMk_iff_of_mul_self_eq [Ring A]
    {I J K : Ideal A} [J.IsTwoSided] [K.IsTwoSided]
    (hi : I * I = I) (hk : IsNilpotent K) :
    I.map (Quotient.mk K) ≤ J.map (Quotient.mk K) ↔ I ≤ J := by
  rw [map_le_iff_le_comap, comap_map_quotientMk, sup_comm]
  exact ⟨le_of_le_sup_of_mul_self_eq hi hk, fun h ↦ h.trans le_sup_left⟩

end Ideal
