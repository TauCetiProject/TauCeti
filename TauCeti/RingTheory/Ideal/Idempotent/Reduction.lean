/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Ideal.Operations

/-!
# Comparing idempotent ideals in quotients

An idempotent layer `L = J / I` of a strict inclusion stays nonzero after
reduction modulo `K` if `L (image of K) L = 0`. For nilpotent `K`, reduction reflects containment
of an idempotent left ideal in a two-sided ideal.
-/

public section

namespace Ideal

variable {A : Type*}

/-- An idempotent left ideal `I` contained in `K` vanishes if `I K I = 0`. -/
theorem eq_bot_of_mul_self_eq_of_mul_mul_eq_bot_of_le [Semiring A] {I K : Ideal A}
    (hi : I * I = I) (hk : I * K * I = ⊥) (h : I ≤ K) : I = ⊥ := by
  apply bot_unique
  calc
    I = I * I * I := by rw [hi, hi]
    _ ≤ I * K * I := Ideal.mul_mono_left (Ideal.mul_mono_right h)
    _ = ⊥ := hk

/-- A strict inclusion survives reduction modulo `K` if the layer `J / I` is
idempotent and annihilates the image of `K` between two copies of itself. -/
theorem map_quotientMk_lt_of_mul_self_eq_of_mul_mul_eq_bot [Ring A]
    {I J K : Ideal A} [I.IsTwoSided] [K.IsTwoSided] (h : I < J)
    (hi : J.map (Quotient.mk I) * J.map (Quotient.mk I) = J.map (Quotient.mk I))
    (hk : J.map (Quotient.mk I) * K.map (Quotient.mk I) * J.map (Quotient.mk I) = ⊥) :
    I.map (Quotient.mk K) < J.map (Quotient.mk K) := by
  refine lt_of_le_not_ge (map_mono h.le) fun hle ↦ h.not_ge ?_
  rw [← mk_ker (I := I), ← map_eq_bot_iff_le_ker]
  apply eq_bot_of_mul_self_eq_of_mul_mul_eq_bot_of_le hi hk
  rw [map_le_iff_le_comap, comap_map_quotientMk] at hle ⊢
  rwa [sup_comm]

/-- An idempotent left ideal contained in the sum of a two-sided ideal and a
nilpotent left ideal is already contained in the two-sided ideal. -/
theorem le_of_mul_self_eq_of_le_sup [Semiring A] {I J K : Ideal A} [J.IsTwoSided]
    (hi : I * I = I) (hk : IsNilpotent K) (h : I ≤ J ⊔ K) : I ≤ J := by
  have aux (n : ℕ) : I ≤ (J ⊔ K) ^ n := by
    induction n with
    | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
    | succ n ih =>
      rw [Submodule.pow_succ]
      exact hi.ge.trans (Ideal.mul_mono ih h)
  obtain ⟨n, hn⟩ := hk
  simpa only [hn, Ideal.zero_eq_bot, sup_bot_eq] using
    (aux n).trans (Ideal.sup_pow_le_sup_pow_right J K n)

/-- Reduction modulo a nilpotent ideal reflects inclusion of an idempotent
left ideal in any two-sided ideal. -/
theorem map_quotientMk_le_map_quotientMk_iff_of_mul_self_eq [Ring A]
    {I J K : Ideal A} [J.IsTwoSided] [K.IsTwoSided]
    (hi : I * I = I) (hk : IsNilpotent K) :
    I.map (Quotient.mk K) ≤ J.map (Quotient.mk K) ↔ I ≤ J := by
  rw [map_le_iff_le_comap, comap_map_quotientMk, sup_comm]
  exact ⟨le_of_mul_self_eq_of_le_sup hi hk, fun h ↦ h.trans le_sup_left⟩

end Ideal
