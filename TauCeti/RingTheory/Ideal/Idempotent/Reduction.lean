/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.Jacobson.TNilpotent

/-!
# Comparing idempotent ideals in quotients

An idempotent layer `L = J / I` of a strict inclusion stays nonzero after
reduction modulo `K` if `L (image of K) L = 0`. For left T-nilpotent `K`, reduction
reflects containment of an idempotent left ideal in a two-sided ideal.
-/

public section

variable {A : Type*}

namespace Ideal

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

end Ideal

namespace TauCeti.IsLeftTNilpotent

/-- If `K` is left T-nilpotent and `J` is two-sided, every idempotent left ideal
contained in `J ⊔ K` is contained in `J`. -/
theorem le_of_mul_self_eq_of_le_sup [Semiring A] {I J K : Ideal A} [J.IsTwoSided]
    (hk : IsLeftTNilpotent (K : Set A)) (hi : I * I = I) (h : I ≤ J ⊔ K) : I ≤ J := by
  let M := I ⊔ J
  have hJ : J ≤ M := le_sup_right
  -- The submodule K • M is superfluous in M, so it suffices to show K * M ⊔ J = M.
  refine (le_sup_left : I ≤ M).trans (Submodule.comap_subtype_eq_top.mp ?_)
  refine hk.isSuperfluous_smul_top.eq_top_of_sup_eq_top ?_
  apply Submodule.map_injective_of_injective M.subtype_injective
  rw [Submodule.map_sup, Submodule.map_smul'', Submodule.map_subtype_top,
    Ideal.smul_eq_mul, Submodule.map_comap_subtype, inf_eq_right.mpr hJ]
  refine le_antisymm (sup_le Ideal.mul_le_right hJ) (sup_le ?_ le_sup_right)
  calc
    I = I * I := hi.symm
    _ ≤ (J ⊔ K) * M := Ideal.mul_mono h le_sup_left
    _ = J * M ⊔ K * M := Ideal.sup_mul _ _ _
    _ ≤ K * M ⊔ J := sup_le (Ideal.mul_le_left.trans le_sup_right) le_sup_left

/-- Reduction modulo a left T-nilpotent ideal reflects inclusion of an idempotent
left ideal in any two-sided ideal. -/
theorem map_quotientMk_le_map_quotientMk_iff_of_mul_self_eq [Ring A]
    {I J K : Ideal A} [J.IsTwoSided] [K.IsTwoSided]
    (hk : IsLeftTNilpotent (K : Set A)) (hi : I * I = I) :
    I.map (Ideal.Quotient.mk K) ≤ J.map (Ideal.Quotient.mk K) ↔ I ≤ J := by
  rw [Ideal.map_le_iff_le_comap, Ideal.comap_map_quotientMk, sup_comm]
  exact ⟨hk.le_of_mul_self_eq_of_le_sup hi, fun h ↦ h.trans le_sup_left⟩

end TauCeti.IsLeftTNilpotent
