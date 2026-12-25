/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Corner

/-!
# Heredity chains in the opposite ring

Taking opposites preserves the inclusion order of two-sided ideals. The canonical
isomorphism from the opposite of a quotient to the quotient of the opposite identifies
the two descriptions of each layer. When the first quotient is semilocal, all subsequent
quotients are semilocal, so `isLeftHeredity_op_iff` applies at each step of the same chain.
-/

public section

namespace TwoSidedIdeal

open TauCeti

variable {A : Type*} [Ring A] {I J : TwoSidedIdeal A}

section Semilocal

variable [IsSemilocalRing (A ⧸ I)]

/-- A heredity step remains a heredity step in the opposite ring, and conversely. -/
@[simp]
theorem isHeredityStep_op_iff : IsHeredityStep I.op J.op ↔ IsHeredityStep I J := by
  rw [isHeredityStep_iff, isHeredityStep_iff, ← Quotient.map_opEquiv_op_map_mk,
    RingEquiv.isLeftHeredity_map_equiv_iff, isLeftHeredity_op_iff]
  exact and_congr_left' opOrderIso.lt_iff_lt

end Semilocal

variable [IsSemilocalRing A]

/-- Existence of a full heredity chain is invariant under passage to the opposite ring. -/
@[simp]
theorem _root_.TauCeti.hasHeredityChain_mulOpposite_iff :
    HasHeredityChain Aᵐᵒᵖ ↔ HasHeredityChain A := by
  have : IsSemilocalRing (A ⧸ (⊥ : TwoSidedIdeal A)) :=
    (Quotient.quotientBotEquiv A).symm.isSemilocalRing
  have hop (U V : TwoSidedIdeal A) : IsHeredityStep U.op V.op ↔ IsHeredityStep U V := by
    have := Quotient.isSemilocalRing_of_le (bot_le : ⊥ ≤ U)
    exact isHeredityStep_op_iff
  rw [hasHeredityChain_iff, hasHeredityChain_iff]
  constructor
  · rintro ⟨s, hs, ht⟩
    refine ⟨s.map ⟨unop, fun h ↦ (hop _ _).mp ?_⟩, ?_, ?_⟩
    · rw [op_unop, op_unop]
      exact h
    · rw [RelSeries.head_map, hs]
      exact unop_bot
    · rw [RelSeries.last_map, ht]
      exact unop_top
  · rintro ⟨s, hs, ht⟩
    refine ⟨s.map ⟨op, fun h ↦ (hop _ _).mpr h⟩, ?_, ?_⟩
    · rw [RelSeries.head_map, hs]
      exact op_bot
    · rw [RelSeries.last_map, ht]
      exact op_top

end TwoSidedIdeal
