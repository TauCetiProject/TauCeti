/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Corner
import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Transport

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

/-- Taking opposites gives exactly the heredity chains with opposite endpoints. -/
@[simp]
theorem isHeredityChain_op_iff {l : List (TwoSidedIdeal A)} :
    IsHeredityChain I.op J.op (l.map op) ↔ IsHeredityChain I J l := by
  refine isHeredityChain_map_iff (B := Aᵐᵒᵖ) op op_injective ?_
  intro U V hu
  have : IsSemilocalRing (A ⧸ I.asIdeal) := ‹IsSemilocalRing (A ⧸ I)›
  have hle := asIdeal_le_asIdeal.mpr hu
  have : IsSemilocalRing (A ⧸ U) :=
    (Ideal.Quotient.factor hle).isSemilocalRing_of_surjective (Ideal.Quotient.factor_surjective hle)
  exact isHeredityStep_op_iff

end Semilocal

variable [IsSemilocalRing A]

/-- Existence of a full heredity chain is invariant under passage to the opposite ring. -/
@[simp]
theorem _root_.TauCeti.hasHeredityChain_mulOpposite_iff :
    HasHeredityChain Aᵐᵒᵖ ↔ HasHeredityChain A := by
  have : IsSemilocalRing (A ⧸ (⊥ : TwoSidedIdeal A)) :=
    (Quotient.quotientBotEquiv A).symm.isSemilocalRing
  rw [hasHeredityChain_iff, hasHeredityChain_iff]
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l.map unop, isHeredityChain_op_iff.mp ?_⟩
    simpa [Function.comp_def] using hl
  · rintro ⟨l, hl⟩
    exact ⟨l.map op, by simpa only [op_bot, op_top] using isHeredityChain_op_iff.mpr hl⟩

end TwoSidedIdeal
