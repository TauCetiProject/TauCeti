/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Corner
import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Transport
import TauCeti.RingTheory.TwoSidedIdeal.SuccessiveQuotients

/-!
# Heredity chains in the opposite ring

Taking opposites preserves the inclusion order of two-sided ideals. The canonical
isomorphism from the opposite of a quotient to the quotient of the opposite identifies
the two descriptions of each layer. Over a semilocal ring every quotient is semilocal,
so `isLeftHeredity_op_iff` applies at each step of the same chain.
-/

public section

namespace TwoSidedIdeal

variable {A : Type*} [Ring A] [TauCeti.IsSemilocalRing A] {I J : TwoSidedIdeal A}

/-- A heredity step remains a heredity step in the opposite ring, and conversely. -/
@[simp]
theorem isHeredityStep_op_iff : IsHeredityStep I.op J.op ↔ IsHeredityStep I J := by
  have : TauCeti.IsSemilocalRing (A ⧸ I) :=
    (Quotient.mkRingHom I).isSemilocalRing_of_surjective (by
      rw [Quotient.coe_mkRingHom]
      exact Quotient.mk_surjective I)
  rw [isHeredityStep_iff, isHeredityStep_iff, ← Quotient.map_opEquiv_op_map_mk,
    isLeftHeredity_map_equiv_iff, isLeftHeredity_op_iff]
  exact and_congr_left' opOrderIso.lt_iff_lt

/-- Taking opposites gives exactly the heredity chains with opposite endpoints. -/
@[simp]
theorem isHeredityChain_op_iff {l : List (TwoSidedIdeal A)} :
    IsHeredityChain I.op J.op (l.map op) ↔ IsHeredityChain I J l := by
  induction l generalizing I with
  | nil => simp only [List.map_nil, isHeredityChain_nil_iff, op_inj]
  | cons K l ih =>
    rw [List.map_cons, isHeredityChain_cons_iff, isHeredityChain_cons_iff,
      isHeredityStep_op_iff, ih]

/-- Existence of a full heredity chain is invariant under passage to the opposite ring. -/
@[simp]
theorem hasHeredityChain_mulOpposite_iff : HasHeredityChain Aᵐᵒᵖ ↔ HasHeredityChain A := by
  rw [hasHeredityChain_iff, hasHeredityChain_iff]
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l.map unop, isHeredityChain_op_iff.mp ?_⟩
    simpa [Function.comp_def] using hl
  · rintro ⟨l, hl⟩
    exact ⟨l.map op, by simpa only [op_bot, op_top] using isHeredityChain_op_iff.mpr hl⟩

end TwoSidedIdeal
