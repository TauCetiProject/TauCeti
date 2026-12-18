/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.Topology.Algebra.Valued.Integer
import TauCeti.Algebra.CharP.LocalRing

/-!
# Prime residue fields of ultrametric normed fields

In residue characteristic `p`, the canonical map from `ZMod p` is an isomorphism if every
integer is within distance strictly less than one of a natural number.
-/

public section

open IsLocalRing
open scoped NormedField Valued

namespace TauCeti

variable (p : ℕ) (L : Type*) [NormedField L] [IsUltrametricDist L]

/-- The residue field has prime characteristic `p` precisely when `p` has norm below one. -/
theorem charP_residueField_iff_norm_lt_one [hp : Fact p.Prime] :
    CharP 𝓀[L] p ↔ ‖(p : L)‖ < 1 := by
  rw [charP_residueField_iff hp.out, Valued.integer.mem_maximalIdeal_iff]
  simp

variable [CharP 𝓀[L] p]

/-- Identify the residue field with the prime field using natural number representatives. -/
noncomputable def residueFieldEquivOfNatCast
    (h : ∀ x : L, ‖x‖ ≤ 1 → ∃ a : ℕ, ‖x - a‖ < 1) : ZMod p ≃+* 𝓀[L] :=
  RingEquiv.ofBijective (ZMod.castHom (dvd_refl p) 𝓀[L])
    ⟨ZMod.castHom_injective _, fun b ↦ by
      obtain ⟨x, rfl⟩ := residue_surjective b
      obtain ⟨a, ha⟩ := h x (Valued.integer.mem_iff_norm_le_one.mp x.property)
      refine ⟨a, ?_⟩
      rw [map_natCast, ← map_natCast (residue 𝒪[L]), eq_comm,
        Valued.integer.residue_eq_residue_iff_norm_sub_lt_one]
      simpa using ha⟩

variable (h : ∀ x : L, ‖x‖ ≤ 1 → ∃ a : ℕ, ‖x - a‖ < 1)

@[simp]
theorem residueFieldEquivOfNatCast_apply (a : ZMod p) :
    residueFieldEquivOfNatCast p L h a = ZMod.cast a := by
  unfold residueFieldEquivOfNatCast
  exact (RingEquiv.ofBijective_apply _ _ a).trans (ZMod.castHom_apply a)

/-- The inverse sends a residue class to any natural number representing it modulo the
open unit ball, reduced modulo `p`. -/
theorem residueFieldEquivOfNatCast_symm_residue (x : 𝒪[L]) (a : ℕ) (ha : ‖(x : L) - a‖ < 1) :
    (residueFieldEquivOfNatCast p L h).symm (residue 𝒪[L] x) = a := by
  rw [RingEquiv.symm_apply_eq, map_natCast, ← map_natCast (residue 𝒪[L]),
    Valued.integer.residue_eq_residue_iff_norm_sub_lt_one]
  simpa using ha

end TauCeti
