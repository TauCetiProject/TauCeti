/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.PValuation.Basic
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The p-valuation of the p-adic numbers

Mathlib's multiplicative p-adic valuation is a p-valuation of p-rank one. The
quotient calculation uses Mathlib's identification of the residue field of `ℤ_[p]`
with `ZMod p`. We use the existing valuation subring, identifying its underlying
ring with the p-adic integers for this calculation.
-/

public section

namespace TauCeti

namespace Padic

/-- The valuation subring of the multiplicative p-adic valuation is the ring of p-adic integers. -/
theorem mulValuation_toSubring_eq_padicInt (p : ℕ) [Fact p.Prime] :
    (Padic.mulValuation (p := p)).valuationSubring.toSubring = PadicInt.subring p := by
  ext x
  rw [ValuationSubring.mem_toSubring, Valuation.mem_valuationSubring_iff,
    PadicInt.mem_subring_iff]
  calc
    Padic.mulValuation x ≤ 1 ↔ ¬ Padic.mulValuation (1 : ℚ_[p]) < Padic.mulValuation x := by
      rw [map_one, not_lt]
    _ ↔ ¬ ‖(1 : ℚ_[p])‖ < ‖x‖ := (not_congr Padic.norm_lt_norm_iff_mulValuation_lt).symm
    _ ↔ ‖x‖ ≤ 1 := by rw [norm_one, not_lt]

end Padic

/-- The multiplicative p-adic valuation on `ℚ_[p]` has p-rank one. -/
theorem isPValuation_padic (p : ℕ) [Fact p.Prime] :
    IsPValuation p 1 (Padic.mulValuation (p := p)).valuationSubring where
  prime := Fact.out
  charZero := inferInstance
  rank_pos := Nat.zero_lt_one
  card_quotient := by
    let e : (Padic.mulValuation (p := p)).valuationSubring ≃+* ℤ_[p] :=
      RingEquiv.subringCongr (Padic.mulValuation_toSubring_eq_padicInt p)
    let eq : ((Padic.mulValuation (p := p)).valuationSubring ⧸ Ideal.span {(p :
        (Padic.mulValuation (p := p)).valuationSubring)}) ≃+*
        (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) :=
      Ideal.quotientEquiv _ _ e (by rw [Ideal.map_span, Set.image_singleton, map_natCast])
    rw [Nat.card_congr eq.toEquiv, ← PadicInt.maximalIdeal_eq_span_p]
    calc
      Nat.card (ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]) = Nat.card (ZMod p) :=
        Nat.card_congr (PadicInt.residueField (p := p)).toEquiv
      _ = p ^ 1 := by simp

end TauCeti
