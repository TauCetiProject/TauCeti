/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.PValuation.Basic
public import TauCeti.NumberTheory.Padics.PadicInt.ValuationSubring
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The p-valuation of the p-adic numbers

Mathlib's multiplicative p-adic valuation is a p-valuation of p-rank one. The
quotient calculation uses Mathlib's identification of the residue field of `ℤ_[p]`
with `ZMod p`. We use the existing valuation subring, transporting the calculation along
its ring isomorphism with the p-adic integers.
-/

public section

namespace TauCeti

/-- The multiplicative p-adic valuation on `ℚ_[p]` has p-rank one. -/
theorem isPValuation_padic (p : ℕ) [Fact p.Prime] :
    IsPValuation p 1 (Padic.mulValuation (p := p)).valuationSubring where
  prime := Fact.out
  charZero := inferInstance
  rank_pos := Nat.zero_lt_one
  card_quotient := by
    let e := Padic.mulValuationSubringEquiv p
    let eq : ((Padic.mulValuation (p := p)).valuationSubring ⧸ Ideal.span {(p :
        (Padic.mulValuation (p := p)).valuationSubring)}) ≃+*
        (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) :=
      Ideal.quotientEquiv _ _ e (by rw [Ideal.map_span, Set.image_singleton, map_natCast])
    rw [Nat.card_congr eq.toEquiv, ← PadicInt.maximalIdeal_eq_span_p]
    calc
      Nat.card (ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]) = Nat.card (ZMod p) := by
        simpa only [IsLocalRing.ResidueField] using
          Nat.card_congr (PadicInt.residueField (p := p)).toEquiv
      _ = p ^ 1 := by simp

end TauCeti
