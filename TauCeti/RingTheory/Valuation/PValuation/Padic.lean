/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.PValuation.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
import TauCeti.NumberTheory.Padics.PadicInt.ValuationSubring
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# The p-valuation of the p-adic numbers

Mathlib's multiplicative p-adic valuation is a p-valuation of p-rank one. We use the existing
valuation subring, transporting the quotient calculation along its ring isomorphism with the
p-adic integers, where the cardinality of `ℤ_[p] / pℤ_[p]` is already known.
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
    rw [Nat.card_congr eq.toEquiv,
      PadicInt.natCard_quotient_span (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),
      PadicInt.valuation_p]

end TauCeti
