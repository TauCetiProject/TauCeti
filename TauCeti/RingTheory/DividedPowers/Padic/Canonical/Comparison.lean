/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.PadicInt.Basic
public import TauCeti.RingTheory.DividedPowers.Padic.Basic
public import TauCeti.RingTheory.DividedPowers.Padic.Canonical.Basic

/-!
# The canonical divided powers on `p ℤ_[p]` and `p ZMod (p ^ e)`

The canonical divided powers `TauCeti.DividedPowers.spanNatCast p h` on `p A`, defined for every
commutative semiring `A` in which the natural numbers coprime to `p` are units, recover the
divided powers on `p ℤ_[p]` and `p ZMod (p ^ e)` already available.

## Main results

* `TauCeti.PadicInt.dividedPowers_eq_spanNatCast`: Mathlib's `PadicInt.dividedPowers p` is
  `TauCeti.DividedPowers.spanNatCast p _`.
* `TauCeti.ZMod.dividedPowers_eq_spanNatCast`: `ZMod.dividedPowers p e` is
  `TauCeti.DividedPowers.spanNatCast p _`.
-/

public section

namespace TauCeti

/-- Mathlib's divided powers `x ↦ xⁿ / n!` on `(p) ⊂ ℤ_[p]` are the canonical divided powers
`TauCeti.DividedPowers.spanNatCast`. -/
theorem PadicInt.dividedPowers_eq_spanNatCast (p : ℕ) [Fact p.Prime] :
    _root_.PadicInt.dividedPowers p =
      DividedPowers.spanNatCast p fun _ hm ↦ _root_.PadicInt.isUnit_natCast_of_coprime hm :=
  DividedPowers.eq_spanNatCast_of_isSMulRegular p _ _root_.PadicInt.isSMulRegular_natCast_p

/-- The divided powers `ZMod.dividedPowers p e` on `(p) ⊂ ZMod (p ^ e)`, induced from `ℤ_[p]`, are
the canonical divided powers `TauCeti.DividedPowers.spanNatCast`. -/
theorem ZMod.dividedPowers_eq_spanNatCast (p : ℕ) [Fact p.Prime] (e : ℕ) :
    _root_.ZMod.dividedPowers p e = DividedPowers.spanNatCast p
      fun m hm ↦ (_root_.ZMod.isUnit_iff_coprime m (p ^ e)).mpr (hm.symm.pow_right e) :=
  (_root_.ZMod.dividedPowers_unique p e _ <| PadicInt.dividedPowers_eq_spanNatCast p ▸
    DividedPowers.isDPMorphism_spanNatCast p _ _ _).symm

end TauCeti
