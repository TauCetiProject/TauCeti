/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.Defs
import TauCeti.RingTheory.Length

/-!
# Additivity of lengths from multiplicative cardinality identities

Over a commutative local ring `A`, `TauCeti.length_le_of_natCard_le` converts cardinality
inequalities of finite modules into inequalities of `Module.length`. Combining both directions
with `Module.length_prod` turns any multiplicative identity `#M = #N · #P` (for finite modules
`N` and `P`, with no finiteness assumption on the residue field) into the additive length identity
`length_A M = length_A N + length_A P`.

## Main results

* `TauCeti.length_eq_add_of_natCard_eq_mul`: over a commutative local ring `A`, if `N` and `P` are
  finite `A`-modules and `#M = #N · #P`, then `length_A M = length_A N + length_A P`.
-/

public section

namespace TauCeti

/-- **Multiplicative orders become additive lengths over a local ring.** Over a commutative local
ring `A`, if `N` and `P` are finite `A`-modules and `#M = #N · #P`, then
`length_A M = length_A N + length_A P`. -/
theorem length_eq_add_of_natCard_eq_mul
    {A M N P : Type*} [CommRing A] [IsLocalRing A]
    [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [Finite N]
    [AddCommGroup P] [Module A P] [Finite P]
    (h : Nat.card M = Nat.card N * Nat.card P) :
    Module.length A M = Module.length A N + Module.length A P := by
  have : Finite M := Nat.finite_of_card_ne_zero
    (by rw [h]; exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne')
  rw [← Module.length_prod]
  exact le_antisymm
    (length_le_of_natCard_le (by rw [Nat.card_prod]; exact h.le))
    (length_le_of_natCard_le (by rw [Nat.card_prod]; exact h.ge))

end TauCeti
