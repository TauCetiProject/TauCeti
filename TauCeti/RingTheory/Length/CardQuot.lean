/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import TauCeti.RingTheory.Length

/-!
# Submodule indices and quotient lengths

Over a local ring, `Submodule.cardQuot_eq_pow_length` expresses a finite submodule index as a
power of the residue field cardinality. This converts local index counts to length counts.
-/

/-- Over a local ring whose residue field has `q` elements, a submodule of nonzero index has index
`q ^ ℓ`, where `ℓ` is the length of the quotient. -/
public theorem Submodule.cardQuot_eq_pow_length {A M : Type*} [CommRing A] [IsLocalRing A]
    [AddCommGroup M] [Module A M] {N : Submodule A M} (hN : N.cardQuot ≠ 0) :
    N.cardQuot = Nat.card (IsLocalRing.ResidueField A) ^ (Module.length A (M ⧸ N)).toNat := by
  rw [cardQuot_apply] at hN ⊢
  have := Nat.finite_of_card_ne_zero hN
  exact TauCeti.natCard_eq_pow_length_toNat
