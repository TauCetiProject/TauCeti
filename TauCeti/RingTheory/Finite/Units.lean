/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Algebra.Field.Basic
import Mathlib.RingTheory.LittleWedderburn

/-!
# A field criterion from the number of units

A ring with exactly one more element than units satisfies Mathlib's `IsField` predicate: every
nonzero element is a unit, and a finite division ring is commutative by Wedderburn's little
theorem.
-/

public section

namespace TauCeti

/-- A ring with exactly one more element than units satisfies `IsField`: all its nonzero
elements are units, so it is a finite division ring, hence commutative by Wedderburn's little
theorem. The cardinality equation excludes infinite rings and the zero ring. -/
theorem isField_of_natCard_units_add_one_eq_natCard {R : Type*} [Ring R]
    (h : Nat.card Rˣ + 1 = Nat.card R) : IsField R := by
  classical
  have : Finite R := Nat.finite_of_card_ne_zero (h ▸ Nat.succ_ne_zero _)
  have : Finite Rˣ := .of_injective _ Units.val_injective
  have : Nontrivial R := by
    rw [← Finite.one_lt_card_iff_nontrivial, ← h]
    have : 0 < Nat.card Rˣ := Nat.card_pos
    omega
  have := Fintype.ofFinite R
  have := Fintype.ofFinite Rˣ
  -- A nonzero nonunit would leave no room for `0` beside the units.
  have hunit (a : R) : IsUnit a ∨ a = 0 := by
    by_contra! ha
    have hinj : Function.Injective fun o : Option Rˣ ↦ o.elim (0 : R) Units.val := by
      rintro (_ | u) (_ | v) huv
      · rfl
      · exact absurd huv.symm v.ne_zero
      · exact absurd huv u.ne_zero
      · exact congrArg some (Units.ext huv)
    have hlt := Fintype.card_lt_of_injective_of_notMem _ hinj (b := a) <| by
      rintro ⟨_ | u, hu⟩
      · exact ha.2 hu.symm
      · exact ha.1 (hu ▸ u.isUnit)
    rw [Fintype.card_option, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h] at hlt
    exact hlt.false
  let := DivisionRing.ofIsUnitOrEqZero hunit
  exact Field.toIsField R

end TauCeti
