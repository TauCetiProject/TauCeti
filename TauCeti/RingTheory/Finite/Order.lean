/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.IsField
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Field.Basic
import Mathlib.RingTheory.LittleWedderburn
import TauCeti.GroupTheory.OrderOfElement.Powers

/-!
# Field criteria for finite rings by counting

A semiring with an element of order one less than its cardinality satisfies Mathlib's
`IsField` predicate. All its nonzero elements are powers of that element.

Likewise, a ring with exactly one more element than units satisfies `IsField`: every
nonzero element is a unit, and a finite division ring is commutative by Wedderburn's little
theorem.
-/

public section

namespace TauCeti

/-- A semiring with an element of multiplicative order one less than its cardinality
satisfies `IsField`, so it is a semifield. The cardinality equation excludes infinite semirings. -/
theorem isField_of_orderOf_add_one_eq_natCard {R : Type*} [Semiring R] {x : R}
    (h : orderOf x + 1 = Nat.card R) : IsField R := by
  have hS := Submonoid.powers_eq_compl_zero_of_orderOf_add_one_eq_natCard h
  have hp (a : R) (ha : a ≠ 0) : ∃ n : ℕ, x ^ n = a := by
    rw [← Submonoid.mem_powers_iff, ← SetLike.mem_coe, hS]
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using ha
  have h1 : (1 : R) ≠ 0 := by
    have hm := (Submonoid.powers x).one_mem
    rwa [← SetLike.mem_coe, hS, Set.mem_compl_iff, Set.mem_singleton_iff] at hm
  have : Nontrivial R := ⟨⟨1, 0, h1⟩⟩
  have : Finite R := Nat.finite_of_card_ne_zero (h ▸ Nat.succ_ne_zero _)
  have hx : IsOfFinOrder x := by
    rw [← orderOf_ne_zero_iff]
    have := Finite.one_lt_card (α := R)
    omega
  refine ⟨⟨1, 0, h1⟩, fun a b ↦ ?_, fun {a} ha ↦ ?_⟩
  · by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    obtain ⟨m, rfl⟩ := hp a ha
    obtain ⟨n, rfl⟩ := hp b hb
    exact (Commute.refl x).pow_pow _ _
  · obtain ⟨n, rfl⟩ := hp a ha
    exact (hx.isUnit.pow n).exists_right_inv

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
