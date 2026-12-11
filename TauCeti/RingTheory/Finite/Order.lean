/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.IsField
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Set.Card

/-!
# A field criterion from multiplicative order

If a semiring of size `n + 1` has an element of order `n`, then its powers account for
all the nonzero elements. In particular, multiplication is commutative.
-/

public section

/-- A semiring with an element of multiplicative order one less than its size is a field.
Writing the size as the order plus one excludes infinite semirings. -/
theorem isField_of_orderOf_add_one_eq_natCard {R : Type*} [Semiring R] {x : R}
    (h : orderOf x + 1 = Nat.card R) : IsField R := by
  have : Finite R := Nat.finite_of_card_ne_zero (by rw [← h]; exact Nat.succ_ne_zero _)
  rcases subsingleton_or_nontrivial R with hR | hR
  · simp [Subsingleton.orderOf_eq] at h
  have hx : IsOfFinOrder x := by
    rw [← orderOf_ne_zero_iff]
    have := Finite.one_lt_card (α := R)
    omega
  have hS : (Submonoid.powers x : Set R) = {0}ᶜ := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro _ ⟨n, rfl⟩
      exact (hx.isUnit.pow n).ne_zero
    · rw [Set.ncard_compl, Set.ncard_singleton, ← h, Nat.add_sub_cancel, ← Nat.card_coe_set_eq]
      exact ((Nat.card_fin _).symm.trans (Nat.card_congr (finEquivPowers hx))).le
  have hp (a : R) (ha : a ≠ 0) : ∃ n : ℕ, x ^ n = a := by
    rw [← Submonoid.mem_powers_iff, ← SetLike.mem_coe, hS]
    exact ha
  refine ⟨exists_pair_ne R, fun a b ↦ ?_, fun {a} ha ↦ ?_⟩
  · by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    obtain ⟨m, rfl⟩ := hp a ha
    obtain ⟨n, rfl⟩ := hp b hb
    exact (Commute.refl x).pow_pow _ _
  · obtain ⟨n, rfl⟩ := hp a ha
    exact (hx.isUnit.pow n).exists_right_inv
