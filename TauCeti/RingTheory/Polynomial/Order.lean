/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.Algebra.Polynomial.Order
import Mathlib.Algebra.Ring.NonZeroDivisors
import Mathlib.RingTheory.Fintype
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.AdjoinRoot.Card

/-!
# Polynomial order in the quotient ring

The order of `f` is the multiplicative order of the class of `X` modulo `f`. Over a finite
commutative ring, the order is positive precisely when the constant coefficient is a unit.
For degree `m > 0`, the upper bound `q ^ m - 1` from Lemma 3.1 of Lidl and Niederreiter,
*Finite Fields*, holds even for rings with zero divisors, where `q` is the size of the ring.
-/

public section

namespace Polynomial

/-- The order of `f` is the multiplicative order of the class of `X` modulo `f`. -/
theorem order_eq_orderOf_root {R : Type*} [CommRing R] (f : R[X]) :
    f.order = orderOf (AdjoinRoot.root f) := by
  apply Nat.dvd_right_iff_eq.mp
  intro n
  rw [← dvd_X_pow_sub_one_iff_order_dvd, orderOf_dvd_iff_pow_eq_one,
    ← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero]

variable {R : Type*} [CommRing R] [Finite R] {f : R[X]}

/-- Over a finite commutative ring a polynomial has order zero precisely when its constant
coefficient is a nonunit. -/
theorem order_eq_zero_iff_not_isUnit_coeff_zero : f.order = 0 ↔ ¬IsUnit (f.coeff 0) := by
  refine ⟨fun h hc ↦ ?_, fun hc ↦ not_not.mp (mt isUnit_coeff_zero_of_order_ne_zero hc)⟩
  have : Finite (AdjoinRoot f) := (AdjoinRoot.finite_and_card_le_of_isUnit_coeff_zero hc).1
  rw [order_eq_orderOf_root, orderOf_eq_zero_iff] at h
  exact h (AdjoinRoot.isUnit_root_of_isUnit_coeff_zero hc).isOfFinOrder

/-- Over a finite integral domain the order vanishes precisely when the constant coefficient
does. -/
@[simp] theorem order_eq_zero_iff [IsDomain R] : f.order = 0 ↔ f.coeff 0 = 0 := by
  rw [order_eq_zero_iff_not_isUnit_coeff_zero, isUnit_iff_mem_nonZeroDivisors_of_finite,
    mem_nonZeroDivisors_iff_ne_zero, not_ne_iff]

/-- Over a finite commutative ring of size `q`, a polynomial of degree `m > 0` has order
at most `q ^ m - 1`, including when the constant coefficient vanishes. -/
theorem order_le_card_pow_sub_one (hm : 0 < f.natDegree) :
    f.order ≤ Nat.card R ^ f.natDegree - 1 := by
  rcases subsingleton_or_nontrivial R with h | h
  · simp [natDegree_of_subsingleton] at hm
  by_cases ho : f.order = 0
  · exact ho.le.trans (Nat.zero_le _)
  have hc := isUnit_coeff_zero_of_order_ne_zero ho
  obtain ⟨hf, hcard⟩ := AdjoinRoot.finite_and_card_le_of_isUnit_coeff_zero hc
  rw [order_eq_orderOf_root]
  apply Nat.le_sub_one_of_lt
  rcases subsingleton_or_nontrivial (AdjoinRoot f) with h | h
  · exact (Subsingleton.orderOf_eq _).trans_lt (Nat.one_lt_pow hm.ne' Finite.one_lt_card)
  exact (orderOf_lt_card _).trans_le hcard

end Polynomial
