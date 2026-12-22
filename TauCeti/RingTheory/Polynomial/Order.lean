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

Over a field, if `r` is the least positive exponent for which `X ^ r` is congruent to a constant
`a` modulo `f`, then the order of `f` is `orderOf a * r` (Lidl and Niederreiter, Lemma 3.17).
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

/-- `f` divides `X ^ n - C c` exactly when the `n`-th power of the class of `X` modulo `f` is the
class of the constant `c`. -/
theorem dvd_X_pow_sub_C_iff_root_pow_eq {R : Type*} [CommRing R] {f : R[X]} {n : ℕ} {c : R} :
    f ∣ X ^ n - C c ↔ AdjoinRoot.root f ^ n = AdjoinRoot.of f c := by
  rw [← AdjoinRoot.mk_eq_mk, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]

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

/-- **The order from the least power congruent to a constant** (Lidl and Niederreiter,
*Finite Fields*, Lemma 3.17). Over a field, let `r` be the least positive exponent such that
`X ^ r` is congruent to a constant modulo `f`, say `f ∣ X ^ r - C a`. If `f` does not have degree
zero, then `f.order = orderOf a * r`. The degenerate cases are included: when no such `r` exists,
`r = 0`, and when `orderOf a = 0`, the order of `f` is zero as well. -/
theorem order_eq_orderOf_mul_sInf {K : Type*} [Field K] {f : K[X]} (hf : f.degree ≠ 0) {a : K}
    (ha : f ∣ X ^ sInf {r : ℕ | 0 < r ∧ ∃ c : K, f ∣ X ^ r - C c} - C a) :
    f.order = orderOf a * sInf {r : ℕ | 0 < r ∧ ∃ c : K, f ∣ X ^ r - C c} := by
  set S := {r : ℕ | 0 < r ∧ ∃ c : K, f ∣ X ^ r - C c}
  set r := sInf S
  set α := AdjoinRoot.root f
  have := AdjoinRoot.nontrivial f hf
  have hinj := AdjoinRoot.of.injective_of_degree_ne_zero hf
  have hord (b : K) : orderOf (AdjoinRoot.of f b) = orderOf b :=
    orderOf_injective (AdjoinRoot.of f).toMonoidHom hinj b
  rw [dvd_X_pow_sub_C_iff_root_pow_eq] at ha
  rw [order_eq_orderOf_root]
  rcases Nat.eq_zero_or_pos (orderOf α) with h0 | hN
  · -- If `α` has infinite order, so has `a` unless `r = 0`.
    rw [h0, eq_comm, mul_eq_zero, or_iff_not_imp_right]
    intro hr
    by_contra ha0
    have hpos : 0 < orderOf a * r := Nat.mul_pos (Nat.pos_of_ne_zero ha0) (Nat.pos_of_ne_zero hr)
    refine orderOf_eq_zero_iff'.mp h0 _ hpos ?_
    rw [mul_comm, pow_mul, ha, ← map_pow, pow_orderOf_eq_one, map_one]
  -- Otherwise `orderOf α ∈ S`, so `r ∈ S`, and `r` divides `orderOf α`.
  have hNS : orderOf α ∈ S :=
    ⟨hN, 1, by rw [dvd_X_pow_sub_C_iff_root_pow_eq, map_one, pow_orderOf_eq_one]⟩
  have hr : r ∈ S := Nat.sInf_mem ⟨_, hNS⟩
  have hdvd : r ∣ orderOf α := by
    by_contra hnd
    have ht : 0 < orderOf α % r := Nat.pos_of_ne_zero fun h ↦ hnd (Nat.dvd_of_mod_eq_zero h)
    -- `α ^ r` is a unit, so the constant `a` is nonzero.
    have ha0 : a ^ (orderOf α / r) ≠ 0 := by
      refine pow_ne_zero _ fun h ↦ ?_
      have h1 := pow_orderOf_eq_one α
      rw [← Nat.sub_add_cancel (Nat.sInf_le hNS), pow_add, ha, h, map_zero, mul_zero] at h1
      exact zero_ne_one h1
    have hmem : orderOf α % r ∈ S := by
      refine ⟨ht, (a ^ (orderOf α / r))⁻¹, dvd_X_pow_sub_C_iff_root_pow_eq.mpr ?_⟩
      have h1 : α ^ (orderOf α % r) * AdjoinRoot.of f (a ^ (orderOf α / r)) = 1 := by
        rw [map_pow, ← ha, ← pow_mul, ← pow_add, Nat.mod_add_div, pow_orderOf_eq_one]
      rw [← mul_one (α ^ _), ← map_one (AdjoinRoot.of f), ← mul_inv_cancel₀ ha0, map_mul,
        ← mul_assoc, h1, one_mul]
    exact (Nat.mod_lt _ hr.1).not_ge (Nat.sInf_le hmem)
  have h1 : orderOf (α ^ r) = orderOf α / r := orderOf_pow_of_dvd hr.1.ne' hdvd
  rw [ha, hord] at h1
  rw [h1, Nat.div_mul_cancel hdvd]

end Polynomial
