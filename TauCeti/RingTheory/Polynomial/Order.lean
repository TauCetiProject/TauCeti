/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.Fintype
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# The order of a polynomial

The order of `f` is the least positive `e` for which `f ∣ X ^ e - 1`, or zero if none exists.
Over a commutative ring this is the multiplicative order of the class of `X` modulo `f`.
In particular, over a finite field, the order is positive exactly when the constant term
is nonzero, and for positive degree it is strictly smaller than the size of the quotient.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., 1997, pp. 84–88. Here a factor of
  `X` forces order zero, whereas their definition first removes all factors of `X`.
-/

public section

namespace Polynomial

/-- The least positive `e` such that `f` divides `X ^ e - 1`, or zero if no such `e` exists. -/
noncomputable def order {R : Type*} [Ring R] (f : R[X]) : ℕ :=
  sInf {e : ℕ | 0 < e ∧ f ∣ X ^ e - 1}

/-- The order of `f` is the multiplicative order of the class of `X` modulo `f`. -/
theorem order_eq_orderOf_root {R : Type*} [CommRing R] (f : R[X]) :
    f.order = orderOf (AdjoinRoot.root f) := by
  simp only [order, orderOf, Function.minimalPeriod_eq_sInf_n_pos_IsPeriodicPt,
    isPeriodicPt_mul_iff_pow_eq_one, ← AdjoinRoot.mk_eq_zero, map_sub, map_pow,
    AdjoinRoot.mk_X, map_one, sub_eq_zero]

/-- The exponents `n` for which `f` divides `X ^ n - 1` are the multiples of its order.
The remainder on dividing such an exponent by the order must vanish by minimality. -/
theorem dvd_X_pow_sub_one_iff_order_dvd {R : Type*} [Ring R] (f : R[X]) (n : ℕ) :
    f ∣ X ^ n - 1 ↔ f.order ∣ n := by
  let s := {e : ℕ | 0 < e ∧ f ∣ X ^ e - 1}
  change f ∣ X ^ n - 1 ↔ sInf s ∣ n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  rcases s.eq_empty_or_nonempty with h | h
  · simp only [h, Nat.sInf_empty, zero_dvd_iff, hn.ne', iff_false]
    exact fun hd ↦ Set.notMem_empty n (h ▸ (show n ∈ s from ⟨hn, hd⟩))
  obtain ⟨hm, hd⟩ := Nat.sInf_mem h
  refine ⟨fun hfn ↦ Nat.dvd_iff_mod_eq_zero.mpr ?_, fun d ↦ hd.trans (dvd_pow_sub_one_of_dvd d)⟩
  by_contra hr
  apply (Nat.mod_lt n hm).not_ge
  apply Nat.sInf_le (s := s)
  refine ⟨Nat.pos_of_ne_zero hr, ?_⟩
  have hd' := dvd_mul_of_dvd_left
    (hd.trans (pow_one_sub_dvd_pow_mul_sub_one X _ (n / sInf s))) (X ^ (n % sInf s))
  rw [sub_mul, ← pow_add, Nat.div_add_mod, one_mul] at hd'
  simpa only [sub_sub_sub_cancel_left] using dvd_sub hfn hd'

/-- Taking polynomial orders commutes with least common multiples. -/
theorem order_lcm {R : Type*} [CommRing R] [GCDMonoid R[X]] (f g : R[X]) :
    (lcm f g).order = Nat.lcm f.order g.order := by
  apply Nat.dvd_right_iff_eq.mp
  intro n
  rw [← dvd_X_pow_sub_one_iff_order_dvd, lcm_dvd_iff, Nat.lcm_dvd_iff,
    dvd_X_pow_sub_one_iff_order_dvd, dvd_X_pow_sub_one_iff_order_dvd]

/-- A polynomial with nonzero constant coefficient has the same order as its reciprocal. -/
theorem order_reverse {R : Type*} [Ring R] [NoZeroDivisors R] {f : R[X]} (h : f.coeff 0 ≠ 0) :
    f.reverse.order = f.order := by
  have hrev : f.reverse.reverse = f := by
    rw [reverse, reverse_natDegree, natTrailingDegree_eq_zero.mpr (.inr h), Nat.sub_zero,
      reverse, reflect_reflect]
  apply Nat.dvd_right_iff_eq.mp
  intro n
  rw [← dvd_X_pow_sub_one_iff_order_dvd, ← dvd_X_pow_sub_one_iff_order_dvd]
  have aux (g : R[X]) (hg : g ∣ X ^ n - 1) : g.reverse ∣ X ^ n - 1 := by
    obtain ⟨p, hp⟩ := hg
    have he : (X ^ n - 1 : R[X]).reverse = -(X ^ n - 1) := by
      simpa [neg_sub] using reverse_X_pow_sub_C n (1 : R)
    rw [← dvd_neg, ← he, hp, reverse_mul_of_domain]
    exact dvd_mul_right _ _
  exact ⟨fun hd ↦ hrev ▸ aux _ hd, aux _⟩

section FiniteField

variable {K : Type*} [Field K] [Finite K] {f : K[X]}

/-- Over a finite field the order vanishes precisely when the constant coefficient does. -/
@[simp] theorem order_eq_zero_iff : f.order = 0 ↔ f.coeff 0 = 0 := by
  rw [order_eq_orderOf_root, orderOf_eq_zero_iff]
  constructor
  · intro h
    by_contra hc
    have : Module.Finite K (AdjoinRoot f) :=
      (AdjoinRoot.powerBasis (show f ≠ 0 by rintro rfl; simp at hc)).finite
    have : Finite (AdjoinRoot f) := Module.finite_of_finite K
    exact h (AdjoinRoot.isUnit_root_of_isUnit_coeff_zero (isUnit_iff_ne_zero.mpr hc)).isOfFinOrder
  · intro hc ho
    have hcop : IsCoprime f X := AdjoinRoot.isUnit_mk_iff_isCoprime.mp ho.isUnit
    exact not_isUnit_X (hcop.symm.isUnit_of_dvd (X_dvd_iff.mpr hc))

/-- Over a finite field of size `q`, a polynomial of degree `m > 0` has order at most
`q ^ m - 1`, including when the constant coefficient vanishes. -/
theorem order_le_card_pow_sub_one (hm : 0 < f.natDegree) :
    f.order ≤ Nat.card K ^ f.natDegree - 1 := by
  have hf := ne_zero_of_natDegree_gt hm
  have : Module.Finite K (AdjoinRoot f) := (AdjoinRoot.powerBasis hf).finite
  have : Finite (AdjoinRoot f) := Module.finite_of_finite K
  have : Nontrivial (AdjoinRoot f) :=
    AdjoinRoot.nontrivial f (natDegree_pos_iff_degree_pos.mp hm).ne'
  rw [order_eq_orderOf_root]
  apply Nat.le_sub_one_of_lt
  simpa only [Module.natCard_eq_pow_finrank (K := K) (V := AdjoinRoot f),
    (AdjoinRoot.powerBasis hf).finrank, AdjoinRoot.powerBasis_dim] using
      orderOf_lt_card (AdjoinRoot.root f)

end FiniteField

end Polynomial
