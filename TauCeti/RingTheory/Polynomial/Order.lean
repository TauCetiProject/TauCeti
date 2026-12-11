/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.Algebra.Polynomial.Order
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Fintype
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Polynomial order in the quotient ring

The order of `f` is the multiplicative order of the class of `X` modulo `f`. Over a finite
commutative ring of size `q`, a polynomial of degree `m > 0` has order at most `q ^ m - 1`.
This extends Lemma 3.1 of Lidl and Niederreiter, *Finite Fields*, to rings with zero divisors.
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

/-- Over a finite commutative ring of size `q`, a polynomial of degree `m > 0` has order
at most `q ^ m - 1`, including when the constant coefficient vanishes. -/
theorem order_le_card_pow_sub_one (hm : 0 < f.natDegree) :
    f.order ≤ Nat.card R ^ f.natDegree - 1 := by
  rcases subsingleton_or_nontrivial R with h | h
  · simp [natDegree_of_subsingleton] at hm
  rw [order_eq_orderOf_root]
  apply Nat.le_sub_one_of_lt
  by_cases ho : orderOf (AdjoinRoot.root f) = 0
  · rw [ho]
    exact pow_pos Nat.card_pos _
  rcases subsingleton_or_nontrivial (AdjoinRoot f) with h | h
  · exact (Subsingleton.orderOf_eq _).trans_lt (Nat.one_lt_pow hm.ne' Finite.one_lt_card)
  have hu := (orderOf_ne_zero_iff.mp ho).isUnit
  have hcop : IsCoprime f X := AdjoinRoot.isUnit_mk_iff_isCoprime.mp hu
  have hc : IsUnit (f.coeff 0) := by
    rw [coeff_zero_eq_eval_zero, ← isCoprime_X_sub_C_iff_isUnit_eval]
    simpa using hcop.symm
  have hr : IsUnit f.reverse.leadingCoeff := by
    rwa [reverse_leadingCoeff, trailingCoeff, natTrailingDegree_eq_zero.mpr (.inr hc.ne_zero)]
  obtain ⟨u, hu'⟩ := hr
  let g := f.reverse * C (↑u⁻¹ : R)
  have hg : g.Monic := monic_mul_C_of_leadingCoeff_mul_eq_one (hu' ▸ u.mul_inv)
  let invRoot := hu.invertible
  -- The inverse of the root satisfies a monic relation of degree at most `f.natDegree`.
  have hev : g.eval₂ (AdjoinRoot.of f) (⅟(AdjoinRoot.root f)) = 0 := by
    exact eval₂_mul_eq_zero_of_left _ _ _ ((eval₂_reverse_eq_zero_iff _ _ f).mpr
      (AdjoinRoot.eval₂_root f))
  let φ := AdjoinRoot.liftAlgHom g (Algebra.ofId R (AdjoinRoot f)) _ hev
  -- The original root is a power of its inverse, so the map covers the whole quotient.
  have hsurj : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← AdjoinRoot.adjoinRoot_eq_top]
    apply Algebra.adjoin_singleton_le
    refine ⟨AdjoinRoot.root g ^ (orderOf (AdjoinRoot.root f) - 1), ?_⟩
    have hroot : φ.toRingHom (AdjoinRoot.root g) = ⅟(AdjoinRoot.root f) :=
      AdjoinRoot.liftAlgHom_root _ _ _ _
    rw [map_pow, hroot, ← invOf_pow, invOf_eq_iff_right, ← pow_succ,
      Nat.sub_add_cancel (Nat.pos_of_ne_zero ho), pow_orderOf_eq_one]
  have : Module.Finite R (AdjoinRoot g) := hg.finite_adjoinRoot
  have : Finite (AdjoinRoot g) := Module.finite_of_finite R
  have : Finite (AdjoinRoot f) := Finite.of_surjective φ hsurj
  refine (orderOf_lt_card _).trans_le ((Nat.card_le_card_of_surjective φ hsurj).trans ?_)
  rw [Nat.card_congr (AdjoinRoot.powerBasis' hg).basis.equivFun.toEquiv, Nat.card_fun,
    Nat.card_fin, AdjoinRoot.powerBasis'_dim]
  exact Nat.pow_le_pow_right Nat.card_pos ((natDegree_mul_C_le _ _).trans f.reverse_natDegree_le)

end Polynomial
