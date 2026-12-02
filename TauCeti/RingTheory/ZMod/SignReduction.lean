/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.RingTheory.ZMod.UnitsTwoPow

/-!
# Reduction to a sign in the dyadic unit group

In the decomposition of the dyadic units as signs times powers of `5`, a power that is a
sign bounds the order of the `5`-component. Reducing the modulus by the corresponding
power of two kills that component. We use `TauCeti.ZMod.unitsTwoPowEquiv` to read off the
components and Mathlib's `ZMod.orderOf_unitFive` to compute the orders.
-/

public section

namespace ZMod

/-- If `u ^ r` lies in the sign subgroup modulo `2 ^ (n + j + 2)` and `2 ^ (j + 1)`
does not divide `r`, then `u` reduces to a sign modulo `2 ^ (n + 2)`. -/
theorem unitsMap_mem_zpowers_neg_one_of_pow {n j r : ℕ} {u : (ZMod (2 ^ (n + j + 2)))ˣ}
    (hr : ¬ 2 ^ (j + 1) ∣ r) (hu : u ^ r ∈ Subgroup.zpowers (-1 : (ZMod (2 ^ (n + j + 2)))ˣ)) :
    unitsMap (pow_dvd_pow 2 (show n + 2 ≤ n + j + 2 by omega)) u ∈ Subgroup.zpowers (-1) := by
  let e := TauCeti.ZMod.unitsTwoPowEquiv (n + j)
  let a := (e u).toAdd
  let v : (ZMod (2 ^ (n + j + 2)))ˣ := unitFive
  have hue : e.symm (Multiplicative.ofAdd a) = u := e.symm_apply_apply u
  rw [TauCeti.ZMod.unitsTwoPowEquiv_symm_apply] at hue
  have hvr : (v ^ a.2.val) ^ r = 1 := by
    apply Subgroup.disjoint_def.mp (disjoint_zpowers_unitFive_neg_one (n + j + 2))
    · rw [← pow_mul]
      exact Subgroup.npow_mem_zpowers _ _
    · have hsign : ((-1 : (ZMod (2 ^ (n + j + 2)))ˣ) ^ a.1.val) ^ r ∈ Subgroup.zpowers (-1) :=
        Subgroup.pow_mem _ (Subgroup.npow_mem_zpowers _ _) _
      rw [← hue, mul_pow] at hu
      simpa only [inv_mul_cancel_left] using (Subgroup.zpowers (-1)).mul_mem
        ((Subgroup.zpowers (-1)).inv_mem hsign) hu
  have hv : orderOf v = 2 ^ (n + j) := by simp [v, orderOf_unitFive]
  have hd : orderOf (v ^ a.2.val) ∣ 2 ^ (n + j) :=
    (orderOf_pow_dvd (x := v) a.2.val).trans hv.dvd
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hij : i ≤ j := by
    by_contra! h
    apply hr
    have hdiv : 2 ^ (j + 1) ∣ orderOf (v ^ a.2.val) := hi ▸ pow_dvd_pow 2 h
    exact hdiv.trans (orderOf_dvd_iff_pow_eq_one.mpr hvr)
  have hpow : (v ^ a.2.val) ^ 2 ^ j = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (hi ▸ pow_dvd_pow 2 hij)
  rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one] at hpow
  have hdiv : 2 ^ n * 2 ^ j ∣ a.2.val * 2 ^ j := by simpa only [hv, pow_add] using hpow
  have ha : 2 ^ n ∣ a.2.val := Nat.dvd_of_mul_dvd_mul_right (by positivity) hdiv
  have hreduce : (unitFive : (ZMod (2 ^ (n + 2)))ˣ) ^ a.2.val = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, orderOf_unitFive, Nat.add_sub_cancel_right]
    exact ha
  rw [← hue, map_mul, map_pow, map_pow, unitsMap_unitFive, hreduce, mul_one,
    unitsMap_def, Units.map_neg_one]
  exact Subgroup.npow_mem_zpowers _ _

end ZMod
