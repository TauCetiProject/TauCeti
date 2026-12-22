/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Natural numbers that are nilpotent in a ring

If the image of a prime `ℓ` in a commutative ring `R` is nilpotent, so that `ℓ ^ k R = 0` for
some `k`, then each natural number prime to `ℓ` is invertible in `R`
(`IsUnit.natCast_of_isNilpotent_of_coprime`). In a nonzero such ring this is also necessary, since
multiples of `ℓ` are nilpotent there.

This is the arithmetic input that turns pro-orders prime to `ℓ` into invertible indices of open
subgroups with coefficients in `ℓ`-power-torsion rings.

If the image of some nonzero natural number in a ring is nilpotent, then the ring has positive
characteristic, and every unipotent element has finite order.

## Main results

* `IsNilpotent.isUnit_natCast_iff_not_dvd`: if `(ℓ : R)` is nilpotent for a prime `ℓ` and `R` is
  nontrivial, `n` is a unit of `R` exactly when `ℓ` does not divide `n`.
* `IsNilpotent.isOfFinOrder_one_add`: if `x` and `(n : R)` are nilpotent and `n ≠ 0`, then `1 + x`
  has finite order.
-/

public section

namespace IsNilpotent

variable {R : Type*} [CommRing R]

/-- If the image of a prime `ℓ` in a nontrivial commutative ring `R` is nilpotent, then a natural
number is a unit of `R` exactly when `ℓ` does not divide it. -/
theorem isUnit_natCast_iff_not_dvd [Nontrivial R] {ℓ n : ℕ} (hℓ : ℓ.Prime)
    (h : IsNilpotent (ℓ : R)) : IsUnit (n : R) ↔ ¬ ℓ ∣ n := by
  refine ⟨fun hn hdvd ↦ ?_,
    fun hn ↦ IsUnit.natCast_of_isNilpotent_of_coprime h (hℓ.coprime_iff_not_dvd.2 hn)⟩
  obtain ⟨c, rfl⟩ := hdvd
  rw [Nat.cast_mul] at hn
  exact ((Nat.cast_commute ℓ (c : R)).isNilpotent_mul_right h).not_isUnit hn

/-- If `x` is nilpotent in a semiring in which some nonzero natural number `n` is nilpotent, then
`1 + x` has finite order. -/
theorem isOfFinOrder_one_add {A : Type*} [Semiring A] {x : A} (hx : IsNilpotent x) {n : ℕ}
    (hn₀ : n ≠ 0) (hn : IsNilpotent (n : A)) : IsOfFinOrder (1 + x) := by
  obtain ⟨r, hr⟩ := hx
  obtain ⟨s, hs⟩ := hn
  -- In the expansion of `(1 + x) ^ (n ^ s * r!)` the terms `x ^ i` with `0 < i < r` have
  -- coefficients divisible by `n ^ s`.
  have hN : 0 < n ^ s * r.factorial := by positivity
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hN, ?_⟩
  rw [add_comm, (Commute.one_right x).add_pow, Finset.sum_eq_single 0 _ (by simp)]
  · simp
  intro i _ hi
  rcases le_or_gt r i with hri | hir
  · rw [pow_eq_zero_of_le hri hr, zero_mul, zero_mul]
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero hi) hir.le
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have hdvd : n ^ s ∣ (n ^ s * r.factorial).choose (j + 1) := by
    refine ⟨c * (n ^ s * r.factorial - 1).choose j,
      Nat.eq_of_mul_eq_mul_right j.succ_pos ?_⟩
    have := Nat.add_one_mul_choose_eq (n ^ s * r.factorial - 1) j
    rw [Nat.sub_add_cancel hN] at this
    calc _ = n ^ s * (j.succ * c) * (n ^ s * r.factorial - 1).choose j := by rw [← hc, ← this]
      _ = _ := by ring
  obtain ⟨d, hd⟩ := hdvd
  rw [hd, Nat.cast_mul, Nat.cast_pow, hs, zero_mul, mul_zero]

end IsNilpotent
