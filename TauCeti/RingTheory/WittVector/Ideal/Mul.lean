/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ideal.Basic
import TauCeti.RingTheory.WittVector.Isobaric

/-!
# Products of Witt ideals

For ideals `I` and `J` of a commutative ring `A`, the product of the Witt ideals `W(I)` and `W(J)`
lies in `W(I J)` (`WittVector.ideal_mul_le`): every coordinate of a product `x y` with `x ∈ W(I)`
and `y ∈ W(J)` lies in `I J`. This is not a coordinatewise matter. The `n`-th coordinate of `x y`
is the Witt multiplication polynomial evaluated at the coordinates of `x` and `y`, and that
polynomial is isobaric of weight `p ^ n` in the coordinates of `x` alone and in those of `y` alone
(`WittVector.isWeightedHomogeneous_wittMul`). So each of its monomials involves a coordinate of `x`
and a coordinate of `y`.

Hence `W(I) ^ n ⊆ W(I ^ n)` (`WittVector.ideal_pow_le`), and similarly for truncated Witt vectors.
In particular the Witt ideal of a nilpotent ideal is nilpotent, which makes complete rings along
nilpotent thickenings available for lifting arguments in Witt vectors.

## Main results

* `WittVector.mul_mem_ideal_mul`, `WittVector.ideal_mul_le`: `W(I) W(J) ⊆ W(I J)`.
* `WittVector.ideal_pow_le`: `W(I) ^ n ⊆ W(I ^ n)`.
* `TruncatedWittVector.ideal_mul_le`, `TruncatedWittVector.ideal_pow_le`: the same for the
  truncated Witt ideals `W_n(I)`.
-/

public section

namespace WittVector

open MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A]

local notation "𝕎" => WittVector p

/-- Every monomial of the `n`-th Witt multiplication polynomial involves a coordinate of each
factor. -/
private theorem exists_mem_support_fst_eq_of_mem_support_wittMul {n : ℕ} {d : Fin 2 × ℕ →₀ ℕ}
    (hd : d ∈ (wittMul p n).support) (i : Fin 2) : ∃ v ∈ d.support, v.1 = i := by
  -- Give weight `p ^ j` to the coordinates `(i, j)` of the `i`-th factor and weight `0` to the
  -- others: the monomial then has weight `p ^ n ≠ 0`, so it involves a variable `(i, j)`.
  have hw := isWeightedHomogeneous_wittMul p (if i = 0 then 1 else 0) (if i = 0 then 0 else 1) n
    (mem_support_iff.1 hd)
  have hne : Finsupp.weight (fun v : Fin 2 × ℕ ↦
      ![if i = 0 then 1 else 0, if i = 0 then 0 else 1] v.1 * p ^ v.2) d ≠ 0 := by
    rw [hw]
    split_ifs <;> simp [hp.out.ne_zero]
  rw [Finsupp.weight_apply, Finsupp.sum] at hne
  obtain ⟨v, hv, hv0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨v, hv, ?_⟩
  obtain ⟨j, l⟩ := v
  fin_cases i <;> fin_cases j <;> simp_all

/-- **Products of Witt ideals.** If `x ∈ W(I)` and `y ∈ W(J)`, then `x * y ∈ W(I J)`. -/
theorem mul_mem_ideal_mul {I J : Ideal A} {x y : 𝕎 A} (hx : x ∈ ideal p I) (hy : y ∈ ideal p J) :
    x * y ∈ ideal p (I * J) := by
  rw [mem_ideal_iff] at hx hy ⊢
  intro n
  rw [mul_coeff, peval, (wittMul p n).as_sum, map_sum]
  refine Ideal.sum_mem _ fun d hd ↦ ?_
  obtain ⟨⟨i, a⟩, ha, hi⟩ := exists_mem_support_fst_eq_of_mem_support_wittMul hd 0
  obtain ⟨⟨j, b⟩, hb, hj⟩ := exists_mem_support_fst_eq_of_mem_support_wittMul hd 1
  dsimp only at hi hj
  subst hi hj
  have hb' : ((1 : Fin 2), b) ∈ d.support.erase (0, a) :=
    Finset.mem_erase.2 ⟨by simp, hb⟩
  rw [aeval_monomial, Finsupp.prod, ← Finset.mul_prod_erase _ _ ha,
    ← Finset.mul_prod_erase _ _ hb']
  refine Ideal.mul_mem_left _ _ ?_
  rw [← mul_assoc]
  refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul ?_ ?_)
  · simpa using Ideal.pow_mem_of_mem _ (hx a) _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 ha))
  · simpa using Ideal.pow_mem_of_mem _ (hy b) _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hb))

/-- **Products of Witt ideals.** `W(I) W(J) ⊆ W(I J)`. -/
theorem ideal_mul_le (I J : Ideal A) : ideal p I * ideal p J ≤ ideal p (I * J) :=
  Ideal.mul_le.2 fun _ hx _ hy ↦ mul_mem_ideal_mul hx hy

/-- **Powers of Witt ideals.** `W(I) ^ n ⊆ W(I ^ n)`. -/
theorem ideal_pow_le (I : Ideal A) (n : ℕ) : ideal p I ^ n ≤ ideal p (I ^ n) := by
  induction n with
  | zero => simp [ideal_top]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (Ideal.mul_mono_left ih).trans (ideal_mul_le _ _)

end WittVector

namespace TruncatedWittVector

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A]

/-- **Products of truncated Witt ideals.** `W_n(I) W_n(J) ⊆ W_n(I J)`. -/
theorem ideal_mul_le (n : ℕ) (I J : Ideal A) : ideal p n I * ideal p n J ≤ ideal p n (I * J) := by
  rw [← map_wittVector_truncate_ideal, ← map_wittVector_truncate_ideal, ← Ideal.map_mul,
    ← map_wittVector_truncate_ideal]
  exact Ideal.map_mono (WittVector.ideal_mul_le I J)

/-- **Powers of truncated Witt ideals.** `W_n(I) ^ m ⊆ W_n(I ^ m)`. -/
theorem ideal_pow_le (n : ℕ) (I : Ideal A) (m : ℕ) : ideal p n I ^ m ≤ ideal p n (I ^ m) := by
  rw [← map_wittVector_truncate_ideal, ← Ideal.map_pow, ← map_wittVector_truncate_ideal]
  exact Ideal.map_mono (WittVector.ideal_pow_le I m)

end TruncatedWittVector
