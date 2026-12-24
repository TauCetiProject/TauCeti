/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.RingTheory.RootsOfUnity.Orthogonality

/-!
# Powers, compatibility and orthogonality of the complex roots of unity `exp(2πi / m)`

Mathlib's `Complex.isPrimitiveRoot_exp` says that `exp(2πi / m)` is a primitive `m`-th root of
unity. This file records the orthogonality sum `∑_{b < q} exp(2πi bn / q) = q · 1_{q ∣ n}`,
the `e`-th power `exp(2πi * (e / d))`, the conjugate powers `exp(-2πikp / q)`, compatibility
along divisibility (`exp(2πi / m) ^ (m / n) = exp(2πi / n)` for `n ∣ m` with `m ≠ 0`), the
primitive `2n`-th root of unity `exp(πi / n)`, injectivity on natural numbers strictly less
than `h`, and the form `exp(2πi * (a / N))`, `a < N`, of every `N`-th root of unity.

## Main results

* `TauCeti.sum_range_exp_two_pi_I_mul_div`: the complete character sum is the modulus if it
  divides the frequency, and zero otherwise.
* `TauCeti.exp_two_pi_I_div_pow`: `exp(2πi / d) ^ e = exp(2πi * (e / d))`.
* `TauCeti.exp_two_pi_I_div_pow_pow_sub`: `(exp(2πi / q) ^ k) ^ (q - p) = exp(-2πikp / q)` for
  `p ≤ q`.
* `TauCeti.exp_two_pi_I_div_pow_div`: `exp(2πi / m) ^ (m / n) = exp(2πi / n)` for `n ∣ m`,
  `m ≠ 0`.
* `TauCeti.isPrimitiveRoot_exp_pi_mul_I_div`: `exp(πi / n)` is a primitive `2n`-th root of
  unity.
* `TauCeti.exists_lt_and_exp_two_pi_I_mul_div_eq`: every complex `N`-th root of unity, `N ≠ 0`, is
  `exp(2πi * (a / N))` for some `a < N`.
* `TauCeti.coe_toRootsOfUnity_exp_zpow`, `TauCeti.surjective_toRootsOfUnity_exp_zpow`: the integer
  powers of the root of unity `exp(2πi / N)` are `exp(k * (2πi / N))`, and they are all the `N`-th
  roots of unity.
* `TauCeti.injOn_exp_two_pi_I_div`: `e ↦ exp(2πi * (e / h))` is injective on `Set.Iio h`.
* `TauCeti.nodup_map_exp_two_pi_I_div`: distinct natural numbers strictly below `h` map to
  distinct complex roots of unity `exp(2πi * (e / h))`.
* `TauCeti.one_add_exp_two_pi_mul_I_div_ne_zero`: `1 + exp(2πi / l) ≠ 0` for `3 ≤ l`.
* `TauCeti.infinite_setOf_isOfFinOrder_complex`: the complex roots of unity form an infinite set.
-/

public section

open Complex Real

namespace TauCeti

/-- The `e`-th power of `exp(2πi / d)` is `exp(2πi * (e / d))`. -/
theorem exp_two_pi_I_div_pow (d : ℂ) (e : ℕ) :
    exp (2 * π * I / d) ^ e = exp (2 * π * I * (e / d)) := by
  rw [← Complex.exp_natCast_mul, mul_div_left_comm]

/-- The conjugate powers of `ω = exp(2πi / q)`: for `p ≤ q`,
`(ωᵏ) ^ (q - p) = exp(-2πikp / q)`. -/
theorem exp_two_pi_I_div_pow_pow_sub {p q : ℕ} (hpq : p ≤ q) (k : ℕ) :
    (exp (2 * π * I / q) ^ k) ^ (q - p) = exp (-(2 * π * I * k * p / q)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · obtain rfl : p = 0 := by omega
    simp
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [← pow_mul, exp_two_pi_I_div_pow, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k, ?_⟩
  push_cast [Nat.cast_sub hpq]
  field_simp
  ring

/-- The complex numbers `exp(2πi / m)` are compatible along the power maps: for `n ∣ m` with
`m ≠ 0`, `exp(2πi / m) ^ (m / n) = exp(2πi / n)`. -/
theorem exp_two_pi_I_div_pow_div {m n : ℕ} (hm : m ≠ 0) (h : n ∣ m) :
    exp (2 * π * I / m) ^ (m / n) = exp (2 * π * I / n) := by
  obtain ⟨k, rfl⟩ := h
  have hn : n ≠ 0 := left_ne_zero_of_mul hm
  have hk : k ≠ 0 := right_ne_zero_of_mul hm
  rw [exp_two_pi_I_div_pow, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hn)]
  congr 1
  push_cast
  field_simp

/-- `exp(πi / n)` is a primitive `2n`-th root of unity for `n ≠ 0`: it is
`Complex.isPrimitiveRoot_exp` at `2n`. -/
theorem isPrimitiveRoot_exp_pi_mul_I_div {n : ℕ} (hn : n ≠ 0) :
    IsPrimitiveRoot (exp (π * I / n)) (2 * n) := by
  convert Complex.isPrimitiveRoot_exp (2 * n) (by positivity) using 2
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  push_cast
  field_simp

/-- Every complex `N`-th root of unity, `N ≠ 0`, has the form `exp(2πi * (a / N))` with a natural
number `a < N`. This is Mathlib's `Complex.mem_rootsOfUnity` for a complex number in place of a
unit. -/
theorem exists_lt_and_exp_two_pi_I_mul_div_eq {N : ℕ} [NeZero N] {z : ℂ} (hz : z ^ N = 1) :
    ∃ a < N, exp (2 * π * I * (a / N)) = z := by
  obtain ⟨a, ha, h⟩ :=
    (Complex.mem_rootsOfUnity N _).1 (rootsOfUnity.mkOfPowEq z hz).property
  exact ⟨a, ha, h.trans (rootsOfUnity.coe_mkOfPowEq hz)⟩

/-- The `k`-th power of the root of unity `exp(2πi / N)` is `exp(k * (2πi / N))`, for an integer
`k`. -/
theorem coe_toRootsOfUnity_exp_zpow (N : ℕ) [NeZero N] (k : ℤ) :
    ((((Complex.isPrimitiveRoot_exp N (NeZero.ne N)).toRootsOfUnity ^ k : rootsOfUnity N ℂ) :
      ℂˣ) : ℂ) = exp (k * (2 * π * I / N)) := by
  rw [Complex.exp_intCast_mul, Subgroup.coe_zpow, Units.val_zpow_eq_zpow_val,
    IsPrimitiveRoot.val_toRootsOfUnity_coe]

/-- Every `N`-th root of unity in `ℂ` is an integer power of `exp(2πi / N)`. -/
theorem surjective_toRootsOfUnity_exp_zpow (N : ℕ) [NeZero N] :
    Function.Surjective fun k : ℤ ↦
      (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).toRootsOfUnity ^ k := by
  intro ζ
  have h : IsPrimitiveRoot
      ((Complex.isPrimitiveRoot_exp N (NeZero.ne N)).toRootsOfUnity : ℂˣ) N :=
    IsPrimitiveRoot.coe_units_iff.1 (by
      rw [IsPrimitiveRoot.val_toRootsOfUnity_coe]
      exact Complex.isPrimitiveRoot_exp N (NeZero.ne N))
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (h.zpowers_eq.ge ζ.property)
  exact ⟨k, Subtype.ext ((Subgroup.coe_zpow _ _ _).trans hk)⟩

/-- The map `e ↦ exp(2πi * (e / h))` is injective on `{e : ℕ | e < h}`. -/
theorem injOn_exp_two_pi_I_div (h : ℕ) :
    Set.InjOn (fun e : ℕ => exp (2 * π * I * ((e : ℂ) / (h : ℂ)))) (Set.Iio h) := by
  intro a ha b hb hab
  have hh : h ≠ 0 := by have : a < h := ha; omega
  have hζ := Complex.isPrimitiveRoot_exp h hh
  dsimp only at hab
  rw [← exp_two_pi_I_div_pow, ← exp_two_pi_I_div_pow] at hab
  exact hζ.pow_inj ha hb hab

/-- Distinct natural numbers strictly less than `h` map to distinct complex roots of unity
`exp(2πi * (e / h))`. -/
theorem nodup_map_exp_two_pi_I_div {h : ℕ} {l : List ℕ} (hnd : l.Nodup)
    (hlt : ∀ e ∈ l, e < h) :
    (l.map fun e : ℕ => exp (2 * π * I * ((e : ℂ) / (h : ℂ)))).Nodup :=
  (List.nodup_map_iff_inj_on hnd).mpr fun _ ha _ hb =>
    injOn_exp_two_pi_I_div h (hlt _ ha) (hlt _ hb)

/-- `1 + exp (2 * π * I / l) ≠ 0` for `3 ≤ l`: if `exp (2 * π * I / l) = -1`, then its square
would be `1`, contradicting that it is a primitive `l`-th root of unity. -/
theorem one_add_exp_two_pi_mul_I_div_ne_zero {l : ℕ} (hl : 3 ≤ l) :
    1 + exp (2 * π * I / l) ≠ 0 := by
  intro h0
  have hζ : exp (2 * π * I / l) = -1 := eq_neg_of_add_eq_zero_right h0
  have hsq : exp (2 * π * I / l) ^ 2 = 1 := by rw [hζ, neg_one_sq]
  exact (Complex.isPrimitiveRoot_exp l (by omega)).pow_ne_one_of_pos_of_lt two_ne_zero
    (by omega) hsq

/-- There are infinitely many complex roots of unity, since `exp(2πi / (m + 1))` has order
`m + 1` for each natural number `m`. -/
theorem infinite_setOf_isOfFinOrder_complex : {z : ℂ | IsOfFinOrder z}.Infinite := by
  let ζ (m : ℕ) := Complex.exp (2 * Real.pi * Complex.I / (m + 1 : ℕ))
  have hp (m : ℕ) : IsPrimitiveRoot (ζ m) (m + 1) :=
    Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero _)
  exact (Set.infinite_range_of_injective (f := ζ) fun m k h ↦
    Nat.succ.inj ((hp m).eq_orderOf.trans (h ▸ (hp k).eq_orderOf.symm))).mono
      (by rintro _ ⟨m, rfl⟩; exact (hp m).isOfFinOrder (Nat.succ_ne_zero _))

/-! ### The complete exponential sum -/

/-- The complete exponential sum `∑_{0 ≤ b < q} e(bn/q)` is `q` if `q ∣ n` and `0` otherwise. -/
theorem sum_range_exp_two_pi_I_mul_div (q : ℕ) (n : ℤ) :
    ∑ b ∈ Finset.range q, Complex.exp (2 * π * I * ((b * n / q : ℝ) : ℂ)) =
      if (q : ℤ) ∣ n then (q : ℂ) else 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hprim := Complex.isPrimitiveRoot_exp q hq
  have hterm (b : ℕ) : Complex.exp (2 * π * I * ((b * n / q : ℝ) : ℂ)) =
      (Complex.exp (2 * π * I / q) ^ n) ^ b := by
    rw [← Complex.exp_intCast_mul, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  rw [← Fin.sum_univ_eq_sum_range (fun b ↦ (Complex.exp (2 * π * I / q) ^ n) ^ b),
    hprim.sum_zpow_pow_eq]

end TauCeti
