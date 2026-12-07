/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Powers and compatibility of the complex roots of unity `exp(2πi / m)`

Mathlib's `Complex.isPrimitiveRoot_exp` says that `exp(2πi / m)` is a primitive `m`-th root of
unity. This file records its `e`-th power `exp(2πi * (e / d))`, compatibility along divisibility
(`exp(2πi / m) ^ (m / n) = exp(2πi / n)` for `n ∣ m` with `m ≠ 0`), and injectivity on natural
numbers strictly less than `h`.

## Main results

* `TauCeti.exp_two_pi_I_div_pow`: `exp(2πi / d) ^ e = exp(2πi * (e / d))`.
* `Nat.exp_neg_two_pi_I_mul_sub_div`: complementary phases agree by periodicity.
* `Nat.exp_two_pi_I_div_pow_mul_sub`: a root power at a complementary residue.
* `Finset.sum_exp_neg_add_sum_exp_neg_sub_eq_sum_cos`: pair complementary Fourier phases
  with arbitrary shared complex weights.
* `TauCeti.exp_two_pi_I_div_pow_div`: `exp(2πi / m) ^ (m / n) = exp(2πi / n)` for `n ∣ m`,
  `m ≠ 0`.
* `TauCeti.injOn_exp_two_pi_I_div`: `e ↦ exp(2πi * (e / h))` is injective on `Set.Iio h`.
* `TauCeti.nodup_map_exp_two_pi_I_div`: distinct natural numbers strictly below `h` map to
  distinct complex roots of unity `exp(2πi * (e / h))`.
* `TauCeti.one_add_exp_two_pi_mul_I_div_ne_zero`: `1 + exp(2πi / l) ≠ 0` for `3 ≤ l`.
-/

public section

open Complex Real

namespace TauCeti

/-- The `e`-th power of `exp(2πi / d)` is `exp(2πi * (e / d))`. -/
theorem exp_two_pi_I_div_pow (d : ℂ) (e : ℕ) :
    exp (2 * π * I / d) ^ e = exp (2 * π * I * (e / d)) := by
  rw [← Complex.exp_natCast_mul, mul_div_left_comm]

end TauCeti

namespace Nat

/-- The complementary exponentials agree for every complex `p`. When `q ≠ 0`, their
exponents differ by `-2πik`; at `q = 0`, both exponentials are one. -/
theorem exp_neg_two_pi_I_mul_sub_div (q k : ℕ) (p : ℂ) :
    exp (-(2 * π * I * k * ((q : ℂ) - p) / q)) = exp (2 * π * I * k * p / q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  calc _ = exp (2 * π * I * k * p / q + ((-k : ℤ) : ℂ) * (2 * π * I)) := by
          congr 1
          push_cast
          field_simp
          ring
    _ = _ := Complex.exp_periodic.int_mul (-k) _

/-- A power indexed by the complementary residue has the negative rational phase. -/
theorem exp_two_pi_I_div_pow_mul_sub (q k p : ℕ) (hpq : p ≤ q) :
    exp (2 * π * I / q) ^ (k * (q - p)) = exp (-(2 * π * I * k * p / q)) := by
  rw [TauCeti.exp_two_pi_I_div_pow]
  have h := exp_neg_two_pi_I_mul_sub_div q k p
  rw [Complex.exp_neg] at h
  apply inv_injective
  calc _ = (exp (2 * π * I * k * ((q : ℂ) - p) / q))⁻¹ := by
          congr 2
          push_cast [Nat.cast_sub hpq]
          ring
    _ = _ := by rw [h, Complex.exp_neg, inv_inv]

end Nat

namespace Finset

/-- Pairing complementary Fourier phases with the same complex weights gives a
cosine-weighted sum, for any finite set of natural frequencies and real `p`. -/
theorem sum_exp_neg_add_sum_exp_neg_sub_eq_sum_cos (s : Finset ℕ) (q : ℕ) (p : ℝ)
    (w : ℕ → ℂ) :
    ∑ k ∈ s, exp (-(2 * π * I * k * p / q)) * w k +
      ∑ k ∈ s, exp (-(2 * π * I * k * ((q : ℂ) - p) / q)) * w k =
        ∑ k ∈ s, ((2 * Real.cos (2 * π * k * p / q) : ℝ) : ℂ) * w k := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← add_mul, Nat.exp_neg_two_pi_I_mul_sub_div, ofReal_mul, ofReal_cos,
    ofReal_ofNat, two_cos, add_comm]
  push_cast
  ring_nf

end Finset

namespace TauCeti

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

end TauCeti
