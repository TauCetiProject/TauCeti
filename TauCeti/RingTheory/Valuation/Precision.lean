/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic

/-!
# Precision of the field operations for a valuation

Let `v` be a valuation and let `c` be an approximation of `x` with `v (x - c) ≤ γ`. This file bounds
the error of the approximations obtained from `c` by the field operations: a product is known up to
`max (v x * δ) (γ * v d)`, an inverse up to `γ / v c ^ 2` when `γ < v c`, and a quotient up to
`max (v x * (δ / v d ^ 2)) (γ / v d)` when `δ < v d`. Here `d` approximates `y` up to `δ`.

For a valuation with values in `ℤᵐ⁰`, the *order* `ord x` is the integer with
`v x = WithZero.exp (-ord x)` when `v x ≠ 0`, and it is infinite when `v x = 0`. The second case
contains `x = 0`, and also the nonzero elements of the support of `v` when the support is not
trivial. So `v x ≤ WithZero.exp (-s)` says that `x` has order at least `s`, and
`v (x - c) ≤ WithZero.exp (-N)` says that `x` is known up to absolute precision `N`, that is,
`ord (x - c) ≥ N`. An element of infinite order has order at least every integer, and `c = x` has
every precision. Precisions may be negative. No normalization of `v` is assumed. For example, for
the normalized valuation of a finite extension of `ℚ_[p]`, for which a uniformizer has order `1`,
the order of `p` is the ramification index `e` of the extension.

## Main results

* `Valuation.map_mul_sub_mul_le`, `Valuation.map_inv_sub_inv_le`, `Valuation.map_div_sub_div_le`:
  the errors of products, inverses and quotients.
* `Valuation.map_mul_sub_mul_lt_one`, `Valuation.map_inv_sub_inv_lt_one`: congruences modulo
  `v < 1` multiply between integral elements and invert at units.
* `Valuation.map_add_sub_add_le_exp`, `Valuation.map_mul_sub_mul_le_exp`: sums have precision
  `min N M`, and products have precision `min (N + b) (M + a)`.
* `Valuation.map_le_exp_of_map_sub_le_exp`: a lower bound for the order from an approximation.
* `Valuation.map_eq_exp_of_map_sub_le_exp`: an approximation of order `s` with precision above
  `s` determines the order.
* `Valuation.map_inv_sub_inv_le_exp`: an inverse has precision `N - 2 * s`, for an
  approximation of order `s < N`.
* `Valuation.map_sum_mul_sub_sum_mul_le_exp`: linear combinations with exact coefficients.
* `Valuation.map_div_sub_div_le_exp`: a quotient has precision `min (N - s) (M + a - 2 * s)`, for a
  numerator of order at least `a` and a denominator whose approximation has order `s < M`.
* `Valuation.map_div_sub_div_le_exp_of_pivot`: a quotient by a pivot of minimal order `s` has
  precision `m` when both terms are known to precision `m + s` and the denominator to a precision
  above `s`.
-/

public section

open WithZero

namespace Valuation

section Ring

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀)

/-- The error of a product: if `c` and `d` approximate `x` and `y` up to `γ` and `δ`, then `c * d`
approximates `x * y` up to `max (v x * δ) (γ * v d)`. -/
theorem map_mul_sub_mul_le {x y c d : R} {γ δ : Γ₀} (hx : v (x - c) ≤ γ) (hy : v (y - d) ≤ δ) :
    v (x * y - c * d) ≤ max (v x * δ) (γ * v d) := by
  have h : x * y - c * d = x * (y - d) + (x - c) * d := by
    rw [mul_sub, sub_mul, sub_add_sub_cancel]
  rw [h]
  refine (v.map_add _ _).trans (max_le_max ?_ ?_) <;> rw [map_mul] <;> gcongr

/-- Congruences modulo `v < 1` between integral elements multiply: if `x ≡ c` and `y ≡ d` with `c`
and `d` integral, then `x * y ≡ c * d`. -/
theorem map_mul_sub_mul_lt_one {x y c d : R} (hx : v (x - c) < 1)
    (hy : v (y - d) < 1) (hc : v c ≤ 1) (hd : v d ≤ 1) : v (x * y - c * d) < 1 := by
  have hvx : v x ≤ 1 := by simpa using v.map_add_le hx.le hc
  exact (v.map_mul_sub_mul_le le_rfl le_rfl).trans_lt
    (max_lt ((mul_le_of_le_one_left' hvx).trans_lt hy) ((mul_le_of_le_one_right' hd).trans_lt hx))

end Ring

section DivisionRing

variable {K Γ₀ : Type*} [DivisionRing K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- The error of an inverse: if `c` approximates `x` up to `γ < v c`, then `c⁻¹` approximates `x⁻¹`
up to `γ / v c ^ 2`. -/
theorem map_inv_sub_inv_le {x c : K} {γ : Γ₀} (hx : v (x - c) ≤ γ) (hγ : γ < v c) :
    v (x⁻¹ - c⁻¹) ≤ γ / v c ^ 2 := by
  have hvx : v x = v c := v.map_eq_of_sub_lt (hx.trans_lt hγ)
  have hc : v c ≠ 0 := (zero_le.trans_lt hγ).ne'
  have hc0 : c ≠ 0 := (v.ne_zero_iff).mp hc
  have hx0 : x ≠ 0 := (v.ne_zero_iff).mp (hvx ▸ hc)
  calc v (x⁻¹ - c⁻¹) = (v x)⁻¹ * v (c - x) * (v c)⁻¹ := by
        rw [inv_sub_inv' hx0 hc0, map_mul, map_mul, map_inv₀, map_inv₀]
    _ = v (x - c) / v c ^ 2 := by
        rw [hvx, v.map_sub_swap c x, pow_two, div_eq_mul_inv, mul_inv]
        ac_rfl
    _ ≤ γ / v c ^ 2 := by
        gcongr
        exact zero_le

/-- Congruences modulo `v < 1` to units invert: if `x ≡ c` with `v c = 1`, then `x⁻¹ ≡ c⁻¹`. -/
theorem map_inv_sub_inv_lt_one {x c : K} (hx : v (x - c) < 1) (hc : v c = 1) :
    v (x⁻¹ - c⁻¹) < 1 := by
  refine (v.map_inv_sub_inv_le le_rfl (hx.trans_eq hc.symm)).trans_lt ?_
  rwa [hc, one_pow, div_one]

/-- The error of a quotient: if `c` and `d` approximate `x` and `y` up to `γ` and `δ < v d`, then
`c / d` approximates `x / y` up to `max (v x * (δ / v d ^ 2)) (γ / v d)`. -/
theorem map_div_sub_div_le {x y c d : K} {γ δ : Γ₀} (hx : v (x - c) ≤ γ) (hy : v (y - d) ≤ δ)
    (hδ : δ < v d) : v (x / y - c / d) ≤ max (v x * (δ / v d ^ 2)) (γ / v d) := by
  simpa only [div_eq_mul_inv, map_inv₀] using
    v.map_mul_sub_mul_le hx (v.map_inv_sub_inv_le hy hδ)

end DivisionRing

section Exp

variable {R : Type*} [Ring R] (v : Valuation R ℤᵐ⁰)

/-- A sum has precision `min N M` when its terms have precisions `N` and `M`. -/
theorem map_add_sub_add_le_exp {x y c d : R} {N M : ℤ} (hx : v (x - c) ≤ exp (-N))
    (hy : v (y - d) ≤ exp (-M)) : v (x + y - (c + d)) ≤ exp (-min N M) := by
  rw [add_sub_add_comm]
  exact v.map_add_le (hx.trans (exp_le_exp.mpr (by omega))) (hy.trans (exp_le_exp.mpr (by omega)))

/-- A lower bound for the order of `x` from its approximation `c`: if `c` has order at least `s` and
`x` is known to precision `N`, then `x` has order at least `min s N`. For `c = 0` this holds with
every `s`, so `x` has order at least `N`. -/
theorem map_le_exp_of_map_sub_le_exp {x c : R} {N s : ℤ} (hx : v (x - c) ≤ exp (-N))
    (hc : v c ≤ exp (-s)) : v x ≤ exp (-min s N) := by
  rw [← sub_add_cancel x c]
  exact v.map_add_le (hx.trans (exp_le_exp.mpr (by omega))) (hc.trans (exp_le_exp.mpr (by omega)))

/-- A product has precision `min (N + b) (M + a)` when its factors have precisions `N` and `M`, the
first factor has order at least `a`, and the approximation of the second has order at least `b`. -/
theorem map_mul_sub_mul_le_exp {x y c d : R} {N M a b : ℤ} (hx : v (x - c) ≤ exp (-N))
    (hy : v (y - d) ≤ exp (-M)) (ha : v x ≤ exp (-a)) (hb : v d ≤ exp (-b)) :
    v (x * y - c * d) ≤ exp (-min (N + b) (M + a)) := by
  refine (v.map_mul_sub_mul_le hx hy).trans (max_le ?_ ?_)
  · calc v x * exp (-M) ≤ exp (-a) * exp (-M) := by gcongr
      _ ≤ exp (-min (N + b) (M + a)) := by rw [← exp_add, exp_le_exp]; omega
  · calc exp (-N) * v d ≤ exp (-N) * exp (-b) := by gcongr
      _ ≤ exp (-min (N + b) (M + a)) := by rw [← exp_add, exp_le_exp]; omega

/-- A linear combination with exact coefficients `u j` has precision `m` when
`m ≤ N j + o j` for every nonzero coefficient, where `N j` is the precision of the `j`-th term and
`u j` has order at least `o j`. Zero coefficients impose no condition. -/
theorem map_sum_mul_sub_sum_mul_le_exp {ι : Type*} {s : Finset ι} {u x c : ι → R} {N o : ι → ℤ}
    {m : ℤ} (hx : ∀ j ∈ s, u j ≠ 0 → v (x j - c j) ≤ exp (-N j))
    (hu : ∀ j ∈ s, u j ≠ 0 → v (u j) ≤ exp (-o j)) (hm : ∀ j ∈ s, u j ≠ 0 → m ≤ N j + o j) :
    v (∑ j ∈ s, u j * x j - ∑ j ∈ s, u j * c j) ≤ exp (-m) := by
  rw [← Finset.sum_sub_distrib]
  refine v.map_sum_le fun j hj ↦ ?_
  rw [← mul_sub, map_mul]
  by_cases h : u j = 0
  · simp [h]
  · refine (mul_le_mul' (hu j hj h) (hx j hj h)).trans ?_
    rw [← exp_add, exp_le_exp]
    linarith [hm j hj h]

/-- If `c` has order `s` and approximates `x` to a precision `N > s`, then `x` has order `s`. -/
theorem map_eq_exp_of_map_sub_le_exp {x c : R} {N s : ℤ} (hx : v (x - c) ≤ exp (-N))
    (hc : v c = exp (-s)) (hs : s < N) : v x = exp (-s) :=
  (v.map_eq_of_sub_lt (hx.trans_lt (by rw [hc, exp_lt_exp]; omega))).trans hc

variable {K : Type*} [DivisionRing K] (w : Valuation K ℤᵐ⁰)

/-- An inverse has precision `N - 2 * s` when `x` has precision `N` and its approximation has
order `s < N`. -/
theorem map_inv_sub_inv_le_exp {x c : K} {N s : ℤ} (hx : w (x - c) ≤ exp (-N))
    (hc : w c = exp (-s)) (hs : s < N) : w (x⁻¹ - c⁻¹) ≤ exp (-(N - 2 * s)) := by
  refine (w.map_inv_sub_inv_le hx (by rw [hc, exp_lt_exp]; omega)).trans_eq ?_
  rw [hc, pow_two, ← exp_add, ← exp_sub]
  congr 1
  ring

/-- A quotient has precision `min (N - s) (M + a - 2 * s)` when `x` has precision `N` and order at
least `a`, and `y` has precision `M` and an approximation of order `s < M`. -/
theorem map_div_sub_div_le_exp {x y c d : K} {N M a s : ℤ} (hx : w (x - c) ≤ exp (-N))
    (hy : w (y - d) ≤ exp (-M)) (ha : w x ≤ exp (-a)) (hd : w d = exp (-s)) (hs : s < M) :
    w (x / y - c / d) ≤ exp (-min (N - s) (M + a - 2 * s)) := by
  have h := w.map_mul_sub_mul_le_exp hx (w.map_inv_sub_inv_le_exp hy hd hs) ha
    (b := -s) (by rw [map_inv₀, hd, ← exp_neg])
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.trans (exp_le_exp.mpr (by omega))

/-- **Precision of a quotient by a pivot.** Let `y` have an approximation `d` of order `s`, and
let `x` have order at least `s`. If `x` and `y` are known to precision `m + s`, and `y` to a
precision `M > s`, then `x / y` is known to precision `m`. -/
theorem map_div_sub_div_le_exp_of_pivot {x y c d : K} {m M s : ℤ}
    (hx : w (x - c) ≤ exp (-(m + s))) (hy : w (y - d) ≤ exp (-M)) (hM : m + s ≤ M)
    (hd : w d = exp (-s)) (hs : s < M) (hxs : w x ≤ exp (-s)) :
    w (x / y - c / d) ≤ exp (-m) :=
  (w.map_div_sub_div_le_exp hx hy hxs hd hs).trans (exp_le_exp.mpr (by omega))

-- If `π` has order `2`, then multiplication by `π` gains precision `2`, and division by `π` loses
-- precision `2`. This is the case of `π = p` in an extension of `ℚ_[p]` with ramification index
-- `2`, for the normalized valuation, for which a uniformizer has order `1`.
example {π x c : K} {N : ℤ} (hπ : w π = exp (-2)) (hx : w (x - c) ≤ exp (-N)) :
    w (π * x - π * c) ≤ exp (-(N + 2)) ∧ w (x / π - c / π) ≤ exp (-(N - 2)) := by
  rw [← mul_sub, ← sub_div, map_mul, map_div₀, hπ]
  constructor
  · calc exp (-2) * w (x - c) ≤ exp (-2) * exp (-N) := by gcongr
      _ = exp (-(N + 2)) := by rw [← exp_add]; congr 1; ring
  · calc w (x - c) / exp (-2) ≤ exp (-N) / exp (-2) := by
          gcongr
          exact zero_le
      _ = exp (-(N - 2)) := by rw [← exp_sub]; congr 1; ring

end Exp

end Valuation

end
