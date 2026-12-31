/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# `t`-adic sums of linear maps into a power series ring

Let `R` be a ring with a `k`-module structure, for instance a `k`-algebra, and `fₙ : M → R⟦t⟧` a
sequence of `k`-linear maps. If `fₙ` has values in `(t ^ n)`, the series `∑ fₙ` converges
`t`-adically, and its sum is again `k`-linear. The sum `PowerSeries.adicSum` is defined without a
convergence hypothesis, reading the `m`-th coefficient from the partial sum up to `n = m`, and
agrees with the partial sum `∑_{n < N} fₙ` modulo `t ^ N` when the hypothesis holds. If `fₙ` has
values in `(t ^ e n)` for a monotone sequence `e n ≥ n`, the agreement is modulo `t ^ e N`. The sum
of a sequence `dₙ` of power series is the special case `PowerSeries.adicSeriesSum`.

## Main declarations

* `PowerSeries.adicSum`: the `t`-adic sum of a sequence of linear maps.
* `PowerSeries.coeff_adicSum_apply`: its coefficients, with the constant coefficient in
  `PowerSeries.constantCoeff_adicSum_apply`.
* `PowerSeries.X_pow_dvd_adicSum_apply_sub`: the convergence of the partial sums.
* `PowerSeries.X_pow_dvd_adicSum_apply_sub_of_monotone`: the same with a faster rate.
* `PowerSeries.adicSeriesSum`: the `t`-adic sum of a sequence of power series, with
  `PowerSeries.coeff_adicSeriesSum`, `PowerSeries.X_pow_dvd_adicSeriesSum_sub` and
  `PowerSeries.X_pow_dvd_adicSeriesSum_sub_of_monotone`. The value of `PowerSeries.adicSum` at `x`
  is the sum of the values at `x` (`PowerSeries.adicSum_apply_eq_adicSeriesSum`).
-/

public section

open Finset

namespace PowerSeries

variable {k M R : Type*} [Semiring k] [AddCommMonoid M] [Module k M]

section Semiring

variable [Semiring R] [Module k R]

/-- The **`t`-adic sum** of a sequence of linear maps `fₙ : M → R⟦t⟧`, taking its `m`-th coefficient
from the partial sum up to `n = m`. When `fₙ` has values in `(t ^ n)` this is the limit of the
partial sums (`PowerSeries.X_pow_dvd_adicSum_apply_sub`). -/
noncomputable def adicSum (f : ℕ → M →ₗ[k] R⟦X⟧) : M →ₗ[k] R⟦X⟧ where
  toFun x := PowerSeries.mk fun m => coeff m (∑ n ∈ range (m + 1), f n x)
  map_add' a b := by ext m; simp [sum_add_distrib]
  map_smul' r a := by ext m; simp [smul_sum]

/-- The `m`-th coefficient of the `t`-adic sum `∑ fₙ` is that of the partial sum `∑_{n ≤ m} fₙ`. -/
@[simp]
theorem coeff_adicSum_apply (f : ℕ → M →ₗ[k] R⟦X⟧) (m : ℕ) (x : M) :
    coeff m (adicSum f x) = coeff m (∑ n ∈ range (m + 1), f n x) := by
  simp [adicSum]

/-- The constant coefficient of the `t`-adic sum `∑ fₙ` is that of `f₀`. -/
@[simp]
theorem constantCoeff_adicSum_apply (f : ℕ → M →ₗ[k] R⟦X⟧) (x : M) :
    constantCoeff (adicSum f x) = constantCoeff (f 0 x) := by
  simpa only [zero_add, sum_range_one, coeff_zero_eq_constantCoeff_apply] using
    coeff_adicSum_apply f 0 x

/-- The `t`-adic sum `∑ dₙ` of a sequence of power series, taking its `m`-th coefficient from the
partial sum up to `n = m`. -/
noncomputable def adicSeriesSum (d : ℕ → R⟦X⟧) : R⟦X⟧ :=
  adicSum (fun n ↦ LinearMap.toSpanSingleton R R⟦X⟧ (d n)) 1

/-- The `m`-th coefficient of the `t`-adic sum `∑ dₙ` is that of the partial sum `∑_{n ≤ m} dₙ`. -/
@[simp]
theorem coeff_adicSeriesSum (d : ℕ → R⟦X⟧) (m : ℕ) :
    coeff m (adicSeriesSum d) = coeff m (∑ n ∈ range (m + 1), d n) := by
  simp only [adicSeriesSum, coeff_adicSum_apply, LinearMap.toSpanSingleton_apply, one_smul]

/-- The constant coefficient of the `t`-adic sum `∑ dₙ` is that of `d₀`. -/
@[simp]
theorem constantCoeff_adicSeriesSum (d : ℕ → R⟦X⟧) :
    constantCoeff (adicSeriesSum d) = constantCoeff (d 0) := by
  simp only [adicSeriesSum, constantCoeff_adicSum_apply, LinearMap.toSpanSingleton_apply, one_smul]

/-- The value of the `t`-adic sum `∑ fₙ` of linear maps at `x` is the `t`-adic sum of the power series
`fₙ x`. -/
theorem adicSum_apply_eq_adicSeriesSum (f : ℕ → M →ₗ[k] R⟦X⟧) (x : M) :
    adicSum f x = adicSeriesSum fun n ↦ f n x := by
  ext m
  rw [coeff_adicSum_apply, coeff_adicSeriesSum]

end Semiring

/-- **Convergence of the `t`-adic sum, with a rate.** If `fₙ` has values in `(t ^ e n)`, for a
monotone sequence `e` with `n ≤ e n`, then `∑ fₙ` agrees with the partial sum `∑_{n < N} fₙ` modulo
`t ^ e N`. -/
theorem X_pow_dvd_adicSum_apply_sub_of_monotone [Ring R] [Module k R] {f : ℕ → M →ₗ[k] R⟦X⟧}
    {e : ℕ → ℕ} (he : Monotone e) (hle : ∀ n, n ≤ e n) (hf : ∀ n x, X ^ e n ∣ f n x) (N : ℕ)
    (x : M) : X ^ e N ∣ adicSum f x - ∑ n ∈ range N, f n x := by
  refine X_pow_dvd_iff.2 fun m hm => ?_
  have hzero {n : ℕ} (hn : m < e n) : coeff m (f n x) = 0 := X_pow_dvd_iff.1 (hf n x) m hn
  -- In both partial sums the terms `fₙ` with `m < e n` do not contribute to the coefficient.
  rw [map_sub, coeff_adicSum_apply, sub_eq_zero, map_sum, map_sum]
  rcases le_total (m + 1) N with h | h
  · refine sum_subset (range_subset_range.2 h) fun n _ hn => hzero ?_
    exact (Nat.lt_of_succ_le (not_lt.1 (mt mem_range.2 hn))).trans_le (hle n)
  · refine (sum_subset (range_subset_range.2 h) fun n _ hn => hzero ?_).symm
    exact hm.trans_le (he (not_lt.1 (mt mem_range.2 hn)))

/-- **Convergence of the `t`-adic sum.** If `fₙ` has values in `(t ^ n)`, then `∑ fₙ` agrees with
the partial sum `∑_{n < N} fₙ` modulo `t ^ N`. -/
theorem X_pow_dvd_adicSum_apply_sub [Ring R] [Module k R] {f : ℕ → M →ₗ[k] R⟦X⟧}
    (hf : ∀ n x, X ^ n ∣ f n x) (N : ℕ) (x : M) : X ^ N ∣ adicSum f x - ∑ n ∈ range N, f n x :=
  X_pow_dvd_adicSum_apply_sub_of_monotone monotone_id (fun _ => le_rfl) hf N x

/-- If `t ^ e n` divides `dₙ`, for a monotone sequence `e` with `n ≤ e n`, then the `t`-adic sum
`∑ dₙ` agrees with the partial sum `∑_{n < N} dₙ` modulo `t ^ e N`. -/
theorem X_pow_dvd_adicSeriesSum_sub_of_monotone [Ring R] {d : ℕ → R⟦X⟧} {e : ℕ → ℕ}
    (he : Monotone e) (hle : ∀ n, n ≤ e n) (hd : ∀ n, X ^ e n ∣ d n) (N : ℕ) :
    X ^ e N ∣ adicSeriesSum d - ∑ n ∈ range N, d n := by
  simpa only [adicSeriesSum, LinearMap.toSpanSingleton_apply, one_smul] using
    X_pow_dvd_adicSum_apply_sub_of_monotone (f := fun n ↦ LinearMap.toSpanSingleton R R⟦X⟧ (d n))
      he hle (fun n x ↦ X_pow_dvd_iff.2 fun m hm ↦ by
        rw [LinearMap.toSpanSingleton_apply, coeff_smul, X_pow_dvd_iff.1 (hd n) m hm,
          smul_zero]) N 1

/-- If `t ^ n` divides `dₙ`, then the `t`-adic sum `∑ dₙ` agrees with the partial sum `∑_{n < N} dₙ`
modulo `t ^ N`. -/
theorem X_pow_dvd_adicSeriesSum_sub [Ring R] {d : ℕ → R⟦X⟧} (hd : ∀ n, X ^ n ∣ d n) (N : ℕ) :
    X ^ N ∣ adicSeriesSum d - ∑ n ∈ range N, d n :=
  X_pow_dvd_adicSeriesSum_sub_of_monotone monotone_id (fun _ ↦ le_rfl) hd N

end PowerSeries
