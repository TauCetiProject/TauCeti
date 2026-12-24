/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# `t`-adic sums of linear maps into a power series ring

Let `R` be a commutative `k`-algebra and `fₙ : M → R⟦t⟧` a sequence of `k`-linear maps. If `fₙ` has
values in `(t ^ n)`, the series `∑ fₙ` converges `t`-adically, and its sum is again `k`-linear. The
sum `PowerSeries.adicSum` is defined without a convergence hypothesis, reading the `m`-th
coefficient from the partial sum up to `n = m`, and agrees with the partial sum `∑_{n < N} fₙ`
modulo `t ^ N` when the hypothesis holds.

## Main declarations

* `PowerSeries.adicSum`: the `t`-adic sum of a sequence of linear maps.
* `PowerSeries.coeff_adicSum_apply`: its coefficients.
* `PowerSeries.X_pow_dvd_adicSum_apply_sub`: the convergence of the partial sums.
-/

public section

open Finset

namespace PowerSeries

variable {k M R : Type*} [CommSemiring k] [AddCommMonoid M] [Module k M]

section Semiring

variable [CommSemiring R] [Algebra k R]

/-- The **`t`-adic sum** of a sequence of linear maps `fₙ : M → R⟦t⟧`, taking its `m`-th coefficient
from the partial sum up to `n = m`. When `fₙ` has values in `(t ^ n)` this is the limit of the
partial sums (`PowerSeries.X_pow_dvd_adicSum_apply_sub`). -/
noncomputable def adicSum (f : ℕ → M →ₗ[k] R⟦X⟧) : M →ₗ[k] R⟦X⟧ where
  toFun x := PowerSeries.mk fun m => coeff m (∑ n ∈ range (m + 1), f n x)
  map_add' a b := by ext m; simp [sum_add_distrib]
  map_smul' r a := by ext m; simp [smul_sum]

/-- The `m`-th coefficient of the `t`-adic sum `∑ fₙ` is that of the partial sum `∑_{n ≤ m} fₙ`. -/
theorem coeff_adicSum_apply (f : ℕ → M →ₗ[k] R⟦X⟧) (m : ℕ) (x : M) :
    coeff m (adicSum f x) = coeff m (∑ n ∈ range (m + 1), f n x) := by
  simp [adicSum]

end Semiring

/-- **Convergence of the `t`-adic sum.** If `fₙ` has values in `(t ^ n)`, then `∑ fₙ` agrees with
the partial sum `∑_{n < N} fₙ` modulo `t ^ N`. -/
theorem X_pow_dvd_adicSum_apply_sub [CommRing R] [Algebra k R] {f : ℕ → M →ₗ[k] R⟦X⟧}
    (hf : ∀ n x, X ^ n ∣ f n x) (N : ℕ) (x : M) : X ^ N ∣ adicSum f x - ∑ n ∈ range N, f n x := by
  refine X_pow_dvd_iff.2 fun m hm => ?_
  rw [map_sub, coeff_adicSum_apply, ← sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hm), map_add,
    sub_add_cancel_left, neg_eq_zero, map_sum]
  exact sum_eq_zero fun n hn =>
    X_pow_dvd_iff.1 (hf n x) m (Nat.lt_of_succ_le (mem_Ico.1 hn).1)

end PowerSeries
