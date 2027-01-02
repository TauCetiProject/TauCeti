/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Power series over a trivial square-zero extension

Let `R ⊕ M` be the trivial square-zero extension (`TrivSqZeroExt R M`) of a semiring `R` by a
bimodule `M`. A power series over `R ⊕ M` has coefficients in `M` when the `R`-component of each of
its coefficients vanishes. Since `M * M = 0`, the product of two such series is zero; and the
derivative of such a series is again one.

## Main results

* `PowerSeries.mul_eq_zero_of_fst_coeff_eq_zero`: two series with coefficients in `M` have product
  zero.
* `PowerSeries.fst_coeff_derivative`: the derivative of a series with coefficients in `M` has
  coefficients in `M`.
-/

public section

open TrivSqZeroExt

namespace PowerSeries

/-- The product of two series over `R ⊕ M` whose coefficients have zero `R`-component vanishes,
since `M * M = 0` in `R ⊕ M`. -/
theorem mul_eq_zero_of_fst_coeff_eq_zero {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] {p q : PowerSeries (TrivSqZeroExt R M)}
    (hp : ∀ n, (coeff n p).fst = 0) (hq : ∀ n, (coeff n q).fst = 0) : p * q = 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_mul, map_zero]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  ext <;> simp [hp, hq]

/-- The derivative of a series over `R ⊕ M` with coefficients in `M` has coefficients in `M`. -/
theorem fst_coeff_derivative {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] {p : PowerSeries (TrivSqZeroExt R M)}
    (hp : ∀ n, (coeff n p).fst = 0) (n : ℕ) : (coeff n (derivative p)).fst = 0 := by
  rw [coeff_derivative, fst_mul, hp, zero_mul]

end PowerSeries
