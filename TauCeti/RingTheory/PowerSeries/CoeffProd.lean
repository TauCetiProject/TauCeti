/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import TauCeti.RingTheory.PowerSeries.Basic

import Mathlib.Tactic

/-!
# Splitting coefficients of products of power series

This file separates the term containing the current coefficient from the strictly lower terms in
a Cauchy product.
-/

public noncomputable section

open scoped BigOperators

namespace PowerSeries

variable {R : Type*} [Semiring R]

/-- The finite part of a Cauchy product whose second coefficient has index strictly below `n`. -/
def lowerConvolution (a : R⟦X⟧) (c : ℕ → R) (n : ℕ) : R :=
  ∑ m ∈ Finset.range n, coeff (n - m) a * c m

/-- The range-sum formula defining the strictly lower convolution. -/
theorem lowerConvolution_eq_sum (a : R⟦X⟧) (c : ℕ → R) (n : ℕ) :
    lowerConvolution a c n = ∑ m ∈ Finset.range n, coeff (n - m) a * c m := by
  rfl

/-- The lower convolution depends only on entries of the coefficient sequence below `n`. -/
theorem lowerConvolution_congr {a : R⟦X⟧} {c d : ℕ → R} {n : ℕ}
    (h : ∀ m < n, c m = d m) : lowerConvolution a c n = lowerConvolution a d n := by
  apply Finset.sum_congr rfl
  intro m hm
  rw [h m (Finset.mem_range.mp hm)]

/-- The lower convolution at index zero is empty. -/
@[simp]
theorem lowerConvolution_zero (a : R⟦X⟧) (c : ℕ → R) : lowerConvolution a c 0 = 0 := by
  simp [lowerConvolution]

/-- At index one the lower convolution has its single possible term. -/
@[simp]
theorem lowerConvolution_one (a : R⟦X⟧) (c : ℕ → R) :
    lowerConvolution a c 1 = coeff 1 a * c 0 := by
  simp [lowerConvolution]

end PowerSeries
