/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HahnSeries.Multiplication

/-!
# Monomial Hahn series that are not zero divisors

Multiplication by the monomial `single a r` shifts the exponents by `a` and multiplies every
coefficient by `r`. So `single a r` is not a zero divisor in `R⟦Γ⟧` exactly when `r` is not a zero
divisor in `R` (`HahnSeries.single_mem_nonZeroDivisors`). This applies to coefficient rings with
zero divisors, where `R⟦Γ⟧` is not a domain, and for `a = 0` it is the case of constant series.
-/

public section

open scoped nonZeroDivisors

namespace HahnSeries

variable {Γ R : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ] [Semiring R]

/-- A monomial Hahn series is a non-zero-divisor exactly when its coefficient is. The coefficients
need not commute. -/
@[simp]
theorem single_mem_nonZeroDivisors {a : Γ} {r : R} : single a r ∈ R⟦Γ⟧⁰ ↔ r ∈ R⁰ := by
  simp only [mem_nonZeroDivisors_iff]
  refine ⟨fun h ↦ ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩, fun h ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
  · exact single_eq_zero_iff.mp (h.1 (single a s) (by rw [single_mul_single, hs, map_zero]))
  · exact single_eq_zero_iff.mp (h.2 (single a s) (by rw [single_mul_single, hs, map_zero]))
  · ext g
    exact h.1 _ (by rw [← coeff_single_mul_add, hx, coeff_zero])
  · ext g
    exact h.2 _ (by rw [← coeff_mul_single_add, hx, coeff_zero])

end HahnSeries
