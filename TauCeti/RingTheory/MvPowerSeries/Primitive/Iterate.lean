/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.Primitive.Basic
public import TauCeti.RingTheory.MvPowerSeries.VariableProjection

/-!
# Iterated primitives of partial derivatives

Iterating the formal primitive in one variable gives the canonical solution of
`∂ᵢᵏ g = f` with the first `k` coefficients in that variable set to zero. In particular,
integrating back after differentiating is a support projection. This makes it possible to
test whether a solution exists in a space of series with coefficient decay.
-/

public section

namespace MvPowerSeries

variable {σ R : Type*} [CommSemiring R] [Algebra ℚ R]

/-- Integrating back after `k` partial derivatives drops precisely the terms of degree
less than `k` in the chosen variable. -/
theorem iterate_primitive_iterate_pderiv (i : σ) (k : ℕ) (f : MvPowerSeries σ R) :
    (primitive i)^[k] ((pderiv i)^[k] f) = filterSupport {t | k ≤ t i} f := by
  classical
  induction k generalizing f with
  | zero =>
    ext t
    simp [coeff_filterSupport]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih]
    ext t
    by_cases h : t i = 0
    · simp [coeff_filterSupport, h]
    obtain ⟨t, rfl⟩ : ∃ u, t = u + Finsupp.single i 1 :=
      ⟨_, (Finsupp.sub_add_single_one_cancel h).symm⟩
    rw [coeff_add_single_primitive, coeff_filterSupport, coeff_filterSupport]
    simp only [Set.mem_ofPred_eq, add_apply, Finsupp.single_eq_same, add_le_add_iff_right]
    split
    · rw [← coeff_add_single_primitive, coeff_primitive_pderiv, ite_eq_right h]
    · exact smul_zero _

end MvPowerSeries
