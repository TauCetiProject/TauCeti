/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Semiconjugacy by a power series

Let `R` be a semiring, not necessarily commutative, and let `Z` be a power series over `R` in
variables `Xᵢ` that commute with `R`. This file writes the relation
`Z (a + b Xᵢ) = (a + b' Xᵢ) Z` as relations between the coefficients of `Z`.

## Main results

* `MvPowerSeries.semiconjBy_C_add_monomial_iff`: the relation in terms of coefficients.
-/

public section

namespace MvPowerSeries

/-- `Z (a + b Xᵢ) = (a + b' Xᵢ) Z` holds if and only if `a` commutes with the coefficients of `Z`
in which `Xᵢ` does not occur, and `Z_(ν + eᵢ) a + Z_ν b = a Z_(ν + eᵢ) + b' Z_ν` for all `ν`. -/
theorem semiconjBy_C_add_monomial_iff {ι R : Type*} [Semiring R] (Z : MvPowerSeries ι R)
    (a b b' : R) (i : ι) :
    SemiconjBy Z (C a + monomial (Finsupp.single i 1) b)
        (C a + monomial (Finsupp.single i 1) b') ↔
      (∀ ν, ν i = 0 → Commute a (coeff ν Z)) ∧
        ∀ ν, coeff (ν + Finsupp.single i 1) Z * a + coeff ν Z * b =
          a * coeff (ν + Finsupp.single i 1) Z + b' * coeff ν Z := by
  classical
  have hle (ν : ι →₀ ℕ) : Finsupp.single i 1 ≤ ν ↔ ν i ≠ 0 := by
    rw [Finsupp.single_le_iff, Nat.one_le_iff_ne_zero]
  rw [SemiconjBy, MvPowerSeries.ext_iff]
  simp only [mul_add, add_mul, map_add, coeff_mul_C, coeff_C_mul, coeff_mul_monomial,
    coeff_monomial_mul, hle]
  refine ⟨fun h => ⟨fun ν hν => ?_, fun ν => ?_⟩, fun h ν => ?_⟩
  · have := h ν
    simp only [hν, ne_eq, not_true_eq_false, ite_false, add_zero] at this
    exact this.symm
  · have h1 : (ν + Finsupp.single i 1 : ι →₀ ℕ) i ≠ 0 := (hle _).1 le_add_self
    have := h (ν + Finsupp.single i 1)
    rwa [ite_eq_left h1, ite_eq_left h1, add_tsub_cancel_right] at this
  · by_cases hν : ν i = 0
    · simpa [hν] using (h.1 ν hν).eq.symm
    · have := h.2 (ν - Finsupp.single i 1)
      rw [tsub_add_cancel_of_le ((hle ν).2 hν)] at this
      simpa [hν] using this

end MvPowerSeries
