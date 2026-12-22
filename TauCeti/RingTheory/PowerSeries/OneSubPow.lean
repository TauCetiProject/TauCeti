/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# Quotients `(1 - q ^ r) / (1 - t ^ r)` of power series

For a power series `s = 1 + s₁ X + O(X²)` over a commutative ring, `1 - s ^ r = -r s₁ X + O(X²)`. So
for `t = 1 + t₁ X + O(X²)` with `r t₁` a unit, `1 - t ^ r` is `X` times a unit. If moreover
`q = 1 + α t₁ X + O(X²)`, the quotient `(1 - q ^ r) / (1 - t ^ r)` is a power series with the
constant term `α`. For example, over a `ℚ`-algebra and for `r ≥ 1`, the quotient
`(1 - exp (r α X)) / (1 - exp (r X))` has the constant term `α`.

## Main results

* `PowerSeries.coeff_one_one_sub_pow_of_constantCoeff_eq_one`: the linear coefficient of
  `1 - s ^ r`, for `s` with constant term `1`.
* `PowerSeries.associated_X_one_sub_pow_iff`: if `s` has constant term `1`, then `1 - s ^ r` is `X`
  times a unit if and only if `r` times the linear coefficient of `s` is a unit.
* `PowerSeries.exists_one_sub_pow_mul_eq_and_constantCoeff_eq`: the quotient
  `(1 - q ^ r) / (1 - t ^ r)` and its constant term.
-/

public section

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- The linear coefficient of `1 - s ^ r` is `-r` times that of `s`, for a power series `s` with
constant term `1`. -/
theorem coeff_one_one_sub_pow_of_constantCoeff_eq_one {s : R⟦X⟧} (hs : constantCoeff s = 1)
    (r : ℕ) :
    coeff 1 (1 - s ^ r) = -(r * coeff 1 s) := by
  simp [coeff_one_pow, coeff_one, hs]

/-- For a power series `s` with constant term `1`, the power series `1 - s ^ r` is `X` times a unit
if and only if `r` times the linear coefficient of `s` is a unit. -/
theorem associated_X_one_sub_pow_iff {s : R⟦X⟧} (hs : constantCoeff s = 1) {r : ℕ} :
    Associated X (1 - s ^ r) ↔ IsUnit (r * coeff 1 s) := by
  simp [associated_X_iff, coeff_one_one_sub_pow_of_constantCoeff_eq_one, hs]

/-- **The quotient `(1 - q ^ r) / (1 - t ^ r)` of power series**: let `q` and `t` have constant term
`1`, let the linear coefficient of `q` be `α` times that of `t`, and let `r` times the linear
coefficient of `t` be a unit. Then `1 - t ^ r` divides `1 - q ^ r`, with a quotient whose constant
term is `α`. -/
theorem exists_one_sub_pow_mul_eq_and_constantCoeff_eq {q t : R⟦X⟧} {α : R}
    (hq₀ : constantCoeff q = 1) (ht₀ : constantCoeff t = 1) (hq₁ : coeff 1 q = α * coeff 1 t)
    {r : ℕ} (hr : IsUnit (r * coeff 1 t)) :
    ∃ w : R⟦X⟧, (1 - t ^ r) * w = 1 - q ^ r ∧ constantCoeff w = α := by
  have hX : X ∣ 1 - q ^ r := X_dvd_iff.2 (by simp [hq₀])
  obtain ⟨w, hw⟩ := ((associated_X_one_sub_pow_iff ht₀).2 hr).dvd_iff_dvd_left.1 hX
  refine ⟨w, hw.symm, hr.mul_left_cancel ?_⟩
  have h := congrArg (coeff 1) hw
  have h₀ : constantCoeff (1 - t ^ r) = 0 := by simp [ht₀]
  rw [coeff_one_mul, h₀, coeff_one_one_sub_pow_of_constantCoeff_eq_one hq₀,
    coeff_one_one_sub_pow_of_constantCoeff_eq_one ht₀, hq₁] at h
  linear_combination h

end PowerSeries
