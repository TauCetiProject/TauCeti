/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.RingTheory.NovikovSeries.Basic

/-!
# Novikov completions of `ℤ²` for different period maps

A period map on `ℤ²` is determined by its values `x` and `y` on the two generators,
`(a, b) ↦ x a + y b` (`TauCeti.NovikovSeries.PeriodMapExample.linearPeriod`). By
`TauCeti.NovikovSeries.range_coeff_eq_range_coeff_iff`, the period maps with values `(x, y)` and
`(x', y')` have the same Novikov series exactly when `(x', y')` is a positive multiple of `(x, y)`
(`TauCeti.NovikovSeries.PeriodMapExample.range_coeff_linearPeriod_eq_iff`). So the group ring
`R[ℤ²]` has many different Novikov completions:

* the zero period map and the period map `(a, b) ↦ c b` with `c ≠ 0`, which vanishes on the first
  generator and not on the second, give different completions
  (`TauCeti.NovikovSeries.PeriodMapExample.range_coeff_zero_ne_range_coeff_linearPeriod`): the
  first consists of the finitely supported series only;
* the period maps `(a, b) ↦ a + √2 b` and `(a, b) ↦ a + √3 b`, which agree on the first
  generator, give different completions as well
  (`TauCeti.NovikovSeries.PeriodMapExample.range_coeff_sqrt_two_ne_range_coeff_sqrt_three`).

## References

* A. Pajitnov, *Circle-valued Morse Theory*, de Gruyter 2006, Chapter 3.
-/

public section

noncomputable section

open Set

namespace TauCeti.NovikovSeries.PeriodMapExample

/-- The period map `(a, b) ↦ x a + y b` on `ℤ²` with values `x` and `y` on the two generators. -/
def linearPeriod (x y : ℝ) : ℤ × ℤ →+ ℝ where
  toFun h := x * h.1 + y * h.2
  map_zero' := by simp
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring

@[simp]
theorem linearPeriod_apply (x y : ℝ) (a b : ℤ) : linearPeriod x y (a, b) = x * a + y * b :=
  (rfl)

variable {R : Type*} [Zero R] [Nontrivial R]

/-- On `ℤ²`, the period maps with values `(x, y)` and `(x', y')` on the generators have the same
Novikov series exactly when `(x', y')` is a positive multiple of `(x, y)`. -/
theorem range_coeff_linearPeriod_eq_iff {x y x' y' : ℝ} :
    range (coeff : NovikovSeries R (ℤ × ℤ) (linearPeriod x y) → ℤ × ℤ → R) =
        range (coeff : NovikovSeries R (ℤ × ℤ) (linearPeriod x' y') → ℤ × ℤ → R) ↔
      ∃ c : ℝ, 0 < c ∧ x' = c * x ∧ y' = c * y := by
  rw [range_coeff_eq_range_coeff_iff]
  refine exists_congr fun c => and_congr_right fun _ => ⟨fun h => ?_, fun ⟨hx, hy⟩ => ?_⟩
  · have h₁ := DFunLike.congr_fun h (1, 0)
    have h₂ := DFunLike.congr_fun h (0, 1)
    simp only [linearPeriod_apply, AddMonoidHom.smul_apply, smul_eq_mul] at h₁ h₂
    exact ⟨by simpa using h₁, by simpa using h₂⟩
  · refine AddMonoidHom.ext fun ⟨a, b⟩ => ?_
    simp only [linearPeriod_apply, AddMonoidHom.smul_apply, smul_eq_mul, hx, hy]
    ring

/-- The zero period map and the period map `(a, b) ↦ c b` with `c ≠ 0` give different Novikov
completions of `R[ℤ²]`. -/
theorem range_coeff_zero_ne_range_coeff_linearPeriod {c : ℝ} (hc : c ≠ 0) :
    range (coeff : NovikovSeries R (ℤ × ℤ) 0 → ℤ × ℤ → R) ≠
      range (coeff : NovikovSeries R (ℤ × ℤ) (linearPeriod 0 c) → ℤ × ℤ → R) := by
  rw [Ne, range_coeff_eq_range_coeff_iff]
  rintro ⟨d, -, h⟩
  have := DFunLike.congr_fun h (0, 1)
  simp only [linearPeriod_apply, smul_zero, AddMonoidHom.zero_apply] at this
  exact hc (by simpa using this)

/-- The period maps `(a, b) ↦ a + √2 b` and `(a, b) ↦ a + √3 b` give different Novikov
completions of `R[ℤ²]`. -/
theorem range_coeff_sqrt_two_ne_range_coeff_sqrt_three :
    range (coeff : NovikovSeries R (ℤ × ℤ) (linearPeriod 1 (Real.sqrt 2)) → ℤ × ℤ → R) ≠
      range (coeff : NovikovSeries R (ℤ × ℤ) (linearPeriod 1 (Real.sqrt 3)) → ℤ × ℤ → R) := by
  rw [Ne, range_coeff_linearPeriod_eq_iff]
  rintro ⟨c, -, hx, hy⟩
  rw [mul_one] at hx
  rw [← hx, one_mul, Real.sqrt_inj (by norm_num) (by norm_num)] at hy
  norm_num at hy

end TauCeti.NovikovSeries.PeriodMapExample
