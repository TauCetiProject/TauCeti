/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.PowerSeries.CyclotomicSeries
public import TauCeti.RingTheory.PowerSeries.MahlerDerivation

import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import TauCeti.RingTheory.PowerSeries.Exp.Basic

/-!
# The smoothing series as a Laurent series and after substituting `exp X - 1`

For a natural number `a` which is a unit of the coefficient ring, the smoothing series
`F_a = PowerSeries.smoothingSeries a ha` is the power series with `X f_a F_a = f_a - a`, where
`f_a = ∑_{i < a} (1 + X) ^ i` is the cyclotomic series, so `X f_a = (1 + X) ^ a - 1`. This file
compares `F_a` with the two expressions that motivate it.

* Over a field `K`, in the Laurent series field `K⸨X⸩` the series `F_a` is
  `1 / X - a / ((1 + X) ^ a - 1)` (`PowerSeries.coe_smoothingSeries`). Neither term is a power
  series; `F_a` is their difference, constructed without inverting `X`.
* Over a `ℚ`-algebra `A`, substituting `exp X - 1` for `X` turns `(1 + X) ^ a - 1` into
  `exp (a X) - 1`, so `F_a (exp X - 1)` is the formal smoothed Bernoulli kernel
  `1 / (exp X - 1) - a / (exp (a X) - 1)`. Its product with `X` is `β(X) - β(a X)` for the
  Bernoulli generating series `β(X) = X / (exp X - 1)` (Mathlib's `bernoulliPowerSeries`), which
  has no pole (`PowerSeries.X_mul_subst_exp_sub_one_smoothingSeries`). Comparing coefficients, the
  `n`-th coefficient of `F_a (exp X - 1)` is `smoothingMoment a n / n !`, where

  `smoothingMoment a n = (1 - a ^ (n + 1)) B_(n+1) / (n + 1)`

  with Mathlib's convention `B₁ = -1/2` (`PowerSeries.subst_exp_sub_one_smoothingSeries`).

The Mahler derivation `∂ = (1 + X) d/dX` corresponds to `d/dX` under this substitution, so the
constant coefficient of `∂ ^ k F_a` is `smoothingMoment a k`
(`PowerSeries.constantCoeff_iterate_mahlerDerivation_smoothingSeries`). When `F_a` is the Amice
transform of a measure on `ℤ_p`, these constant coefficients are the moments `∫ x ^ k`; the
measure-theoretic statement is in `TauCeti.NumberTheory.Padics.Measure.Smoothing.Moments`.

The substitution is carried out more generally for the binomial smoothing series `F_r` of an
exponent `r` in a binomial ring `R`, the solution of `X q_r F_r = q_r - r` for
`q_r = ((1 + X) ^ r - 1) / X`: since `(1 + X) ^ r` becomes `exp (r X)`
(`PowerSeries.subst_exp_sub_one_binomialSeries`), `X F_r (exp X - 1) = β(X) - β(r X)`
(`PowerSeries.X_mul_subst_exp_sub_one_binomialSmoothingSeries`), and the constant coefficient of
`∂ ^ k F_r` is `(1 - r ^ (k + 1)) B_(k+1) / (k + 1)`
(`PowerSeries.constantCoeff_iterate_mahlerDerivation_binomialSmoothingSeries`). Over `ℚ_p` with
`R = ℤ_p`, these are the moments of the smoothed Bernoulli measure of a `p`-adic unit. The results
for `F_a` are the case of the integer exponent `a`.

The proof avoids every formal inverse of `X`: after substitution, `(exp X - 1) q_r (exp X - 1)` is
`exp (r X) - 1`, which is `X` times a unit when `r` is a unit, so it can be cancelled. The
factorisation of `exp X - 1` itself is `PowerSeries.exp_sub_one_eq_X_mul_expSubOneDivX`.

## Main definitions

* `TauCeti.smoothingMoment a k`: the rational number `(1 - a ^ (k + 1)) B_(k+1) / (k + 1)`.

## Main results

* `PowerSeries.coe_smoothingSeries`: `F_a = 1 / X - a / ((1 + X) ^ a - 1)` in `K⸨X⸩`.
* `PowerSeries.X_mul_subst_exp_sub_one_binomialSmoothingSeries`,
  `PowerSeries.X_mul_subst_exp_sub_one_smoothingSeries`: `X F_r (exp X - 1) = β(X) - β(r X)`.
* `PowerSeries.constantCoeff_iterate_mahlerDerivation_binomialSmoothingSeries`,
  `PowerSeries.constantCoeff_iterate_mahlerDerivation_smoothingSeries`: the constant coefficients
  of `∂ ^ k F_r` and `∂ ^ k F_a`.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Essential Number
  Theory 4 (2025), Lemmas 4.2–4.3, Proposition 4.4, Definition 4.5 and Proposition 4.6.
-/

public section

noncomputable section

open Finset

namespace TauCeti

/-- The smoothed Bernoulli quotient `(1 - a ^ (k + 1)) B_(k+1) / (k + 1)`, with Mathlib's
`bernoulli` (so `B₁ = -1/2`). It is the `k`-th derivative at `0` of the smoothed Bernoulli kernel
`1 / (exp t - 1) - a / (exp (a t) - 1)`, and the `k`-th moment of the measure on `ℤ_p` whose
Amice transform is the smoothing series `F_a`. -/
def smoothingMoment (a k : ℕ) : ℚ :=
  (1 - (a : ℚ) ^ (k + 1)) * bernoulli (k + 1) / (k + 1)

theorem smoothingMoment_def (a k : ℕ) :
    smoothingMoment a k = (1 - (a : ℚ) ^ (k + 1)) * bernoulli (k + 1) / (k + 1) := (rfl)

/-- The trivial smoothing `a = 1` has all moments zero. -/
@[simp]
theorem smoothingMoment_one_left (k : ℕ) : smoothingMoment 1 k = 0 := by
  simp [smoothingMoment_def]

/-- The zeroth smoothed moment is the total mass `(a - 1) / 2`. -/
@[simp]
theorem smoothingMoment_zero_right (a : ℕ) : smoothingMoment a 0 = ((a : ℚ) - 1) / 2 := by
  rw [smoothingMoment_def, zero_add, bernoulli_one]
  ring

-- The checks `μ_2(x) = -1/4`, `μ_2(x³) = 1/8` at `a = 2`, and `μ_3(x) = -2/3` at `a = 3`.
example : smoothingMoment 2 1 = -1 / 4 := by
  norm_num [smoothingMoment_def, bernoulli_two]

example : smoothingMoment 2 3 = 1 / 8 := by
  norm_num [smoothingMoment_def, bernoulli_four]

example : smoothingMoment 3 1 = -2 / 3 := by
  norm_num [smoothingMoment_def, bernoulli_two]

end TauCeti

namespace PowerSeries

open TauCeti
open scoped LaurentSeries

section LaurentSeries

variable {K : Type*} [Field K]

/-- In the Laurent series field, the smoothing series is `1 / X - a / ((1 + X) ^ a - 1)`. -/
theorem coe_smoothingSeries (a : ℕ) (ha : IsUnit (a : K)) :
    ((smoothingSeries a ha : K⟦X⟧) : K⸨X⸩) =
      ((X : K⟦X⟧) : K⸨X⸩)⁻¹ - (a : K⸨X⸩) / (((1 + X) ^ a - 1 : K⟦X⟧) : K⸨X⸩) := by
  set φ := HahnSeries.ofPowerSeries ℤ K
  have hX : φ X ≠ 0 := by simp [φ]
  have hf : φ (cyclotomicSeries a) ≠ 0 := by
    rw [map_ne_zero_iff φ HahnSeries.ofPowerSeries_injective]
    intro h
    exact ha.ne_zero (by simpa using congrArg constantCoeff h)
  have hspec := congrArg φ (smoothingSeries_spec a ha)
  rw [← X_mul_cyclotomicSeries]
  simp only [map_mul, map_sub, map_natCast, map_natCast C] at hspec ⊢
  field_simp
  linear_combination hspec

end LaurentSeries

section Exp

variable {R A : Type*} [CommRing R] [BinomialRing R] [CommRing A] [Algebra ℚ A] [Algebra R A]

/-- After substituting `exp X - 1`, the binomial cyclotomic series clears the denominator
`exp X - 1` to `exp (r X) - 1`. -/
theorem exp_sub_one_mul_subst_exp_sub_one_binomialCyclotomicSeries (r : R) :
    (exp A - 1) * (binomialCyclotomicSeries A r).subst (exp A - 1) =
      rescale (algebraMap R A r) (exp A) - 1 := by
  have h := HasSubst.exp_sub_one (A := A)
  have hX := congrArg (subst (exp A - 1)) (X_mul_binomialCyclotomicSeries (A := A) r)
  rwa [subst_mul h, subst_X h, subst_sub h, subst_one, subst_exp_sub_one_binomialSeries] at hX

/-- After substituting `exp X - 1`, the cyclotomic series clears the denominator `exp X - 1` to
`exp (a X) - 1`. -/
theorem exp_sub_one_mul_subst_exp_sub_one_cyclotomicSeries (a : ℕ) :
    (exp A - 1) * (cyclotomicSeries a : A⟦X⟧).subst (exp A - 1) =
      rescale (a : A) (exp A) - 1 := by
  simpa using exp_sub_one_mul_subst_exp_sub_one_binomialCyclotomicSeries (A := A) (a : ℤ)

/-- **The binomial smoothing series at `exp X - 1`**: `X F_r (exp X - 1) = β(X) - β(r X)`, where
`β(X) = X / (exp X - 1)` is the Bernoulli generating series. Thus `F_r (exp X - 1)` is the formal
smoothed Bernoulli kernel `1 / (exp X - 1) - r / (exp (r X) - 1)`. -/
theorem X_mul_subst_exp_sub_one_binomialSmoothingSeries (r : R)
    (hr : IsUnit (algebraMap R A r)) :
    X * (binomialSmoothingSeries r hr).subst (exp A - 1) =
      bernoulliPowerSeries A - rescale (algebraMap R A r) (bernoulliPowerSeries A) := by
  have h := HasSubst.exp_sub_one (A := A)
  set c := algebraMap R A r
  set E := exp A - 1
  set g := (binomialCyclotomicSeries A r).subst E
  set G := (binomialSmoothingSeries r hr).subst E
  set B := bernoulliPowerSeries A
  have hE : E * g = rescale c (exp A) - 1 :=
    exp_sub_one_mul_subst_exp_sub_one_binomialCyclotomicSeries r
  -- The defining equation `X q_r F_r = q_r - r`, substituted.
  have hspec : E * g * G = g - C c := by
    have := congrArg (subst E) (binomialSmoothingSeries_spec r hr)
    simpa only [subst_mul h, subst_sub h, subst_X h, subst_C, ← C_apply] using this
  have hB : B * E = X := bernoulliPowerSeries_mul_exp_sub_one A
  have hBc : rescale c B * (rescale c (exp A) - 1) = C c * X := by
    simpa [E, rescale_X] using congrArg (rescale c) hB
  -- `E = X U` with the unit `U = expSubOneDivX A`, and `g` is a unit since its constant coefficient
  -- is `r`.
  have hg : IsUnit g := by
    rw [isUnit_iff_constantCoeff]
    have h0 : constantCoeff E = 0 := by simp [E]
    have hc := constantCoeff_subst_of_constantCoeff_zero (S := A) h0
      (binomialCyclotomicSeries A r)
    rw [constantCoeff_binomialCyclotomicSeries, Algebra.algebraMap_self, RingHom.id_apply] at hc
    exact hc ▸ hr
  -- Multiply both sides by the non-zero-divisor `E g = exp (r X) - 1`.
  refine X_mul_cancel <| (isUnit_expSubOneDivX (R := A)).mul_left_cancel <| hg.mul_left_cancel ?_
  linear_combination X * hspec - g * hB + hBc + rescale c B * hE -
    (X * g * G - g * (B - rescale c B)) * exp_sub_one_eq_X_mul_expSubOneDivX (R := A)

/-- **The binomial smoothing series at `exp X - 1`, coefficientwise**: the `n`-th coefficient of
`F_r (exp X - 1)` is `(1 - r ^ (n + 1)) B_(n+1) / (n + 1)!`. -/
theorem subst_exp_sub_one_binomialSmoothingSeries (r : R) (hr : IsUnit (algebraMap R A r)) :
    (binomialSmoothingSeries r hr).subst (exp A - 1) = mk fun n ↦ (1 - algebraMap R A r ^ (n + 1)) *
      algebraMap ℚ A (bernoulli (n + 1) / (n + 1).factorial) := by
  refine X_mul_cancel ?_
  rw [X_mul_subst_exp_sub_one_binomialSmoothingSeries]
  ext n
  rcases n with _ | n
  · simp [coeff_rescale, coeff_zero_X_mul, -coeff_zero_eq_constantCoeff]
  · simp [coeff_rescale, bernoulliPowerSeries, sub_mul]

/-- The `n`-th derivative at `0` of `F_r (exp X - 1)` is `(1 - r ^ (n + 1)) B_(n+1) / (n + 1)`. -/
theorem factorial_mul_coeff_subst_exp_sub_one_binomialSmoothingSeries (r : R)
    (hr : IsUnit (algebraMap R A r)) (n : ℕ) :
    n.factorial * coeff n ((binomialSmoothingSeries r hr).subst (exp A - 1)) =
      (1 - algebraMap R A r ^ (n + 1)) * algebraMap ℚ A (bernoulli (n + 1) / (n + 1)) := by
  rw [subst_exp_sub_one_binomialSmoothingSeries, coeff_mk, mul_left_comm,
    ← map_natCast (algebraMap ℚ A), ← map_mul, Nat.factorial_succ]
  congr 2
  push_cast
  field_simp

/-- The constant coefficient of `∂ ^ k F_r`, for the Mahler derivation `∂ = (1 + X) d/dX`, is
`(1 - r ^ (k + 1)) B_(k+1) / (k + 1)`. -/
theorem constantCoeff_iterate_mahlerDerivation_binomialSmoothingSeries (r : R)
    (hr : IsUnit (algebraMap R A r)) (k : ℕ) :
    constantCoeff ((mahlerDerivation A)^[k] (binomialSmoothingSeries r hr)) =
      (1 - algebraMap R A r ^ (k + 1)) * algebraMap ℚ A (bernoulli (k + 1) / (k + 1)) := by
  rw [constantCoeff_iterate_mahlerDerivation,
    factorial_mul_coeff_subst_exp_sub_one_binomialSmoothingSeries]

/-- **The smoothing series at `exp X - 1`**: `X F_a (exp X - 1) = β(X) - β(a X)`, where
`β(X) = X / (exp X - 1)` is the Bernoulli generating series. Thus `F_a (exp X - 1)` is the formal
smoothed Bernoulli kernel `1 / (exp X - 1) - a / (exp (a X) - 1)`. -/
theorem X_mul_subst_exp_sub_one_smoothingSeries (a : ℕ) (ha : IsUnit (a : A)) :
    X * (smoothingSeries a ha).subst (exp A - 1) =
      bernoulliPowerSeries A - rescale (a : A) (bernoulliPowerSeries A) := by
  rw [← binomialSmoothingSeries_natCast (R := ℤ) a (by simpa using ha),
    X_mul_subst_exp_sub_one_binomialSmoothingSeries, map_natCast]

/-- **The smoothing series at `exp X - 1`, coefficientwise**: the `n`-th coefficient of
`F_a (exp X - 1)` is `smoothingMoment a n / n !`. -/
theorem subst_exp_sub_one_smoothingSeries (a : ℕ) (ha : IsUnit (a : A)) :
    (smoothingSeries a ha).subst (exp A - 1) =
      mk fun n ↦ algebraMap ℚ A (smoothingMoment a n / n.factorial) := by
  rw [← binomialSmoothingSeries_natCast (R := ℤ) a (by simpa using ha),
    subst_exp_sub_one_binomialSmoothingSeries]
  ext n
  -- Write the rational coefficient as `(1 - a ^ (n + 1))` times that of `β`, then map it.
  have h : smoothingMoment a n / n.factorial =
      (1 - (a : ℚ) ^ (n + 1)) * (bernoulli (n + 1) / (n + 1).factorial) := by
    push_cast [smoothingMoment_def, Nat.factorial_succ]
    field_simp
  simp [h]

/-- The `n`-th derivative at `0` of `F_a (exp X - 1)` is `smoothingMoment a n`. -/
theorem factorial_mul_coeff_subst_exp_sub_one_smoothingSeries (a : ℕ) (ha : IsUnit (a : A))
    (n : ℕ) :
    n.factorial * coeff n ((smoothingSeries a ha).subst (exp A - 1)) =
      algebraMap ℚ A (smoothingMoment a n) := by
  rw [subst_exp_sub_one_smoothingSeries, coeff_mk, ← map_natCast (algebraMap ℚ A), ← map_mul,
    mul_div_cancel₀ _ (by positivity)]

/-- The constant coefficient of `∂ ^ k F_a`, for the Mahler derivation `∂ = (1 + X) d/dX`, is
`smoothingMoment a k`. -/
theorem constantCoeff_iterate_mahlerDerivation_smoothingSeries (a : ℕ) (ha : IsUnit (a : A))
    (k : ℕ) :
    constantCoeff ((mahlerDerivation A)^[k] (smoothingSeries a ha)) =
      algebraMap ℚ A (smoothingMoment a k) := by
  rw [constantCoeff_iterate_mahlerDerivation,
    factorial_mul_coeff_subst_exp_sub_one_smoothingSeries]

-- At `a = 2` over `ℚ`, `F_2 (exp X - 1) = 1 / (1 + exp X)` has cubic coefficient `1/48`, so its
-- third derivative at `0` is `1/8`, not the third coefficient `-1/16` of `F_2 = 1 / (2 + X)`.
example (ha : IsUnit ((2 : ℕ) : ℚ)) :
    coeff 3 ((smoothingSeries 2 ha).subst (exp ℚ - 1)) = 1 / 48 := by
  rw [subst_exp_sub_one_smoothingSeries, coeff_mk]
  norm_num [smoothingMoment_def, bernoulli_four, Nat.factorial]

end Exp

end PowerSeries
