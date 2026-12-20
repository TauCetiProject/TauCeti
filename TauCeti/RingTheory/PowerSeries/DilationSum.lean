/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp

/-!
# Dilation sums of power series

For a weight `w : ℕ → R` and a power series `f`, the dilation sum `∑_{k ≥ 1} w(k) f(xᵏ)` is
written by coefficients: its `n`-th coefficient is `∑_{k ∣ n} w(k) [x^{n/k}] f` for `n ≥ 1`, and
its constant coefficient is `0`, whatever the constant coefficient of `f`. Pólya's exponent
`∑_{k ≥ 1} f(xᵏ)/k` of the multiset construction is the dilation sum with weight `w(k) = 1/k`.

## Main definitions

* `PowerSeries.dilationSum w f`: the dilation sum `∑_{k ≥ 1} w(k) f(xᵏ)`.
* `PowerSeries.polyaExponent f`: Pólya's exponent `∑_{k ≥ 1} f(xᵏ)/k`, over a `ℚ`-algebra.

## Main statements

* `PowerSeries.coeff_dilationSum`, `PowerSeries.constantCoeff_dilationSum`: the coefficients.
* `PowerSeries.coeff_polyaExponent`: the `n`-th coefficient of `∑_{k ≥ 1} f(xᵏ)/k` is
  `n⁻¹ ∑_{d ∣ n} d [x^d] f`.
* `PowerSeries.constantCoeff_polyaExponent`, `PowerSeries.hasSubst_polyaExponent`: the constant
  coefficient of `∑_{k ≥ 1} f(xᵏ)/k` is `0`, so it can be substituted into a power series.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem I.1, p. 27.
-/

public section

open Finset

namespace PowerSeries

section Semiring

variable {R : Type*} [Semiring R]

/-- The **dilation sum** `∑_{k ≥ 1} w(k) f(xᵏ)` of a power series `f` with weight `w`, written by
coefficients: its `n`-th coefficient is `∑_{k ∣ n} w(k) [x^{n/k}] f`. The constant coefficient
is `0` whatever `f`, since `Nat.divisors 0 = ∅`. -/
noncomputable def dilationSum (w : ℕ → R) (f : R⟦X⟧) : R⟦X⟧ :=
  mk fun n => ∑ k ∈ n.divisors, w k * coeff (n / k) f

theorem dilationSum_def (w : ℕ → R) (f : R⟦X⟧) :
    dilationSum w f = mk fun n => ∑ k ∈ n.divisors, w k * coeff (n / k) f :=
  (rfl)

@[simp]
theorem coeff_dilationSum (w : ℕ → R) (f : R⟦X⟧) (n : ℕ) :
    coeff n (dilationSum w f) = ∑ k ∈ n.divisors, w k * coeff (n / k) f := by
  rw [dilationSum_def, coeff_mk]

@[simp]
theorem constantCoeff_dilationSum (w : ℕ → R) (f : R⟦X⟧) : constantCoeff (dilationSum w f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_dilationSum, Nat.divisors_zero, sum_empty]

/-- A ring homomorphism maps a dilation sum to the dilation sum of the images. -/
theorem map_dilationSum {S : Type*} [Semiring S] (h : R →+* S) (w : ℕ → R) (f : R⟦X⟧) :
    map h (dilationSum w f) = dilationSum (fun k => h (w k)) (map h f) := by
  ext n
  simp [coeff_map]

end Semiring

section Rat

variable {R : Type*} [Semiring R] [Algebra ℚ R]

/-- **Pólya's exponent** `∑_{k ≥ 1} f(xᵏ)/k` of the multiset construction: the dilation sum of `f`
with weight `w(k) = 1/k`. Its constant coefficient is `0` whatever `f`. -/
noncomputable def polyaExponent (f : R⟦X⟧) : R⟦X⟧ :=
  dilationSum (fun k => algebraMap ℚ R (1 / (k : ℚ))) f

theorem polyaExponent_def (f : R⟦X⟧) :
    polyaExponent f = dilationSum (fun k => algebraMap ℚ R (1 / (k : ℚ))) f :=
  (rfl)

/-- The constant coefficient of Pólya's exponent is `0`. -/
@[simp]
theorem constantCoeff_polyaExponent (f : R⟦X⟧) : constantCoeff (polyaExponent f) = 0 := by
  rw [polyaExponent_def, constantCoeff_dilationSum]

/-- Pólya's exponent can be substituted into a power series. -/
theorem hasSubst_polyaExponent {R : Type*} [CommRing R] [Algebra ℚ R] (f : R⟦X⟧) :
    HasSubst (polyaExponent f) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_polyaExponent f)

/-- A ring homomorphism between `ℚ`-algebras maps Pólya's exponent to Pólya's exponent of the
image. -/
theorem map_polyaExponent {S : Type*} [Semiring S] [Algebra ℚ S] (h : R →+* S) (f : R⟦X⟧) :
    map h (polyaExponent f) = polyaExponent (map h f) := by
  rw [polyaExponent_def, polyaExponent_def, map_dilationSum]
  -- `h` commutes with the unique ring homomorphisms from `ℚ`.
  simp only [← RingHom.comp_apply, RingHom.ext_rat (h.comp (algebraMap ℚ R)) (algebraMap ℚ S)]

/-- The `n`-th coefficient of Pólya's exponent `∑_{k ≥ 1} f(xᵏ)/k` is `n⁻¹ ∑_{d ∣ n} d [x^d] f`
(both sides are `0` at `n = 0`). -/
theorem coeff_polyaExponent (f : R⟦X⟧) (n : ℕ) :
    coeff n (polyaExponent f) =
      algebraMap ℚ R (n : ℚ)⁻¹ * ∑ d ∈ n.divisors, (d : R) * coeff d f := by
  rw [polyaExponent_def, coeff_dilationSum, mul_sum, ← Nat.sum_div_divisors n]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨hkn, hn⟩ := Nat.mem_divisors.1 hk
  have hk0 : (k : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.pos_of_dvd_of_pos hkn (Nat.pos_of_ne_zero hn)).ne'
  -- `1 / (n / k) = n⁻¹ k` for a divisor `k` of `n ≠ 0`.
  have hw : 1 / ((n / k : ℕ) : ℚ) = (n : ℚ)⁻¹ * k := by
    rw [Nat.cast_div hkn hk0]
    field_simp [Nat.cast_ne_zero.2 hn]
  rw [Nat.div_div_self hkn hn, hw, map_mul, map_natCast, mul_assoc]

end Rat

end PowerSeries
