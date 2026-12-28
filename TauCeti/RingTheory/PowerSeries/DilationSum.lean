/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Data.Nat.Cast.Field

/-!
# Dilation sums of power series

For weights `w : ℕ → R` and a power series `f`, the *dilation sum* is the series
`∑_{k ≥ 1} w(k) f(xᵏ)` with the constant coefficient of `f` discarded. It is defined by its
coefficients: the coefficient of `xⁿ` is `∑_{k ∣ n} w(k) [x^{n/k}] f` for `n ≥ 1`, and the constant
coefficient is `0` whatever `f(0)` is. Discarding `f(0)` is what makes the sum converge
coefficientwise: `∑_{k ≥ 1} w(k) f(0)` need not.

Dilation sums are the exponents in the symbolic method for unlabelled classes. *Pólya's exponent*
`∑_{k ≥ 1} f(xᵏ)/k` (`PowerSeries.polyaExponent`) is the case `w(k) = 1/k`: the ordinary generating
function of the multisets of a class `A` with finite sizes and no object of size `0` is
`exp (∑_{k ≥ 1} A(xᵏ)/k)` (`TauCeti.CombinatorialClass.ogf_mset`).

## Main definitions

* `PowerSeries.dilationSum w f`: the dilation sum `∑_{k ≥ 1} w(k) f(xᵏ)`, constant term dropped.
* `PowerSeries.polyaExponent f`: Pólya's exponent `∑_{k ≥ 1} f(xᵏ)/k` over a `ℚ`-algebra.

## Main results

* `PowerSeries.coeff_dilationSum`: the coefficients of a dilation sum.
* `PowerSeries.coeff_polyaExponent_eq_inv_smul_sum_divisors`: the coefficient of `xⁿ` in Pólya's
  exponent is `(1/n) ∑_{d ∣ n} d [xᵈ] f`.
* `PowerSeries.dilationSum_add`, `PowerSeries.dilationSum_smul`, `PowerSeries.polyaExponent_add`,
  `PowerSeries.polyaExponent_smul`: dilation sums are linear in the series.
* `PowerSeries.hasSum_dilationSum`: over a commutative ring, the dilation sum is the
  coefficientwise sum of the series `w(k) (f - f(0))(xᵏ)` over `k : ℕ+`, with `f(xᵏ)` written as
  Mathlib's `PowerSeries.expand`.
* `PowerSeries.map_dilationSum`, `PowerSeries.map_polyaExponent`: dilation sums commute with ring
  homomorphisms of the coefficients.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem I.1, p. 27.
-/

public section

open Finset
open scoped PowerSeries.WithPiTopology

namespace PowerSeries

section Semiring

variable {R S : Type*} [Semiring R] [Semiring S]

/-- The **dilation sum** `∑_{k ≥ 1} w(k) f(xᵏ)` of a power series `f` with weights `w`, with the
constant coefficient of `f` discarded: its coefficient of `xⁿ` is `∑_{k ∣ n} w(k) [x^{n/k}] f`,
which is `0` for `n = 0`. -/
noncomputable def dilationSum (w : ℕ → R) (f : R⟦X⟧) : R⟦X⟧ :=
  mk fun n ↦ ∑ k ∈ n.divisors, w k * coeff (n / k) f

theorem dilationSum_def (w : ℕ → R) (f : R⟦X⟧) :
    dilationSum w f = mk fun n => ∑ k ∈ n.divisors, w k * coeff (n / k) f :=
  (rfl)

/-- The coefficient of `xⁿ` in a dilation sum is `∑_{k ∣ n} w(k) [x^{n/k}] f`. -/
@[simp]
theorem coeff_dilationSum (w : ℕ → R) (f : R⟦X⟧) (n : ℕ) :
    coeff n (dilationSum w f) = ∑ k ∈ n.divisors, w k * coeff (n / k) f :=
  coeff_mk _ _

/-- A dilation sum has constant coefficient `0`. -/
@[simp]
theorem constantCoeff_dilationSum (w : ℕ → R) (f : R⟦X⟧) :
    constantCoeff (dilationSum w f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_dilationSum, Nat.divisors_zero, sum_empty]

/-- A dilation sum does not depend on the constant coefficient of the series. -/
@[simp]
theorem dilationSum_add_C (w : ℕ → R) (f : R⟦X⟧) (c : R) :
    dilationSum w (f + C c) = dilationSum w f := by
  ext n
  rw [coeff_dilationSum, coeff_dilationSum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hn : n / k ≠ 0 := (Nat.div_pos (Nat.divisor_le hk) (Nat.pos_of_mem_divisors hk)).ne'
  simp [coeff_C, hn]

/-- The dilation sum of `0` is `0`. -/
@[simp]
theorem dilationSum_zero (w : ℕ → R) : dilationSum w 0 = 0 := by
  ext n
  simp

/-- A dilation sum is additive in the series. -/
theorem dilationSum_add (w : ℕ → R) (f g : R⟦X⟧) :
    dilationSum w (f + g) = dilationSum w f + dilationSum w g := by
  ext n
  simp [mul_add, sum_add_distrib]

/-- The dilation sum of a constant series is `0`. -/
@[simp]
theorem dilationSum_C (w : ℕ → R) (c : R) : dilationSum w (C c) = 0 := by
  rw [← zero_add (C c), dilationSum_add_C, dilationSum_zero]

/-- The dilation sum of `1` is `0`. This is `PowerSeries.dilationSum_C` at `1`, in the form `simp`
rewrites `C 1` to. -/
@[simp]
theorem dilationSum_one (w : ℕ → R) : dilationSum w 1 = 0 := by
  rw [← map_one C, dilationSum_C]

/-- Adding `1` to the series does not change its dilation sum. This is
`PowerSeries.dilationSum_add_C` at `1`, in the form `simp` rewrites `C 1` to. -/
@[simp]
theorem dilationSum_add_one (w : ℕ → R) (f : R⟦X⟧) :
    dilationSum w (f + 1) = dilationSum w f := by
  rw [← map_one C, dilationSum_add_C]

/-- A ring homomorphism of the coefficients maps a dilation sum to the dilation sum of the images
of the weights and of the series. -/
@[simp]
theorem map_dilationSum (φ : R →+* S) (w : ℕ → R) (f : R⟦X⟧) :
    map φ (dilationSum w f) = dilationSum (fun k ↦ φ (w k)) (map φ f) := by
  ext n
  simp

end Semiring

/-- The dilation sum commutes with negation of the power series. -/
@[simp]
theorem dilationSum_neg {R : Type*} [Ring R] (w : ℕ → R) (f : R⟦X⟧) :
    dilationSum w (-f) = -dilationSum w f := by
  ext n
  simp

/-- Over a commutative semiring, a dilation sum commutes with scalar multiplication of the
series. -/
theorem dilationSum_smul {R : Type*} [CommSemiring R] (w : ℕ → R) (c : R) (f : R⟦X⟧) :
    dilationSum w (c • f) = c • dilationSum w f := by
  ext n
  simp [mul_sum, mul_left_comm]

/-- **The dilation sum as a sum of expansions**: the `n`-th coefficient of
`∑_{k ≥ 1} w(k) f(xᵏ)` is `∑_{k = 1}^{n} w(k) [xⁿ] f(xᵏ)`, where `f(xᵏ)` is
`PowerSeries.expand k _ f`. The terms with `k > n` contribute nothing for `n ≥ 1`, and for `n = 0`
both sides are `0`. -/
theorem coeff_dilationSum_eq_sum_expand {R : Type*} [CommRing R] (w : ℕ → R) (f : R⟦X⟧)
    (n : ℕ) : coeff n (dilationSum w f) =
      ∑ k ∈ range n, w (k + 1) * coeff n (expand (k + 1) k.succ_ne_zero f) := by
  by_cases hn : n = 0
  · simp [hn]
  rw [coeff_dilationSum, ← Nat.filter_dvd_eq_divisors hn, sum_filter, sum_range_succ']
  simp only [coeff_expand, mul_ite, mul_zero, zero_dvd_iff, hn, ite_false, add_zero]

/-- **Dilation sums as sums of dilations.** Over a commutative ring, the dilation sum with weights
`w` is the coefficientwise sum of the series `w(k) (f - f(0))(xᵏ)` over `k : ℕ+`. -/
theorem hasSum_dilationSum {R : Type*} [CommRing R] [TopologicalSpace R] (w : ℕ → R)
    (f : R⟦X⟧) :
    HasSum (fun k : ℕ+ ↦ w k • expand k k.ne_zero (f - C (constantCoeff f)))
      (dilationSum w f) := by
  set g := f - C (constantCoeff f)
  have hg : constantCoeff g = 0 := by simp [g]
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  -- The coefficient of `xⁿ` in the `k`-th term, extended to `k : ℕ` by `0 ∣ n ↔ n = 0`.
  let T : ℕ → R := fun k ↦ if k ∣ n then w k * coeff (n / k) g else 0
  have hT (k : ℕ+) : coeff n (w k • expand k k.ne_zero g) = T k := by
    rw [coeff_smul, coeff_expand, smul_eq_mul, mul_ite, mul_zero]
  have hT0 (k : ℕ) (hk : k ∉ n.divisors) : T k = 0 := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [T, hg]
    · simp [Nat.mem_divisors, hn] at hk
      simp [T, hk]
  have hsum : HasSum T (coeff n (dilationSum w f)) := by
    have hgf : dilationSum w g = dilationSum w f := by
      rw [← dilationSum_add_C w g (constantCoeff f), sub_add_cancel]
    have h : HasSum T (∑ k ∈ n.divisors, T k) := hasSum_sum_of_ne_finset_zero hT0
    rwa [sum_congr rfl fun k hk ↦ (show T k = w k * coeff (n / k) g by
      simp [T, Nat.dvd_of_mem_divisors hk]), ← coeff_dilationSum, hgf] at h
  simp_rw [hT]
  refine (Function.Injective.hasSum_iff PNat.coe_injective fun k hk ↦ hT0 k ?_).2 hsum
  rintro hmem
  exact hk ⟨⟨k, Nat.pos_of_mem_divisors hmem⟩, rfl⟩

section Rat

variable {R S : Type*} [Semiring R] [Semiring S] [Algebra ℚ R] [Algebra ℚ S]

/-- **Pólya's exponent** `∑_{k ≥ 1} f(xᵏ)/k` of a power series over a `ℚ`-algebra, with the constant
coefficient of `f` discarded: the dilation sum with weights `1/k`. -/
noncomputable def polyaExponent (f : R⟦X⟧) : R⟦X⟧ :=
  dilationSum (fun k ↦ algebraMap ℚ R (k : ℚ)⁻¹) f

/-- Pólya's exponent is the dilation sum with weights `1/k`. -/
theorem polyaExponent_def (f : R⟦X⟧) :
    polyaExponent f = dilationSum (fun k ↦ algebraMap ℚ R (k : ℚ)⁻¹) f := by
  rw [polyaExponent]

/-- The coefficient of `xⁿ` in Pólya's exponent is `∑_{k ∣ n} [x^{n/k}] f / k`. -/
@[simp]
theorem coeff_polyaExponent (f : R⟦X⟧) (n : ℕ) :
    coeff n (polyaExponent f) = ∑ k ∈ n.divisors, algebraMap ℚ R (k : ℚ)⁻¹ * coeff (n / k) f := by
  rw [polyaExponent_def, coeff_dilationSum]

/-- The coefficient of `xⁿ` in Pólya's exponent is `(1/n) ∑_{d ∣ n} d [xᵈ] f`, the form of the
logarithmic derivative of an Euler product. -/
theorem coeff_polyaExponent_eq_inv_smul_sum_divisors (f : R⟦X⟧) (n : ℕ) :
    coeff n (polyaExponent f) = (n : ℚ)⁻¹ • ∑ d ∈ n.divisors, (d : R) * coeff d f := by
  rw [coeff_polyaExponent, smul_sum, ← Nat.sum_div_divisors n]
  refine sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hkn, hn⟩ := Nat.mem_divisors.1 hk
  rw [Nat.div_div_self hkn hn, Nat.cast_div_charZero hkn, inv_div, div_eq_inv_mul,
    map_mul, map_natCast, mul_assoc, Algebra.smul_def]

/-- Pólya's exponent has constant coefficient `0`. -/
@[simp]
theorem constantCoeff_polyaExponent (f : R⟦X⟧) : constantCoeff (polyaExponent f) = 0 := by
  rw [polyaExponent_def, constantCoeff_dilationSum]

/-- Pólya's exponent can be substituted into a power series. -/
theorem hasSubst_polyaExponent {R : Type*} [CommRing R] [Algebra ℚ R] (f : R⟦X⟧) :
    HasSubst (polyaExponent f) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_polyaExponent f)

/-- Pólya's exponent does not depend on the constant coefficient of the series. -/
@[simp]
theorem polyaExponent_add_C (f : R⟦X⟧) (c : R) : polyaExponent (f + C c) = polyaExponent f := by
  rw [polyaExponent_def, polyaExponent_def, dilationSum_add_C]

/-- Adding `1` to the series does not change its Pólya exponent. -/
@[simp]
theorem polyaExponent_add_one (f : R⟦X⟧) : polyaExponent (f + 1) = polyaExponent f := by
  rw [polyaExponent_def, polyaExponent_def, dilationSum_add_one]

/-- Pólya's exponent of `0` is `0`. -/
@[simp]
theorem polyaExponent_zero : polyaExponent (0 : R⟦X⟧) = 0 := by
  rw [polyaExponent_def, dilationSum_zero]

/-- Pólya's exponent of a constant series is `0`. -/
@[simp]
theorem polyaExponent_C (c : R) : polyaExponent (C c) = 0 := by
  rw [polyaExponent_def, dilationSum_C]

/-- Pólya's exponent of `1` is `0`. -/
@[simp]
theorem polyaExponent_one : polyaExponent (1 : R⟦X⟧) = 0 := by
  rw [polyaExponent_def, dilationSum_one]

/-- Pólya's exponent is additive in the series. -/
theorem polyaExponent_add (f g : R⟦X⟧) :
    polyaExponent (f + g) = polyaExponent f + polyaExponent g := by
  rw [polyaExponent_def, polyaExponent_def, polyaExponent_def, dilationSum_add]

/-- Pólya's exponent commutes with negation. -/
@[simp]
theorem polyaExponent_neg {R : Type*} [Ring R] [Algebra ℚ R] (f : R⟦X⟧) :
    polyaExponent (-f) = -polyaExponent f :=
  dilationSum_neg _ f

/-- Pólya's exponent commutes with scalar multiplication of the series, the weights `1/k` being
central. -/
theorem polyaExponent_smul (c : R) (f : R⟦X⟧) :
    polyaExponent (c • f) = c • polyaExponent f := by
  ext n
  simp [mul_sum, Algebra.left_comm]

/-- A ring homomorphism of `ℚ`-algebras commutes with Pólya's exponent. -/
@[simp]
theorem map_polyaExponent (φ : R →+* S) (f : R⟦X⟧) :
    map φ (polyaExponent f) = polyaExponent (map φ f) := by
  rw [polyaExponent_def, polyaExponent_def, map_dilationSum]
  congr 1
  funext k
  exact congrArg (· (k : ℚ)⁻¹) (RingHom.ext_rat (φ.comp (algebraMap ℚ R)) (algebraMap ℚ S))

end Rat

end PowerSeries
