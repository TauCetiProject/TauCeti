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
import TauCeti.NumberTheory.Divisors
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
`exp (∑_{k ≥ 1} A(xᵏ)/k)` (`TauCeti.CombinatorialClass.ogf_mset`). The *signed exponent*
`∑_{k ≥ 1} (-1)^{k-1} f(xᵏ)/k` (`PowerSeries.signedPolyaExponent`) plays the same role for the
finite sets of objects (`TauCeti.CombinatorialClass.ogf_pset`). The two exponents differ by the
dilation `x ↦ x²` of Pólya's exponent.

## Main definitions

* `PowerSeries.dilationSum w f`: the dilation sum `∑_{k ≥ 1} w(k) f(xᵏ)`, constant term dropped.
* `PowerSeries.polyaExponent f`: Pólya's exponent `∑_{k ≥ 1} f(xᵏ)/k` over a `ℚ`-algebra.
* `PowerSeries.signedPolyaExponent f`: the signed exponent `∑_{k ≥ 1} (-1)^{k-1} f(xᵏ)/k` over a
  `ℚ`-algebra.

## Main results

* `PowerSeries.coeff_dilationSum`: the coefficients of a dilation sum.
* `PowerSeries.coeff_polyaExponent_eq_inv_smul_sum_divisors`: the coefficient of `xⁿ` in Pólya's
  exponent is `(1/n) ∑_{d ∣ n} d [xᵈ] f`.
* `PowerSeries.dilationSum_add`, `PowerSeries.dilationSum_smul`, `PowerSeries.polyaExponent_add`,
  `PowerSeries.polyaExponent_smul`, `PowerSeries.signedPolyaExponent_add`,
  `PowerSeries.signedPolyaExponent_smul`: dilation sums are linear in the series.
* `PowerSeries.expand_dilationSum`: the substitution `x ↦ xᵖ` in a dilation sum moves the weight of
  `k` to `p k`.
* `PowerSeries.signedPolyaExponent_add_expand_two_polyaExponent`: Pólya's exponent of `f` is the
  signed exponent of `f` plus Pólya's exponent of `f` at `x²`.
* `PowerSeries.hasSum_dilationSum`: over a commutative ring, the dilation sum is the
  coefficientwise sum of the series `w(k) (f - f(0))(xᵏ)` over `k : ℕ+`, with `f(xᵏ)` written as
  Mathlib's `PowerSeries.expand`.
* `PowerSeries.map_dilationSum`, `PowerSeries.map_polyaExponent`,
  `PowerSeries.map_signedPolyaExponent`: dilation sums commute with ring homomorphisms of the
  coefficients.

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

/-- Over an algebra `R` over a commutative semiring `K`, a dilation sum with weights in `K`, which
are central in `R`, commutes with scalar multiplication of the series by elements of `R`. -/
theorem dilationSum_algebraMap_smul {K R : Type*} [CommSemiring K] [Semiring R] [Algebra K R]
    (w : ℕ → K) (c : R) (f : R⟦X⟧) :
    dilationSum (fun k ↦ algebraMap K R (w k)) (c • f) =
      c • dilationSum (fun k ↦ algebraMap K R (w k)) f := by
  ext n
  simp [mul_sum, Algebra.left_comm]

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
  simpa using dilationSum_algebraMap_smul w c f

/-- **Dilating a dilation sum.** Over a commutative ring, substituting `xᵖ` for `x` in a dilation
sum gives the dilation sum whose weight at a multiple `k` of `p` is `w (k / p)`, and whose other
weights are `0`. -/
theorem expand_dilationSum {R : Type*} [CommRing R] (p : ℕ) (hp : p ≠ 0) (w : ℕ → R)
    (f : R⟦X⟧) :
    expand p hp (dilationSum w f) =
      dilationSum (fun k ↦ if p ∣ k then w (k / p) else 0) f := by
  ext n
  simp only [coeff_expand, coeff_dilationSum, ite_mul, zero_mul, ← sum_filter]
  split_ifs with h
  · rw [Nat.sum_divisors_filter_dvd h]
    exact sum_congr rfl fun k _ ↦ by
      rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hp), Nat.div_div_eq_div_mul]
  · exact (sum_eq_zero fun k hk ↦
      absurd ((mem_filter.1 hk).2.trans (Nat.dvd_of_mem_divisors (mem_filter.1 hk).1)) h).symm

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
  rw [polyaExponent_def, polyaExponent_def, dilationSum_algebraMap_smul]

/-- A ring homomorphism of `ℚ`-algebras commutes with Pólya's exponent. -/
@[simp]
theorem map_polyaExponent (φ : R →+* S) (f : R⟦X⟧) :
    map φ (polyaExponent f) = polyaExponent (map φ f) := by
  simp only [polyaExponent_def, map_dilationSum, RingHom.map_rat_algebraMap]

/-! ### The signed exponent -/

/-- The **signed exponent** `∑_{k ≥ 1} (-1)^{k-1} f(xᵏ)/k` of a power series over a `ℚ`-algebra,
with the constant coefficient of `f` discarded: the dilation sum with weights `(-1)^{k-1}/k`,
written `(-1)^{k+1}/k` to avoid the subtraction. -/
noncomputable def signedPolyaExponent (f : R⟦X⟧) : R⟦X⟧ :=
  dilationSum (fun k ↦ algebraMap ℚ R ((-1) ^ (k + 1) / k)) f

/-- The signed exponent is the dilation sum with weights `(-1)^{k-1}/k`. -/
theorem signedPolyaExponent_def (f : R⟦X⟧) :
    signedPolyaExponent f = dilationSum (fun k ↦ algebraMap ℚ R ((-1) ^ (k + 1) / k)) f := by
  rw [signedPolyaExponent]

/-- The coefficient of `xⁿ` in the signed exponent is `∑_{k ∣ n} (-1)^{k-1} [x^{n/k}] f / k`. -/
@[simp]
theorem coeff_signedPolyaExponent (f : R⟦X⟧) (n : ℕ) :
    coeff n (signedPolyaExponent f) =
      ∑ k ∈ n.divisors, algebraMap ℚ R ((-1) ^ (k + 1) / k) * coeff (n / k) f := by
  rw [signedPolyaExponent_def, coeff_dilationSum]

/-- The signed exponent has constant coefficient `0`. -/
@[simp]
theorem constantCoeff_signedPolyaExponent (f : R⟦X⟧) :
    constantCoeff (signedPolyaExponent f) = 0 := by
  rw [signedPolyaExponent_def, constantCoeff_dilationSum]

/-- The signed exponent does not depend on the constant coefficient of the series. -/
@[simp]
theorem signedPolyaExponent_add_C (f : R⟦X⟧) (c : R) :
    signedPolyaExponent (f + C c) = signedPolyaExponent f := by
  rw [signedPolyaExponent_def, signedPolyaExponent_def, dilationSum_add_C]

/-- Adding `1` to the series does not change its signed exponent. -/
@[simp]
theorem signedPolyaExponent_add_one (f : R⟦X⟧) :
    signedPolyaExponent (f + 1) = signedPolyaExponent f := by
  rw [signedPolyaExponent_def, signedPolyaExponent_def, dilationSum_add_one]

/-- The signed exponent of `0` is `0`. -/
@[simp]
theorem signedPolyaExponent_zero : signedPolyaExponent (0 : R⟦X⟧) = 0 := by
  rw [signedPolyaExponent_def, dilationSum_zero]

/-- The signed exponent of a constant series is `0`. -/
@[simp]
theorem signedPolyaExponent_C (c : R) : signedPolyaExponent (C c) = 0 := by
  rw [signedPolyaExponent_def, dilationSum_C]

/-- The signed exponent of `1` is `0`. -/
@[simp]
theorem signedPolyaExponent_one : signedPolyaExponent (1 : R⟦X⟧) = 0 := by
  rw [signedPolyaExponent_def, dilationSum_one]

/-- The signed exponent is additive in the series. -/
theorem signedPolyaExponent_add (f g : R⟦X⟧) :
    signedPolyaExponent (f + g) = signedPolyaExponent f + signedPolyaExponent g := by
  simp only [signedPolyaExponent_def, dilationSum_add]

/-- The signed exponent commutes with scalar multiplication of the series, the weights being
central. -/
theorem signedPolyaExponent_smul (c : R) (f : R⟦X⟧) :
    signedPolyaExponent (c • f) = c • signedPolyaExponent f := by
  rw [signedPolyaExponent_def, signedPolyaExponent_def, dilationSum_algebraMap_smul]

/-- A ring homomorphism of `ℚ`-algebras commutes with the signed exponent. -/
@[simp]
theorem map_signedPolyaExponent (φ : R →+* S) (f : R⟦X⟧) :
    map φ (signedPolyaExponent f) = signedPolyaExponent (map φ f) := by
  simp only [signedPolyaExponent_def, map_dilationSum, RingHom.map_rat_algebraMap]

/-- **The signed exponent and Pólya's exponent.** Over a commutative `ℚ`-algebra, Pólya's exponent
of `f` is the signed exponent of `f` plus Pólya's exponent of `f` with `x²` substituted for `x`:
the terms `f(xᵏ)/k` with `k` even have the wrong sign in the signed exponent, and twice their sum is
`∑_{j ≥ 1} f(x^{2j})/j`. -/
theorem signedPolyaExponent_add_expand_two_polyaExponent {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : R⟦X⟧) :
    signedPolyaExponent f + expand 2 two_ne_zero (polyaExponent f) = polyaExponent f := by
  ext n
  rw [signedPolyaExponent_def, polyaExponent_def, expand_dilationSum, map_add]
  simp only [coeff_dilationSum, ← sum_add_distrib, ← add_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  congr 1
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hk).ne'
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [ite_eq_left (dvd_mul_right 2 j), Nat.mul_div_cancel_left j two_pos, ← map_add]
    congr 1
    rw [pow_succ, pow_mul]
    push_cast at hk0 ⊢
    field_simp
    norm_num
  · rw [ite_eq_right (by omega), add_zero, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, pow_mul]
    simp

end Rat

end PowerSeries
