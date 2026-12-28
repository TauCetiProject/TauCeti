/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Denominator
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral

/-!
# Denominators of algebraic elements

Over a principal ideal ring `R`, the *denominator* `Algebra.denominator R x` of an element `x` of
a commutative `R`-algebra `S` is a generator of the ideal of scalars `r : R` with `r • x` integral
over `R` (`Algebra.denominator_dvd_iff`); over `ℤ`, its absolute value is the natural-number
denominator `Algebra.natDenominator x`.

This file characterizes when the denominator is a unit (equivalently `1` over `ℤ`) and when it is
nonzero, and gives a common integral multiple for any finite set of algebraic elements.

## Main results

* `Algebra.isUnit_denominator_iff`, `Algebra.natDenominator_eq_one_iff`: `denominator R x` is a
  unit (respectively `natDenominator x = 1`) iff `x` is integral over `R` (respectively `ℤ`).
* `Algebra.denominator_ne_zero_iff_isAlgebraic`, `Algebra.natDenominator_ne_zero_iff_isAlgebraic`:
  over a reduced principal ideal ring `R` (respectively `ℤ`), the denominator of `x` is nonzero
  iff `x` is algebraic over `R` (respectively `ℤ`).
* `Algebra.denominator_ne_zero_iff_isAlgebraic_of_isFractionRing`,
  `Algebra.natDenominator_ne_zero_iff_isAlgebraic_rat`: over a reduced principal ideal ring `R`
  with total ring of fractions `K` (respectively `ℤ` and `ℚ`), the denominator of `x` is nonzero
  iff `x` is algebraic over `K` (respectively `ℚ`).
* `Algebra.exists_integral_multiples`, `Algebra.exists_pos_nat_mul_isIntegral`: a finite set of
  elements algebraic over a nontrivial ring without zero divisors `R` (respectively `ℤ`) admits a
  common nonzero multiple in `R` (respectively positive natural-number multiple) making all
  products integral.
-/

public section

namespace Algebra

/-- The denominator of `x` over a principal ideal ring `R` is a unit iff `x` is integral over
`R`. -/
@[simp]
theorem isUnit_denominator_iff {R S : Type*} [CommRing R] [IsPrincipalIdealRing R]
    [CommRing S] [Algebra R S] {x : S} :
    IsUnit (denominator R x) ↔ IsIntegral R x := by
  rw [isUnit_iff_dvd_one, denominator_dvd_iff, one_smul]

/-- The natural-number denominator of `x` is `1` iff `x` is integral over `ℤ`. -/
@[simp]
theorem natDenominator_eq_one_iff {S : Type*} [CommRing S] {x : S} :
    natDenominator x = 1 ↔ IsIntegral ℤ x := by
  rw [natDenominator_def, ← Int.isUnit_iff_natAbs_eq, isUnit_denominator_iff]

/-- Over a reduced principal ideal ring `R`, the denominator of `x` is nonzero iff `x` is
algebraic over `R`. -/
theorem denominator_ne_zero_iff_isAlgebraic {R S : Type*} [CommRing R] [IsPrincipalIdealRing R]
    [IsReduced R] [CommRing S] [Algebra R S] {x : S} :
    denominator R x ≠ 0 ↔ IsAlgebraic R x :=
  ⟨fun h ↦ IsAlgebraic.iff_exists_smul_integral.mpr ⟨_, h, isIntegral_denominator_smul x⟩,
    IsAlgebraic.denominator_ne_zero R⟩

/-- The natural-number denominator of `x` is nonzero iff `x` is algebraic over `ℤ`. -/
theorem natDenominator_ne_zero_iff_isAlgebraic {S : Type*} [CommRing S] {x : S} :
    natDenominator x ≠ 0 ↔ IsAlgebraic ℤ x := by
  rw [natDenominator_def, Int.natAbs_ne_zero, denominator_ne_zero_iff_isAlgebraic]

/-- Over a reduced principal ideal ring `R` with total ring of fractions `K`, the denominator of
`x` over `R` is nonzero iff `x` is algebraic over `K`. -/
theorem denominator_ne_zero_iff_isAlgebraic_of_isFractionRing (R K : Type*) {S : Type*}
    [CommRing R] [IsPrincipalIdealRing R] [IsReduced R] [CommRing K] [Algebra R K]
    [IsFractionRing R K] [CommRing S] [Algebra R S] [Algebra K S] [IsScalarTower R K S] {x : S} :
    denominator R x ≠ 0 ↔ IsAlgebraic K x := by
  rw [denominator_ne_zero_iff_isAlgebraic]
  constructor <;> rintro ⟨p, hp, px⟩
  · refine ⟨p.map (algebraMap R K), ?_, by rwa [Polynomial.aeval_map_algebraMap]⟩
    exact fun h ↦ hp (Polynomial.map_injective _ (IsFractionRing.injective R K) (by simpa using h))
  · obtain ⟨b, hb, hbp⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
    refine ⟨IsLocalization.integerNormalization (nonZeroDivisors R) p, fun h ↦ hp ?_,
      IsLocalization.integerNormalization_aeval_eq_zero _ p px⟩
    rw [h, Polynomial.map_zero, ← IsScalarTower.algebraMap_smul K] at hbp
    have hu : IsUnit (algebraMap R K b) := IsLocalization.map_units K ⟨b, hb⟩
    exact hu.smul_left_cancel.mp (by simpa using hbp.symm)

/-- In a `ℚ`-algebra, the natural-number denominator of `x` is nonzero iff `x` is algebraic over
`ℚ`. -/
theorem natDenominator_ne_zero_iff_isAlgebraic_rat {S : Type*} [CommRing S] [Algebra ℚ S]
    {x : S} : natDenominator x ≠ 0 ↔ IsAlgebraic ℚ x := by
  rw [natDenominator_def, Int.natAbs_ne_zero,
    denominator_ne_zero_iff_isAlgebraic_of_isFractionRing ℤ ℚ]

/-- Given a finite subset `T` of an `R`-algebra whose elements are algebraic over `R` (with `R`
nontrivial and without zero divisors), there exists a nonzero scalar `y : R` such that `y • x` is
integral over `R` for every `x ∈ T`. -/
theorem exists_integral_multiples (R : Type*) {S : Type*} [CommRing R] [NoZeroDivisors R]
    [Nontrivial R] [Ring S] [Algebra R S] (T : Finset S) (hT : ∀ x ∈ T, IsAlgebraic R x) :
    ∃ y ≠ (0 : R), ∀ x ∈ T, IsIntegral R (y • x) := by
  classical
  choose r hr int using fun x : T ↦ (hT x x.property).exists_integral_multiple
  refine ⟨∏ x ∈ T.attach, r x, Finset.prod_ne_zero_iff.mpr fun x _ ↦ hr x, fun x hx ↦ ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_attach T ⟨x, hx⟩), mul_smul]
  exact (int ⟨x, hx⟩).smul _

/-- Given a finite subset `T` of a ring whose elements are algebraic over `ℤ`, there exists a
positive natural number `M` such that `M * x` is integral over `ℤ` for every `x ∈ T`. -/
theorem exists_pos_nat_mul_isIntegral {S : Type*} [Ring S] (T : Finset S)
    (hT : ∀ x ∈ T, IsAlgebraic ℤ x) :
    ∃ M : ℕ, 0 < M ∧ ∀ x ∈ T, IsIntegral ℤ ((M : S) * x) := by
  obtain ⟨y, hy, hyT⟩ := exists_integral_multiples ℤ T hT
  refine ⟨y.natAbs, Int.natAbs_pos.mpr hy, fun x hx ↦ ?_⟩
  rw [← nsmul_eq_mul]
  obtain ⟨n, rfl | rfl⟩ := y.eq_nat_or_neg
  · simpa [natCast_zsmul] using hyT x hx
  · simpa [natCast_zsmul] using (hyT x hx).neg

end Algebra
