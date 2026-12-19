/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.Localization.FiniteDimensional

/-!
# Fractional ideal norms: positivity, lower bound and prime factorization

Mathlib defines the rational-valued absolute norm `FractionalIdeal.absNorm` on fractional ideals of
a Dedekind domain `R` with finite quotients (`Ring.HasFiniteQuotients R`), and proves
`FractionalIdeal.absNorm_nonneg` and `FractionalIdeal.absNorm_eq_zero_iff`. This file records the
corresponding strict positivity characterization for nonzero fractional ideals and bounds the field
norm of a nonzero member from below by the ideal norm. It also computes the logarithmic norm of a
product of integer powers of fractional ideals.

Combining `FractionalIdeal.finprod_unitOfPrime_zpow_count` with `FractionalIdeal.absNorm` also
expresses `FractionalIdeal.absNorm I` in `ℚ` for any nonzero fractional ideal `I` (and in
particular `|Algebra.norm ℚ a|` for any nonzero `a : K`) as the product over all height-one primes
`v` of `R` of the residue cardinality `Nat.card (R ⧸ v.asIdeal)` raised to the multiplicity at `v`
(see `Ideal.finprod_pow_count_eq_absNorm` for the integral ideal version over an arbitrary Dedekind
domain).

## Main results

* `FractionalIdeal.absNorm_pos_iff`: `0 < FractionalIdeal.absNorm I ↔ I ≠ 0`.
* `FractionalIdeal.absNorm_pos`: `0 < FractionalIdeal.absNorm I` for `I ≠ 0`.
* `FractionalIdeal.log_absNorm_prod_zpow`: the logarithmic norm of a product of integer powers
  is the exponent-weighted sum of the logarithmic norms of the factors.
* `FractionalIdeal.absNorm_le_abs_norm_of_mem`: the absolute ideal norm is a lower bound for the
  absolute field norm of a nonzero member.
* `FractionalIdeal.finprod_zpow_count_units_eq_absNorm` and
  `FractionalIdeal.finprod_zpow_count_eq_absNorm`: the rational norm of an invertible (or nonzero)
  fractional ideal equals `∏ᶠ v, (#(R ⧸ v)) ^ count K v I`.
* `IsDedekindDomain.HeightOneSpectrum.finprod_zpow_neg_log_valuation_eq_abs_norm`: when `K` is a
  finite `ℚ`-algebra, for any nonzero `a : K`,
  `∏ᶠ v, (#(R ⧸ v)) ^ (-WithZero.log (v.valuation K a)) = |Algebra.norm ℚ a|`.
-/

public section

open IsDedekindDomain
open scoped nonZeroDivisors

namespace FractionalIdeal

section Positivity

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
  {K : Type*} [CommRing K] [Algebra R K] [IsFractionRing R K]

/-- The absolute norm of a fractional ideal is positive if and only if the ideal is nonzero. -/
@[simp]
theorem absNorm_pos_iff {I : FractionalIdeal R⁰ K} : 0 < absNorm I ↔ I ≠ 0 :=
  (absNorm_nonneg I).lt_iff_ne'.trans absNorm_eq_zero_iff.not

/-- The absolute norm of a nonzero fractional ideal is positive. -/
theorem absNorm_pos {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) : 0 < absNorm I :=
  absNorm_pos_iff.mpr hI

end Positivity

/-- The logarithmic norm of a product of integer powers of fractional ideals is the sum of the
logarithmic norms weighted by the exponents. Only factors with nonzero exponent must be nonzero. -/
theorem log_absNorm_prod_zpow {R K ι : Type*} [CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] [Field K] [Algebra R K] [IsFractionRing R K]
    (S : Finset ι) (I : ι → FractionalIdeal R⁰ K) (n : ι → ℤ)
    (hI : ∀ i ∈ S, n i ≠ 0 → I i ≠ 0) :
    Real.log (absNorm (∏ i ∈ S, I i ^ n i) : ℝ) =
      ∑ i ∈ S, (n i : ℝ) * Real.log (absNorm (I i) : ℝ) := by
  rw [map_prod, Rat.cast_prod, Real.log_prod]
  · simp only [map_zpow₀, Rat.cast_zpow, Real.log_zpow]
  · intro i hi
    by_cases hn : n i = 0
    · simp [hn]
    · rw [map_zpow₀, Rat.cast_zpow]
      exact zpow_ne_zero _ (Rat.cast_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr (hI i hi hn)))

section FreeFinite

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R] [Module.Finite ℤ R]

/-- A Dedekind domain that is finite free over `ℤ` has finite quotients, so the absolute norm
of its fractional ideals is defined. -/
local instance : Ring.HasFiniteQuotients R := .of_module_finite ℤ R

/-- The absolute field norm of a nonzero element of a fractional ideal is at least the
absolute ideal norm. -/
theorem absNorm_le_abs_norm_of_mem {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra ℚ K] (I : FractionalIdeal R⁰ K) {x : K} (hx : x ∈ I) (hx₀ : x ≠ 0) :
    absNorm I ≤ |Algebra.norm ℚ x| := by
  have : Module.Finite ℚ K := TauCeti.IsFractionRing.finiteDimensional_of_finite ℤ R ℚ K
  have hI : I ≠ 0 := by
    rintro rfl
    exact hx₀ ((mem_zero_iff _).mp hx)
  have hXI : spanSingleton R⁰ x * I⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (pos_iff_ne_zero.mpr hI), one_mul]
    exact spanSingleton_le_iff_mem.mpr hx
  obtain ⟨J, hJ⟩ := le_one_iff_exists_coeIdeal.mp hXI
  have hJ₀ : J ≠ ⊥ := by
    intro h
    rw [h, coeIdeal_bot] at hJ
    exact mul_ne_zero (spanSingleton_ne_zero_iff.mpr hx₀) (inv_ne_zero hI) hJ.symm
  have hnorm : (1 : ℚ) ≤ J.absNorm := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hJ₀)
  rw [← coeIdeal_absNorm (K := K), hJ, map_mul, map_inv₀, absNorm_span_singleton,
    ← div_eq_mul_inv] at hnorm
  simpa only [one_mul] using (le_div_iff₀ (absNorm_pos hI)).mp hnorm

end FreeFinite

section Factorization

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Prime-factorization formula for the norm of an invertible fractional ideal.** -/
theorem finprod_zpow_count_units_eq_absNorm (I : (FractionalIdeal R⁰ K)ˣ) :
    (∏ᶠ v : HeightOneSpectrum R,
        (Nat.card (R ⧸ v.asIdeal) : ℚ) ^ count K v (I : FractionalIdeal R⁰ K)) =
      absNorm (I : FractionalIdeal R⁰ K) := by
  let f : (FractionalIdeal R⁰ K)ˣ →* ℚ :=
    (absNorm (R := R) (K := K)).toMonoidHom.comp (Units.coeHom _)
  have hfact := congrArg f (finprod_unitOfPrime_zpow_count I)
  rw [MonoidHom.map_finprod f (hasFiniteMulSupport_zpow_count _ _)] at hfact
  have hfI : f I = absNorm (I : FractionalIdeal R⁰ K) := rfl
  rw [hfI] at hfact
  rw [hfact]
  refine (finprod_congr fun v ↦ ?_).symm
  have hf_unit : f (v.unitOfPrime K) = (Nat.card (R ⧸ v.asIdeal) : ℚ) := by
    simp [f, HeightOneSpectrum.coe_unitOfPrime, coeIdeal_absNorm,
      Ideal.absNorm_of_ne_bot v.ne_bot, Submodule.cardQuot_apply]
  rw [map_zpow, hf_unit]

/-- **Prime-factorization formula for the norm of a nonzero fractional ideal.** -/
theorem finprod_zpow_count_eq_absNorm {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) :
    (∏ᶠ v : HeightOneSpectrum R, (Nat.card (R ⧸ v.asIdeal) : ℚ) ^ count K v I) =
      absNorm I := by
  simpa using finprod_zpow_count_units_eq_absNorm (Units.mk0 I hI)

end Factorization

end FractionalIdeal

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R] [Module.Finite ℤ R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Algebra ℚ K]

/-- A Dedekind domain that is finite free over `ℤ` has finite quotients, so the absolute norm
of its fractional ideals is defined. -/
local instance : Ring.HasFiniteQuotients R := .of_module_finite ℤ R

/-- **Prime-factorization formula for the rational field norm.** For a nonzero element `a : K`, the
product over all height-one primes of `(#(R ⧸ v)) ^ (-log (v.valuation K a))` equals
`|Algebra.norm ℚ a|`. -/
theorem finprod_zpow_neg_log_valuation_eq_abs_norm {a : K} (ha : a ≠ 0) :
    (∏ᶠ v : HeightOneSpectrum R,
        (Nat.card (R ⧸ v.asIdeal) : ℚ) ^ (-WithZero.log (v.valuation K a))) =
      |Algebra.norm ℚ a| := by
  simpa [FractionalIdeal.count_spanSingleton_eq_neg_log_valuation] using
    FractionalIdeal.finprod_zpow_count_eq_absNorm
      (FractionalIdeal.spanSingleton_ne_zero_iff (S := R⁰).mpr ha)

end IsDedekindDomain.HeightOneSpectrum

end
