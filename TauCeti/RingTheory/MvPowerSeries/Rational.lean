/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Rational
import Mathlib.RingTheory.Filtration
import TauCeti.RingTheory.MvPowerSeries.Basic

/-!
# Rational power series in several variables

A power series `F` in the variables `σ` over a commutative semiring `R` is *rational*
(`MvPowerSeries.IsRational`) if `Q * F = P` for polynomials `P` and `Q` such that `Q` is a
non-zero-divisor of `MvPolynomial σ R`. In general, multiplication by such a `Q` need not be
injective on power series, so the equation need not determine `F` uniquely.

Over an integral domain the condition on `Q` is `Q ≠ 0`
(`MvPowerSeries.isRational_iff_exists_ne_zero`). In this case the power series ring is also
a domain, so `F` is the unique power series expansion of the fraction `P / Q`.

The rational series form an `R`-subalgebra of `MvPowerSeries σ R` containing the polynomials
(`MvPowerSeries.rationalSubalgebra`). Over a field the inverse of a rational series is rational,
including the junk value `F⁻¹ = 0` when the constant coefficient of `F` vanishes.

Over a noetherian domain, in particular over a field, a rational series has a representation
`Q * F = P` with `constantCoeff Q = 1`, so that `Q` is a unit of the power series ring
(`MvPowerSeries.IsRational.exists_constantCoeff_eq_one`). For finitely many variables the proof
applies Krull's intersection theorem to the module `MvPolynomial σ R ⧸ (Q)` and the ideal `𝔪` of
the variables: the truncations of `F` show that `P` lies in `(Q) + 𝔪ⁿ` for every `n`, so
`(1 − r) P ∈ (Q)` for some `r ∈ 𝔪`. In general `F` involves only the finitely many variables of
`P` and `Q`. Consequently, over a noetherian domain a series in one variable placed in the
variable `i` is rational exactly when it is rational as a series in one variable
(`MvPowerSeries.isRational_toMvPowerSeries_iff`, with `PowerSeries.IsRational`, whose
denominators have a unit constant coefficient). Over a domain that is not noetherian both
statements can fail: over `ℤ + Xℚ[X]` the series `∑ₙ (X/2ⁿ) Yⁿ = 2X/(2 − Y)` has no denominator
with a unit constant coefficient. Over every domain, clearing denominators in the fraction field
gives a representation with `constantCoeff Q ≠ 0`
(`MvPowerSeries.IsRational.exists_constantCoeff_ne_zero`).

## Main definitions

* `MvPowerSeries.IsRational F`: the series `F` is rational.
* `MvPowerSeries.rationalSubalgebra σ R`: the rational series, as an `R`-subalgebra.

## Main results

* `MvPowerSeries.isRational_def`, `MvPowerSeries.isRational_iff_exists_ne_zero`: the definition,
  and its form over a domain.
* `MvPowerSeries.isRational_coe`, `MvPowerSeries.IsRational.add`, `MvPowerSeries.IsRational.neg`,
  `MvPowerSeries.IsRational.mul`, `MvPowerSeries.mem_rationalSubalgebra`: polynomials and ring
  operations.
* `MvPowerSeries.IsRational.inv`: over a field, the inverse of a rational series is rational.
* `MvPowerSeries.IsRational.exists_constantCoeff_eq_one`: over a noetherian domain, a
  denominator with constant coefficient `1`.
* `MvPowerSeries.IsRational.exists_constantCoeff_ne_zero`: over a domain, a denominator with
  nonzero constant coefficient.
* `MvPowerSeries.isRational_toMvPowerSeries_iff`: over a noetherian domain, a series in one
  variable placed in the variable `i` is rational exactly when it is rational in one variable.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd ed., Cambridge University Press,
  2024, Theorem 6.3.3, p. 195 (rational series in two variables, and the representation with a
  denominator of nonzero constant term used in its proof).
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press,
  2012, Chapter 4, Exercise 2(b) (the representation with a denominator of nonzero constant term,
  over `ℂ`).
-/

public section

noncomputable section

namespace MvPowerSeries

section CommSemiring

variable {σ R : Type*} [CommSemiring R] {F G : MvPowerSeries σ R}

/-- A power series `F` in the variables `σ` is *rational* if `Q * F = P` for polynomials `P` and
`Q` such that `Q` is a non-zero-divisor of `MvPolynomial σ R`. -/
def IsRational (F : MvPowerSeries σ R) : Prop :=
  ∃ P Q : MvPolynomial σ R, Q ∈ nonZeroDivisors (MvPolynomial σ R) ∧
    (Q : MvPowerSeries σ R) * F = P

/-- Unfolding `IsRational`: the introduction and elimination rule. -/
theorem isRational_def : IsRational F ↔ ∃ P Q : MvPolynomial σ R,
    Q ∈ nonZeroDivisors (MvPolynomial σ R) ∧ (Q : MvPowerSeries σ R) * F = P :=
  Iff.rfl

/-- Polynomials are rational power series. -/
@[simp]
theorem isRational_coe (P : MvPolynomial σ R) : IsRational (P : MvPowerSeries σ R) :=
  ⟨P, 1, Submonoid.one_mem _, by rw [MvPolynomial.coe_one, one_mul]⟩

/-- Sums of rational series are rational. -/
theorem IsRational.add (hF : IsRational F) (hG : IsRational G) : IsRational (F + G) := by
  obtain ⟨P₁, Q₁, hQ₁, h₁⟩ := hF
  obtain ⟨P₂, Q₂, hQ₂, h₂⟩ := hG
  refine ⟨P₁ * Q₂ + Q₁ * P₂, Q₁ * Q₂, Submonoid.mul_mem _ hQ₁ hQ₂, ?_⟩
  simp only [MvPolynomial.coe_add, MvPolynomial.coe_mul, ← h₁, ← h₂]
  ring

/-- Products of rational series are rational. -/
theorem IsRational.mul (hF : IsRational F) (hG : IsRational G) : IsRational (F * G) := by
  obtain ⟨P₁, Q₁, hQ₁, h₁⟩ := hF
  obtain ⟨P₂, Q₂, hQ₂, h₂⟩ := hG
  refine ⟨P₁ * P₂, Q₁ * Q₂, Submonoid.mul_mem _ hQ₁ hQ₂, ?_⟩
  simp only [MvPolynomial.coe_mul, ← h₁, ← h₂]
  ring

variable (σ R) in
/-- The rational power series in the variables `σ`, as an `R`-subalgebra of `MvPowerSeries σ R`.
-/
def rationalSubalgebra : Subalgebra R (MvPowerSeries σ R) where
  carrier := {F | IsRational F}
  mul_mem' := IsRational.mul
  add_mem' := IsRational.add
  algebraMap_mem' r := by
    simpa only [Set.mem_ofPred_eq, MvPolynomial.coe_C, algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
      using isRational_coe (MvPolynomial.C r)

/-- Membership in `rationalSubalgebra σ R` is rationality. -/
@[simp]
theorem mem_rationalSubalgebra : F ∈ rationalSubalgebra σ R ↔ IsRational F :=
  Iff.rfl

end CommSemiring

section CommRing

variable {σ R : Type*} [CommRing R] {F : MvPowerSeries σ R}

/-- Negatives of rational series are rational. -/
theorem IsRational.neg (hF : IsRational F) : IsRational (-F) := by
  obtain ⟨P, Q, hQ, h⟩ := hF
  refine ⟨-P, Q, hQ, ?_⟩
  rw [mul_neg, h]
  exact (map_neg (MvPolynomial.coeToMvPowerSeries.ringHom (R := R)) P).symm

/-- Over a domain, `F` is rational if and only if `Q * F = P` for polynomials `P` and `Q` with
`Q ≠ 0`. -/
theorem isRational_iff_exists_ne_zero [IsDomain R] : IsRational F ↔
    ∃ P Q : MvPolynomial σ R, Q ≠ 0 ∧ (Q : MvPowerSeries σ R) * F = P := by
  simp only [isRational_def, mem_nonZeroDivisors_iff_ne_zero]

end CommRing

section Field

variable {σ K : Type*} [Field K] {F : MvPowerSeries σ K}

/-- Over a field, the inverse of a rational series is rational. This includes the value
`F⁻¹ = 0` for a series `F` with constant coefficient `0`. -/
protected theorem IsRational.inv (hF : IsRational F) : IsRational F⁻¹ := by
  by_cases h : constantCoeff F = 0
  · rw [MvPowerSeries.inv_eq_zero.2 h, ← MvPolynomial.coe_zero]
    exact isRational_coe 0
  obtain ⟨P, Q, hQ, hPQ⟩ := hF
  -- `P * F⁻¹ = Q`, and `P ≠ 0` since `Q ≠ 0` and `F` is a unit
  have hQF : (P : MvPowerSeries σ K) * F⁻¹ = Q := by
    rw [← hPQ, mul_assoc, MvPowerSeries.mul_inv_cancel F h, mul_one]
  refine ⟨Q, P, mem_nonZeroDivisors_of_ne_zero fun hP ↦ nonZeroDivisors.ne_zero hQ ?_, hQF⟩
  rw [← MvPolynomial.coe_eq_zero_iff, ← hQF, hP, MvPolynomial.coe_zero, zero_mul]

end Field

section Noetherian

variable {σ R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] {F : MvPowerSeries σ R}

/-- `IsRational.exists_constantCoeff_eq_one` for finitely many variables. -/
private theorem IsRational.exists_constantCoeff_eq_one_of_finite [Finite σ] (hF : IsRational F) :
    ∃ P Q : MvPolynomial σ R,
      MvPolynomial.constantCoeff Q = 1 ∧ (Q : MvPowerSeries σ R) * F = P := by
  obtain ⟨P, Q, hQ, h⟩ := hF
  set 𝔪 := MvPolynomial.idealOfVars σ R
  -- the class of `P` in `R[σ] ⧸ (Q)` lies in `𝔪ⁿ (R[σ] ⧸ (Q))` for every `n`
  have hmem : (Ideal.Quotient.mk (Ideal.span {Q}) P) ∈
      (⨅ n : ℕ, 𝔪 ^ n • ⊤ : Submodule (MvPolynomial σ R) (MvPolynomial σ R ⧸ Ideal.span {Q})) := by
    refine Submodule.mem_iInf _ |>.2 fun n ↦ ?_
    have hd := sub_mul_truncTotal_mem_pow_idealOfVars h n
    have hP : Ideal.Quotient.mk (Ideal.span {Q}) P =
        (P - Q * truncTotal n F) • Submodule.Quotient.mk 1 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Ideal.Quotient.mk_eq_mk,
        Ideal.Quotient.eq, sub_sub_cancel]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self Q)
    rw [hP]
    exact Submodule.smul_mem_smul hd Submodule.mem_top
  -- Krull: `r P ≡ P` modulo `Q` for some `r ∈ 𝔪`, so `(1 - r) P = a Q`
  obtain ⟨⟨r, hr⟩, hrP⟩ := (𝔪.mem_iInf_smul_pow_eq_bot_iff _).1 hmem
  rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, Ideal.Quotient.mk_eq_mk,
    Ideal.Quotient.mk_eq_mk, smul_eq_mul, Ideal.Quotient.eq] at hrP
  obtain ⟨a, ha⟩ : ∃ a, a * Q = (1 - r) * P := by
    rw [← Ideal.mem_span_singleton', sub_mul, one_mul, ← neg_sub, Submodule.neg_mem_iff]
    exact hrP
  have hr0 : MvPolynomial.constantCoeff r = 0 := by
    rw [← pow_one 𝔪, MvPolynomial.mem_pow_idealOfVars_iff'] at hr
    simpa [MvPolynomial.constantCoeff_eq] using hr 0 (by simp)
  refine ⟨a, 1 - r, by rw [map_sub, map_one, hr0, sub_zero], ?_⟩
  -- cancel `Q`, a nonzero element of the domain `R⟦X_σ⟧`
  refine mul_left_cancel₀ (MvPolynomial.coe_eq_zero_iff.not.2 (nonZeroDivisors.ne_zero hQ)) ?_
  calc (Q : MvPowerSeries σ R) * ((1 - r : MvPolynomial σ R) * F)
      = ((1 - r : MvPolynomial σ R) : MvPowerSeries σ R) * (Q * F) := mul_left_comm _ _ _
    _ = ((a * Q : MvPolynomial σ R) : MvPowerSeries σ R) := by rw [h, ← MvPolynomial.coe_mul, ha]
    _ = Q * a := by rw [MvPolynomial.coe_mul, mul_comm]

/-- **Denominators with constant coefficient `1`**: over a noetherian domain, a rational series has
`Q * F = P` with polynomials `P`, `Q` and `constantCoeff Q = 1`. -/
theorem IsRational.exists_constantCoeff_eq_one (hF : IsRational F) :
    ∃ P Q : MvPolynomial σ R,
      MvPolynomial.constantCoeff Q = 1 ∧ (Q : MvPowerSeries σ R) * F = P := by
  -- restrict to the finitely many variables `s` of a representation `Q * F = P`
  obtain ⟨P, Q, hQ, h⟩ := hF
  obtain ⟨s, P', Q', rfl, rfl⟩ := MvPolynomial.exists_finset_rename₂ P Q
  rw [← Function.Embedding.coe_subtype, ← MvPowerSeries.rename_coe, ← MvPowerSeries.rename_coe]
    at h
  set e := Function.Embedding.subtype (· ∈ s)
  have hQ' : Q' ≠ 0 := by
    rintro rfl
    exact nonZeroDivisors.ne_zero hQ (map_zero _)
  have hG : (Q' : MvPowerSeries s R) * killCompl e F = P' := by
    simpa only [map_mul, killCompl_rename_app] using congrArg (killCompl e) h
  obtain ⟨P₁, Q₁, hQ₁, h₁⟩ := IsRational.exists_constantCoeff_eq_one_of_finite
    ⟨P', Q', mem_nonZeroDivisors_of_ne_zero hQ', hG⟩
  -- `F` involves only the variables `s`: cancel `Q ≠ 0` in the domain `R⟦X_σ⟧`
  have hF : rename e (killCompl e F) = F := by
    refine mul_left_cancel₀ ((map_ne_zero_iff _ (rename_injective e)).2
      (MvPolynomial.coe_eq_zero_iff.not.2 hQ')) ?_
    rw [← map_mul, hG, h]
  refine ⟨MvPolynomial.rename e P₁, MvPolynomial.rename e Q₁,
    by rw [MvPolynomial.constantCoeff_rename, hQ₁], ?_⟩
  rw [← MvPowerSeries.rename_coe, ← MvPowerSeries.rename_coe, ← hF, ← map_mul, h₁]

/-- For a multivariate polynomial `P` and a variable `i`, the polynomial in one variable whose
`n`-th coefficient is the coefficient of `P` at `n eᵢ`. -/
private theorem exists_polynomial_coeff_eq {S : Type*} [CommSemiring S] (P : MvPolynomial σ S)
    (i : σ) : ∃ p : Polynomial S, ∀ n, p.coeff n = P.coeff (Finsupp.single i n) := by
  refine ⟨∑ n ∈ Finset.range (P.totalDegree + 1),
    Polynomial.monomial n (P.coeff (Finsupp.single i n)), fun n ↦ ?_⟩
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single n
    (fun m _ hm ↦ Polynomial.coeff_monomial_of_ne _ (Ne.symm hm)) fun hn ↦ ?_,
    Polynomial.coeff_monomial_same]
  rw [Polynomial.coeff_monomial_same, MvPolynomial.coeff_eq_zero_of_totalDegree_lt]
  rw [Finset.mem_range, not_lt] at hn
  rw [← Finsupp.degree_apply, Finsupp.degree_single]
  omega

/-- **One variable**: over a noetherian domain, in particular over a field, a power series in one
variable placed in the variable `i` is rational exactly when it is rational as a series in one
variable. -/
theorem isRational_toMvPowerSeries_iff (i : σ) {f : PowerSeries R} :
    IsRational (f.toMvPowerSeries i) ↔ PowerSeries.IsRational f := by
  constructor
  · -- take a denominator with constant coefficient `1` and read off the powers of `X i`
    intro hf
    obtain ⟨P, Q, hQ, h⟩ := hf.exists_constantCoeff_eq_one
    obtain ⟨p, hp⟩ := exists_polynomial_coeff_eq P i
    obtain ⟨q, hq⟩ := exists_polynomial_coeff_eq Q i
    have hq0 : q.coeff 0 = 1 := by rw [hq, Finsupp.single_zero, ← MvPolynomial.constantCoeff_eq, hQ]
    refine PowerSeries.isRational_def.2 ⟨p, q, hq0 ▸ isUnit_one, PowerSeries.ext fun n ↦ ?_⟩
    rw [mul_comm, PowerSeries.coeff_mul, Polynomial.coeff_coe, hp, ← MvPolynomial.coeff_coe, ← h,
      PowerSeries.coeff_single_mul_toMvPowerSeries]
    simp only [MvPolynomial.coeff_coe, ← hq, Polynomial.coeff_coe]
  · intro hf
    obtain ⟨P, Q, hQ, h⟩ := PowerSeries.isRational_def.1 hf
    have hcoe (p : Polynomial R) : ((p.toMvPolynomial i : MvPolynomial σ R) : MvPowerSeries σ R) =
        (p : PowerSeries R).toMvPowerSeries i := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, MvPolynomial.coe_add, hp, hq, Polynomial.coe_add, map_add]
      | monomial n a => simp [Polynomial.toMvPolynomial, ← Polynomial.C_mul_X_pow_eq_monomial]
    refine ⟨P.toMvPolynomial i, Q.toMvPolynomial i, mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff _ (Polynomial.toMvPolynomial_injective i)).2 fun h0 ↦ ?_), ?_⟩
    · rw [h0, Polynomial.coeff_zero] at hQ
      exact not_isUnit_zero hQ
    · rw [hcoe, hcoe, ← map_mul, mul_comm, h]

end Noetherian

section Domain

variable {σ R : Type*} [CommRing R] [IsDomain R] {F : MvPowerSeries σ R}

/-- **Denominators with nonzero constant coefficient**: over a domain, a rational series has
`Q * F = P` with polynomials `P`, `Q` and `constantCoeff Q ≠ 0`. -/
theorem IsRational.exists_constantCoeff_ne_zero (hF : IsRational F) :
    ∃ P Q : MvPolynomial σ R,
      MvPolynomial.constantCoeff Q ≠ 0 ∧ (Q : MvPowerSeries σ R) * F = P := by
  -- pass to the fraction field, where the denominator can be normalized
  classical
  let φ := algebraMap R (FractionRing R)
  have hφ : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  obtain ⟨P, Q, hQ, h⟩ := hF
  obtain ⟨P', Q', hQ', h'⟩ := IsRational.exists_constantCoeff_eq_one (F := map φ F)
    ⟨MvPolynomial.map φ P, MvPolynomial.map φ Q, mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff _ (MvPolynomial.map_injective _ hφ)).2 (nonZeroDivisors.ne_zero hQ)),
      by rw [MvPolynomial.coe_map, MvPolynomial.coe_map, ← map_mul, h]⟩
  -- clear the denominators of the coefficients of `P'` and `Q'`
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    (Q'.coeffs ∪ P'.coeffs)
  have hlift (p : MvPolynomial σ (FractionRing R)) (hp : p.coeffs ⊆ Q'.coeffs ∪ P'.coeffs) :
      ∃ q, MvPolynomial.map φ q = MvPolynomial.C (φ b) * p := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun c hc ↦ ?_
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    rw [MvPolynomial.coeff_C_mul]
    by_cases hn : p.coeff n = 0
    · exact ⟨0, by rw [hn, mul_zero, map_zero]⟩
    · have := hb _ (hp (MvPolynomial.coeff_mem_coeffs n hn))
      rwa [Algebra.smul_def] at this
  obtain ⟨Q₁, hQ₁⟩ := hlift Q' Finset.subset_union_left
  obtain ⟨P₁, hP₁⟩ := hlift P' Finset.subset_union_right
  have hb₁ : φ (MvPolynomial.constantCoeff Q₁) = φ b := by
    rw [← MvPolynomial.constantCoeff_map, hQ₁, map_mul, MvPolynomial.constantCoeff_C, hQ', mul_one]
  refine ⟨P₁, Q₁, fun h0 ↦ nonZeroDivisors.ne_zero b.prop (hφ ?_), ext fun n ↦ hφ ?_⟩
  · rw [← hb₁, h0]
  · rw [← coeff_map, ← coeff_map, map_mul, ← MvPolynomial.coe_map, ← MvPolynomial.coe_map, hQ₁,
      hP₁, MvPolynomial.coe_mul, MvPolynomial.coe_mul, mul_assoc, h']

end Domain

end MvPowerSeries
