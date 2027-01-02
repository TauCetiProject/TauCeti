/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Rational
import TauCeti.RingTheory.Ideal.KrullIntersection
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Equiv
import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors
import TauCeti.RingTheory.MvPowerSeries.Rename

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

Over a noetherian commutative ring, a rational series has a representation
`Q * F = P` with `constantCoeff Q = 1`, so that `Q` is a unit of the power series ring
(`MvPowerSeries.IsRational.exists_constantCoeff_eq_one`). For finitely many variables the proof
applies Krull's intersection theorem to the principal ideal `(Q)` and the ideal `𝔪` of
the variables: the truncations of `F` show that `P` lies in `(Q) + 𝔪ⁿ` for every `n`, so
`(1 − r) P ∈ (Q)` for some `r ∈ 𝔪`. Flatness of the adic completion allows us to
cancel `Q`. In general `F` involves only the finitely many variables of
`P` and `Q`. Consequently, over a noetherian commutative ring a series in one variable placed in the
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
* `MvPolynomial.isRational_coe`, `MvPowerSeries.IsRational.add`, `MvPowerSeries.IsRational.sum`,
  `MvPowerSeries.IsRational.neg`, `MvPowerSeries.IsRational.mul`,
  `MvPowerSeries.mem_rationalSubalgebra`: polynomials and ring operations.
* `MvPowerSeries.isRational_of_constantCoeff_mem_nonZeroDivisors` gives a denominator criterion
  over any commutative semiring.
* `PowerSeries.IsRational.toMvPowerSeries` embeds rational series over any commutative ring.
* `MvPowerSeries.IsRational.inv`: over a field, the inverse of a rational series is rational.
* `MvPowerSeries.IsRational.exists_constantCoeff_eq_one`: over a noetherian commutative ring, a
  denominator with constant coefficient `1`.
* `MvPowerSeries.IsRational.exists_constantCoeff_ne_zero`: over a domain, a denominator with
  nonzero constant coefficient.
* `MvPowerSeries.isRational_toMvPowerSeries_iff`: over a noetherian commutative ring,
  a series placed in the variable `i` is rational exactly when it is rational in one variable.

## References

* B. Braams, `lean-COMB`, `COMB/DFinite/Rational.lean`. The definition
  `COMB.MvPowerSeries.IsRational` over fields is generalized here to commutative semirings
  by requiring a non-zero-divisor denominator.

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
theorem _root_.MvPolynomial.isRational_coe (P : MvPolynomial σ R) :
    IsRational (P : MvPowerSeries σ R) :=
  ⟨P, 1, Submonoid.one_mem _, by rw [MvPolynomial.coe_one, one_mul]⟩

/-- The zero series is rational. -/
@[simp] theorem isRational_zero : IsRational (0 : MvPowerSeries σ R) := by
  simpa only [MvPolynomial.coe_zero] using (0 : MvPolynomial σ R).isRational_coe

/-- The series one is rational. -/
@[simp] theorem isRational_one : IsRational (1 : MvPowerSeries σ R) := by
  simpa only [MvPolynomial.coe_one] using (1 : MvPolynomial σ R).isRational_coe

/-- Constant series are rational. -/
@[simp] theorem isRational_C (c : R) : IsRational (C c : MvPowerSeries σ R) := by
  simpa only [MvPolynomial.coe_C] using (MvPolynomial.C c : MvPolynomial σ R).isRational_coe

/-- Each variable is rational. -/
@[simp] theorem isRational_X (i : σ) : IsRational (X i : MvPowerSeries σ R) := by
  simpa only [MvPolynomial.coe_X] using (MvPolynomial.X i : MvPolynomial σ R).isRational_coe

variable (σ R) in
/-- The rational power series in the variables `σ` as an `R`-subalgebra of `MvPowerSeries σ R`. -/
def rationalSubalgebra : Subalgebra R (MvPowerSeries σ R) :=
  let f := MvPolynomial.coeToMvPowerSeries.algHom (σ := σ) (R := R) R
  f.range.saturation ((nonZeroDivisors _).map f) (by
    rintro _ ⟨p, _, rfl⟩
    exact f.mem_range_self p)

/-- Membership in `rationalSubalgebra σ R` is rationality. -/
@[simp]
theorem mem_rationalSubalgebra : F ∈ rationalSubalgebra σ R ↔ IsRational F := by
  simp only [rationalSubalgebra, Subalgebra.mem_saturation_iff, Submonoid.mem_map,
    AlgHom.mem_range, MvPolynomial.coeToMvPowerSeries.algHom_apply, Algebra.algebraMap_self,
    map_id, RingHom.id_apply, smul_eq_mul]
  constructor
  · rintro ⟨_, ⟨Q, hQ, rfl⟩, P, h⟩
    exact ⟨P, Q, hQ, h.symm⟩
  · rintro ⟨P, Q, hQ, h⟩
    exact ⟨_, ⟨Q, hQ, rfl⟩, P, h.symm⟩

/-- Sums of rational series are rational. -/
theorem IsRational.add (hF : IsRational F) (hG : IsRational G) : IsRational (F + G) :=
  mem_rationalSubalgebra.mp (add_mem (mem_rationalSubalgebra.mpr hF)
    (mem_rationalSubalgebra.mpr hG))

/-- Finite sums of rational series are rational. -/
protected theorem IsRational.sum {ι : Type*} {s : Finset ι} {f : ι → MvPowerSeries σ R}
    (h : ∀ i ∈ s, IsRational (f i)) : IsRational (∑ i ∈ s, f i) :=
  mem_rationalSubalgebra.mp (sum_mem fun i hi ↦ mem_rationalSubalgebra.mpr (h i hi))

/-- Products of rational series are rational. -/
theorem IsRational.mul (hF : IsRational F) (hG : IsRational G) : IsRational (F * G) :=
  mem_rationalSubalgebra.mp (mul_mem (mem_rationalSubalgebra.mpr hF)
    (mem_rationalSubalgebra.mpr hG))

/-- Scalar multiples of rational series are rational. -/
protected theorem IsRational.smul (hF : IsRational F) (c : R) : IsRational (c • F) :=
  mem_rationalSubalgebra.mp ((rationalSubalgebra σ R).smul_mem (mem_rationalSubalgebra.mpr hF) c)

/-- Natural powers of rational series are rational. -/
theorem IsRational.pow (hF : IsRational F) (n : ℕ) : IsRational (F ^ n) :=
  mem_rationalSubalgebra.mp (pow_mem (mem_rationalSubalgebra.mpr hF) n)

/-- A multiplicative inverse of a rational series is rational. -/
theorem IsRational.of_mul_eq_one (hF : IsRational F) (h : F * G = 1) : IsRational G := by
  obtain ⟨P, Q, hQ, hPQ⟩ := hF
  have hPG : (P : MvPowerSeries σ R) * G = Q := by
    rw [← hPQ, mul_assoc, h, mul_one]
  refine ⟨Q, P, mem_nonZeroDivisors_iff_right.mpr fun p hp ↦ ?_, hPG⟩
  apply (mul_right_mem_nonZeroDivisors_eq_zero_iff hQ).mp
  rw [← MvPolynomial.coe_eq_zero_iff, MvPolynomial.coe_mul, ← hPG, ← mul_assoc,
    ← MvPolynomial.coe_mul, hp, MvPolynomial.coe_zero, zero_mul]

/-- Over a nontrivial commutative semiring without zero divisors, `F` is rational iff
`Q * F = P` for polynomials `P` and `Q` with `Q ≠ 0`. -/
theorem isRational_iff_exists_ne_zero [Nontrivial R] [NoZeroDivisors R] : IsRational F ↔
    ∃ P Q : MvPolynomial σ R, Q ≠ 0 ∧ (Q : MvPowerSeries σ R) * F = P := by
  simp only [isRational_def, mem_nonZeroDivisors_iff_ne_zero]

/-- A polynomial denominator whose constant coefficient is a non-zero-divisor
(in particular, a unit) suffices for rationality. -/
theorem isRational_of_constantCoeff_mem_nonZeroDivisors {P Q : MvPolynomial σ R}
    (hQ : MvPolynomial.constantCoeff Q ∈ nonZeroDivisors R) (h : (Q : MvPowerSeries σ R) * F = P) :
    IsRational F := by
  refine ⟨P, Q, ?_, h⟩
  apply mem_nonZeroDivisors_of_injective
    (f := MvPolynomial.coeToMvPowerSeries.ringHom) (MvPolynomial.coe_injective σ R)
  rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  apply mem_nonZeroDivisors_of_constantCoeff
  rwa [MvPolynomial.constantCoeff_coe]

end CommSemiring

section CommRing

variable {σ R : Type*} [CommRing R] {F : MvPowerSeries σ R}

/-- Negatives of rational series are rational. -/
theorem IsRational.neg (hF : IsRational F) : IsRational (-F) :=
  mem_rationalSubalgebra.mp (neg_mem (mem_rationalSubalgebra.mpr hF))

/-- Differences of rational series are rational. -/
theorem IsRational.sub {G : MvPowerSeries σ R} (hF : IsRational F) (hG : IsRational G) :
    IsRational (F - G) :=
  mem_rationalSubalgebra.mp (sub_mem (mem_rationalSubalgebra.mpr hF)
    (mem_rationalSubalgebra.mpr hG))

/-- Placing a rational series in one variable preserves rationality over any commutative ring. -/
theorem _root_.PowerSeries.IsRational.toMvPowerSeries {f : PowerSeries R}
    (hf : PowerSeries.IsRational f) (i : σ) : IsRational (f.toMvPowerSeries i) := by
  obtain ⟨P, Q, hQ, h⟩ := PowerSeries.isRational_def.1 hf
  refine isRational_of_constantCoeff_mem_nonZeroDivisors
    (P := P.toMvPolynomial i) (Q := Q.toMvPolynomial i) ?_ ?_
  · rw [← MvPolynomial.constantCoeff_coe, Polynomial.coe_toMvPolynomial,
      PowerSeries.constantCoeff_toMvPowerSeries, Polynomial.constantCoeff_coe]
    exact hQ.mem_nonZeroDivisors
  · rw [Polynomial.coe_toMvPolynomial, Polynomial.coe_toMvPolynomial, ← map_mul, mul_comm, h]

end CommRing

section Field

variable {σ K : Type*} [Field K] {F : MvPowerSeries σ K}

/-- Over a field, the inverse of a rational series is rational. This includes the value
`F⁻¹ = 0` for a series `F` with constant coefficient `0`. -/
protected theorem IsRational.inv (hF : IsRational F) : IsRational F⁻¹ := by
  by_cases h : constantCoeff F = 0
  · rw [MvPowerSeries.inv_eq_zero.2 h]
    exact isRational_zero
  exact hF.of_mul_eq_one (MvPowerSeries.mul_inv_cancel F h)

end Field

section Noetherian

variable {σ R : Type*} [CommRing R] [IsNoetherianRing R] {F : MvPowerSeries σ R}

/-- `IsRational.exists_constantCoeff_eq_one` for finitely many variables. -/
private theorem IsRational.exists_constantCoeff_eq_one_of_finite [Finite σ] (hF : IsRational F) :
    ∃ P Q : MvPolynomial σ R,
      MvPolynomial.constantCoeff Q = 1 ∧ (Q : MvPowerSeries σ R) * F = P := by
  obtain ⟨P, Q, hQ, h⟩ := hF
  set 𝔪 := MvPolynomial.idealOfVars σ R
  have hmem : P ∈ ⨅ n : ℕ, Ideal.span {Q} ⊔ 𝔪 ^ n := by
    refine Submodule.mem_iInf _ |>.mpr fun n ↦ Submodule.mem_sup.mpr
      ⟨Q * truncTotal n F, Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self Q),
        _, sub_mul_truncTotal_mem_pow_idealOfVars h n, add_sub_cancel _ _⟩
  obtain ⟨r, hr, hrP⟩ := (𝔪.mem_iInf_sup_pow_iff (Ideal.span {Q}) P).mp hmem
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hrP
  unfold 𝔪 at hr
  rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker] at hr
  refine ⟨a, 1 - r, by rw [map_sub, map_one, hr, sub_zero], ?_⟩
  have hreg := MvPolynomial.coe_mem_nonZeroDivisors (Q := Q) hQ
  refine (mul_cancel_left_mem_nonZeroDivisors hreg).mp ?_
  have he : (1 - r) * P = Q * a := ha.symm.trans (mul_comm a Q)
  rw [mul_left_comm, h, ← MvPolynomial.coe_mul, he, MvPolynomial.coe_mul]

/-- **Denominators with constant coefficient `1`**: over a noetherian commutative ring,
a rational series has `Q * F = P` with polynomials `P`, `Q` and `constantCoeff Q = 1`. -/
theorem IsRational.exists_constantCoeff_eq_one (hF : IsRational F) :
    ∃ P Q : MvPolynomial σ R,
      MvPolynomial.constantCoeff Q = 1 ∧ (Q : MvPowerSeries σ R) * F = P := by
  -- restrict to the finitely many variables `s` of a representation `Q * F = P`
  obtain ⟨P, Q, hQ, h⟩ := hF
  obtain ⟨s, P', Q', rfl, rfl⟩ := MvPolynomial.exists_finset_rename₂ P Q
  rw [← Function.Embedding.coe_subtype, ← MvPowerSeries.rename_coe, ← MvPowerSeries.rename_coe]
    at h
  set e := Function.Embedding.subtype (· ∈ s)
  have hQ' := mem_nonZeroDivisors_of_injective
    (MvPolynomial.rename_injective _ Subtype.val_injective) hQ
  have hG : (Q' : MvPowerSeries s R) * killCompl e F = P' := by
    simpa only [map_mul, killCompl_rename_app] using congrArg (killCompl e) h
  obtain ⟨P₁, Q₁, hQ₁, h₁⟩ := IsRational.exists_constantCoeff_eq_one_of_finite
    ⟨P', Q', hQ', hG⟩
  have hF : rename e (killCompl e F) = F := by
    have hreg : rename e (Q' : MvPowerSeries s R) ∈ nonZeroDivisors (MvPowerSeries σ R) := by
      simpa only [e, rename_coe, Function.Embedding.coe_subtype] using
        MvPolynomial.coe_mem_nonZeroDivisors hQ
    exact (mul_cancel_left_mem_nonZeroDivisors hreg).mp (by rw [← map_mul, hG, h])
  refine ⟨MvPolynomial.rename e P₁, MvPolynomial.rename e Q₁,
    by rw [MvPolynomial.constantCoeff_rename, hQ₁], ?_⟩
  rw [← MvPowerSeries.rename_coe, ← MvPowerSeries.rename_coe, ← hF, ← map_mul, h₁]

/-- **One variable**: over a noetherian commutative ring, a power series in one
variable placed in the variable `i` is rational exactly when it is rational as a series in one
variable. -/
@[simp]
theorem isRational_toMvPowerSeries_iff (i : σ) {f : PowerSeries R} :
    IsRational (f.toMvPowerSeries i) ↔ PowerSeries.IsRational f := by
  constructor
  · intro hf
    obtain ⟨P, Q, hQ, h⟩ := hf.exists_constantCoeff_eq_one
    let e : Unit ↪ σ := Function.Embedding.punit i
    let proj (A : MvPolynomial σ R) := MvPolynomial.uniqueAlgEquiv R Unit (A.killCompl e.injective)
    have hproj (A : MvPolynomial σ R) :
        (proj A : PowerSeries R) = killCompl e (A : MvPowerSeries σ R) := by
      rw [killCompl_coe]
      exact MvPolynomial.toMvPowerSeries_pUnitAlgEquiv.symm
    refine PowerSeries.isRational_def.2 ⟨proj P, proj Q, ?_, ?_⟩
    · rw [← Polynomial.constantCoeff_coe, hproj, PowerSeries.constantCoeff_eq,
        constantCoeff_killCompl, MvPolynomial.constantCoeff_coe, hQ]
      exact isUnit_one
    · rw [mul_comm, hproj, hproj]
      have hf' : killCompl e (f.toMvPowerSeries i) = f := by
        rw [PowerSeries.toMvPowerSeries_apply]
        -- The underlying function of the embedding e is the constant map with value i.
        exact killCompl_rename_app (e := e) f
      simpa only [map_mul, hf'] using congrArg (killCompl e) h
  · exact fun hf ↦ hf.toMvPowerSeries i

end Noetherian

section Domain

variable {σ R : Type*} [CommRing R] [IsDomain R] {F : MvPowerSeries σ R}

/-- **Denominators with nonzero constant coefficient**: over a domain, a rational series has
`Q * F = P` with polynomials `P`, `Q` and `constantCoeff Q ≠ 0`. -/
theorem IsRational.exists_constantCoeff_ne_zero (hF : IsRational F) :
    ∃ P Q : MvPolynomial σ R,
      MvPolynomial.constantCoeff Q ≠ 0 ∧ (Q : MvPowerSeries σ R) * F = P := by
  -- pass to the fraction field, where the denominator can be normalized
  let φ := algebraMap R (FractionRing R)
  have hφ : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  obtain ⟨P, Q, hQ, h⟩ := hF
  obtain ⟨P', Q', hQ', h'⟩ := IsRational.exists_constantCoeff_eq_one (F := map φ F)
    ⟨MvPolynomial.map φ P, MvPolynomial.map φ Q, mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff _ (MvPolynomial.map_injective _ hφ)).2 (nonZeroDivisors.ne_zero hQ)),
      by rw [MvPolynomial.coe_map, MvPolynomial.coe_map, ← map_mul, h]⟩
  -- clear the denominators of the coefficients of `P'` and `Q'`
  obtain ⟨b, hb₀, hlift⟩ := MvPolynomial.exists_map_eq_C_mul_of_subset_map
    (M := nonZeroDivisors R) (I := ⊤) ((Set.finite_singleton P').insert Q')
    (by simp [Ideal.map_top])
  obtain ⟨Q₁, _, hQ₁⟩ := hlift Q' (by simp)
  obtain ⟨P₁, _, hP₁⟩ := hlift P' (by simp)
  have hb₁ : φ (MvPolynomial.constantCoeff Q₁) = φ b := by
    rw [← MvPolynomial.constantCoeff_map, hQ₁, map_mul, MvPolynomial.constantCoeff_C, hQ', mul_one]
  refine ⟨P₁, Q₁, fun h0 ↦ nonZeroDivisors.ne_zero hb₀ (hφ ?_), map_injective φ hφ ?_⟩
  · rw [← hb₁, h0]
  · unfold φ at h' ⊢
    simp only [map_mul, ← MvPolynomial.coe_map, hQ₁, hP₁, MvPolynomial.coe_mul, mul_assoc, h']

end Domain

end MvPowerSeries
