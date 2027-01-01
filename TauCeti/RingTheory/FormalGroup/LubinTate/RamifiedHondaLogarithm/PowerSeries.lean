/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Honda
public import TauCeti.RingTheory.FormalGroup.LubinTate.RamifiedHondaLogarithm.Basic
public import TauCeti.RingTheory.FormalGroup.LubinTate.TwistedLog
public import TauCeti.RingTheory.PowerSeries.Additive
public import TauCeti.RingTheory.PowerSeries.LubinTateEquation.Basic
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# The power series `∑ X ^ qⁿ / πⁿ`

Let `q > 1`. Over a ring in which `π` becomes a unit `ϖ`, the logarithm `ℓ = ∑ₙ ϖ⁻ⁿ X ^ qⁿ` is a
power series (`Units.ramifiedHondaLogSeries`). For `q ≤ 1` the exponents `qⁿ` are not distinct, and
the series is `X` by convention. The condition `TauCeti.HasRamifiedHondaLog` on a series `g` is
stated without denominators, over a ring in which `π` need not be a unit. This file shows that over
a ring in which `π` is a unit, and for `q > 1`, it is the equation `ℓ(g(X)) = π ℓ(X)`.

## Main definitions

* `Units.ramifiedHondaLogSeries ϖ q`: the power series `∑ₙ ϖ⁻ⁿ X ^ qⁿ`, with coefficients
  `Units.coeff_ramifiedHondaLogSeries`, for `q > 1`; for `q ≤ 1` it is `X`.

## Main results

* `TauCeti.hasRamifiedHondaLog_iff_subst_eq`: for `q > 1`, a series `g` satisfies
  `TauCeti.HasRamifiedHondaLog` for the unit `ϖ` exactly when it has no constant term and
  `ℓ(g(X)) = ϖ ℓ(X)`.
* `Units.ramifiedHondaLog_eq_tsum_coeff_mul_pow`: for `q > 1`, the logarithm
  `Units.ramifiedHondaLog` is the value of the series.
* `Units.ramifiedHondaLogSeries_eq_linearizedSeries`: the series is the linearized series
  `TauCeti.linearizedSeries` with coefficients `ϖ⁻ⁿ`, for every `q`.
* `Units.toPowerSeries_hondaLog_eq_ramifiedHondaLogSeries`: for `ϖ = p` and `q = pʰ` with `h ≥ 1`
  the series is Honda's logarithm `TauCeti.hondaLog`.
* `TauCeti.twistedLog_eq_ramifiedHondaLogSeries`: for `ϖ = p` in a field, and any `q > 1`, it is the
  logarithm `TauCeti.twistedLog` in one variable.
* `Units.ramifiedHondaLogSeries_one`: for `ϖ = 1` and `q ≠ 0` it is `PowerSeries.sumXPowPow`.

## References

* M. Hazewinkel, *Formal groups and applications*, Academic Press, 1978, §2 and §8.
-/

public section

open PowerSeries TauCeti

namespace Units

section Semiring

variable {R : Type*} [Semiring R] (ϖ : Rˣ) {q : ℕ}

/-- The power series `∑ₙ ϖ⁻ⁿ X ^ qⁿ` for `q > 1`. In general its coefficient of `X ^ k` is `ϖ⁻ⁿ`
for `n = Nat.log q k` if `q ^ n = k`, and `0` otherwise, so for `q ≤ 1` it is `X`. -/
noncomputable def ramifiedHondaLogSeries (q : ℕ) : R⟦X⟧ :=
  linearizedSeries q fun n ↦ ((ϖ⁻¹ ^ n : Rˣ) : R)

/-- The series `∑ₙ ϖ⁻ⁿ X ^ qⁿ` is a linearized series. So, if `R` is a commutative ring and `q` is a
prime number which vanishes in `R`, the series is additive, by
`TauCeti.subst_add_linearizedSeries`. -/
theorem ramifiedHondaLogSeries_eq_linearizedSeries (q : ℕ) :
    ϖ.ramifiedHondaLogSeries q = linearizedSeries q fun n ↦ ((ϖ⁻¹ ^ n : Rˣ) : R) :=
  (rfl)

/-- The coefficient of `X ^ k` in `Units.ramifiedHondaLogSeries`, for every `q` and `k`. For `q > 1`
see also `Units.coeff_ramifiedHondaLogSeries_pow` and `Units.coeff_ramifiedHondaLogSeries_eq_zero`,
which are the simplification rules. -/
theorem coeff_ramifiedHondaLogSeries (q k : ℕ) : coeff k (ϖ.ramifiedHondaLogSeries q) =
    if q ^ Nat.log q k = k then ((ϖ⁻¹ ^ Nat.log q k : Rˣ) : R) else 0 := by
  simp only [ramifiedHondaLogSeries_eq_linearizedSeries, coeff_linearizedSeries, eq_comm]

/-- For `q > 1`, the coefficient of `X ^ qⁿ` in `∑ₙ ϖ⁻ⁿ X ^ qⁿ` is `ϖ⁻ⁿ`. -/
@[simp]
theorem coeff_ramifiedHondaLogSeries_pow (hq : 1 < q) (n : ℕ) :
    coeff (q ^ n) (ϖ.ramifiedHondaLogSeries q) = ((ϖ⁻¹ ^ n : Rˣ) : R) := by
  rw [ramifiedHondaLogSeries_eq_linearizedSeries, coeff_pow_linearizedSeries hq]

/-- The series `∑ₙ ϖ⁻ⁿ X ^ qⁿ` has no terms outside the degrees `qⁿ`. -/
@[simp]
theorem coeff_ramifiedHondaLogSeries_eq_zero {k : ℕ} (hk : ∀ n, q ^ n ≠ k) :
    coeff k (ϖ.ramifiedHondaLogSeries q) = 0 := by
  rw [ramifiedHondaLogSeries_eq_linearizedSeries, coeff_linearizedSeries_eq_zero]
  exact fun ⟨n, hn⟩ ↦ hk n hn.symm

@[simp]
theorem constantCoeff_ramifiedHondaLogSeries : constantCoeff (ϖ.ramifiedHondaLogSeries q) = 0 := by
  rw [ramifiedHondaLogSeries_eq_linearizedSeries, constantCoeff_linearizedSeries]

@[simp]
theorem coeff_one_ramifiedHondaLogSeries : coeff 1 (ϖ.ramifiedHondaLogSeries q) = 1 := by
  simp [ramifiedHondaLogSeries_eq_linearizedSeries]

/-- The series `∑ₙ ϖ⁻ⁿ X ^ qⁿ` is preserved by ring homomorphisms. -/
@[simp]
theorem map_ramifiedHondaLogSeries {S : Type*} [Semiring S] (φ : R →+* S) :
    (ϖ.ramifiedHondaLogSeries q).map φ = (Units.map (φ : R →* S) ϖ).ramifiedHondaLogSeries q := by
  simp only [ramifiedHondaLogSeries_eq_linearizedSeries, map_linearizedSeries]
  congr 1
  ext n
  simp [← map_inv]

/-- For `q > 1`, the logarithm `Units.ramifiedHondaLog` is the value of the power series
`∑ₙ ϖ⁻ⁿ X ^ qⁿ`. -/
theorem ramifiedHondaLog_eq_tsum_coeff_mul_pow [TopologicalSpace R] (hq : 1 < q) (b : R) :
    ϖ.ramifiedHondaLog q b = ∑' k, coeff k (ϖ.ramifiedHondaLogSeries q) * b ^ k := by
  rw [ramifiedHondaLog_def, ← (Nat.pow_right_injective hq).tsum_eq
    (f := fun k ↦ coeff k (ϖ.ramifiedHondaLogSeries q) * b ^ k)]
  · simp only [coeff_ramifiedHondaLogSeries_pow _ hq]
  · refine Function.support_subset_iff'.2 fun k hk ↦ ?_
    rw [coeff_ramifiedHondaLogSeries_eq_zero _ fun n hn ↦ hk ⟨n, hn⟩, zero_mul]

/-- For `q ≠ 0` and `ϖ = 1`, the series `∑ₙ ϖ⁻ⁿ X ^ qⁿ` is `PowerSeries.sumXPowPow`. This is
not a simplification rule, because the coefficients of the left-hand side have such rules. -/
theorem ramifiedHondaLogSeries_one (hq : q ≠ 0) :
    (1 : Rˣ).ramifiedHondaLogSeries q = sumXPowPow R q := by
  classical
  ext k
  rw [coeff_sumXPowPow]
  split_ifs with hk
  · obtain ⟨n, rfl⟩ := hk
    rcases (Nat.one_le_iff_ne_zero.2 hq).eq_or_lt with rfl | hq'
    · simp
    · simp [hq']
  · exact coeff_ramifiedHondaLogSeries_eq_zero _ (not_exists.1 hk)

end Semiring

/-- The series `Units.ramifiedHondaLogSeries` agrees with the partial sum over `n < N` of
`∑ₙ ϖ⁻ⁿ X ^ qⁿ` modulo `X ^ q ^ N`. -/
theorem X_pow_dvd_ramifiedHondaLogSeries_sub {R : Type*} [Ring R] (ϖ : Rˣ) (q N : ℕ) :
    X ^ q ^ N ∣ ϖ.ramifiedHondaLogSeries q -
      ∑ n ∈ Finset.range N, C ((ϖ⁻¹ ^ n : Rˣ) : R) * X ^ q ^ n := by
  rcases le_or_gt q 1 with hq | hq
  · -- For `q ≤ 1` the statement is about constant terms, or empty.
    interval_cases q
    · rcases N with _ | N <;> simp [X_dvd_iff]
    · simp [X_dvd_iff]
  refine X_pow_dvd_iff.2 fun m hm ↦ ?_
  simp only [map_sub, map_sum, coeff_C_mul, coeff_X_pow, sub_eq_zero]
  by_cases h : ∃ n, q ^ n = m
  · obtain ⟨n, rfl⟩ := h
    simp [hq, (Nat.pow_right_injective hq).eq_iff, (Nat.pow_lt_pow_iff_right hq).1 hm]
  · push Not at h
    simp [h, fun n ↦ (h n).symm]

end Units

namespace TauCeti

/-- For `q > 1` and a unit `ϖ`, a series `g` satisfies the congruences of
`TauCeti.HasRamifiedHondaLog` exactly when it has no constant term and `ℓ(g(X)) = ϖ ℓ(X)` for the
power series `ℓ = ∑ₙ ϖ⁻ⁿ X ^ qⁿ`. -/
theorem hasRamifiedHondaLog_iff_subst_eq {R : Type*} [CommRing R] {ϖ : Rˣ} {q : ℕ} (hq : 1 < q)
    {g : R⟦X⟧} : HasRamifiedHondaLog (ϖ : R) q g ↔ constantCoeff g = 0 ∧
      (ϖ.ramifiedHondaLogSeries q).subst g = C (ϖ : R) * ϖ.ramifiedHondaLogSeries q := by
  suffices h : constantCoeff g = 0 → ∀ N, (X ^ q ^ (N + 1) ∣
      ∑ k ∈ Finset.range (N + 1), C (ϖ : R) ^ (N - k) * g ^ q ^ k - (C (ϖ : R) ^ (N + 1) * X +
        ∑ k ∈ Finset.range (N + 1), C (ϖ : R) ^ (N - k) * X ^ q ^ (k + 1)) ↔
      X ^ q ^ (N + 1) ∣ (ϖ.ramifiedHondaLogSeries q).subst g -
        C (ϖ : R) * ϖ.ramifiedHondaLogSeries q) by
    refine ⟨fun hg ↦ ?_, fun ⟨hg₀, hg⟩ ↦ hasRamifiedHondaLog_iff.2 fun N ↦ (h hg₀ N).2 ?_⟩
    · have hg₀ := hg.constantCoeff_eq_zero (by omega)
      exact ⟨hg₀, eq_of_forall_X_pow_dvd_sub fun n ↦ (pow_dvd_pow X (Nat.lt_pow_self hq).le).trans
        ((h hg₀ n).1 (hasRamifiedHondaLog_iff.1 hg n))⟩
    · simp [hg]
  intro hg₀ N
  have hg : HasSubst g := .of_constantCoeff_zero' hg₀
  -- Modulo `X ^ q ^ (N + 1)`, both series `ℓ` can be replaced by partial sums.
  have h₁ := X_pow_dvd_subst hg₀ (ϖ.X_pow_dvd_ramifiedHondaLogSeries_sub q (N + 1))
  have h₂ := ((pow_dvd_pow X (Nat.pow_le_pow_right (by omega) (Nat.le_succ (N + 1)))).trans
    (ϖ.X_pow_dvd_ramifiedHondaLogSeries_sub q (N + 2))).mul_left (C (ϖ : R))
  have hS : (∑ n ∈ Finset.range (N + 1), C ((ϖ⁻¹ ^ n : Rˣ) : R) * X ^ q ^ n : R⟦X⟧).subst g =
      ∑ n ∈ Finset.range (N + 1), C ((ϖ⁻¹ ^ n : Rˣ) : R) * g ^ q ^ n := by
    have hC (r : R) : (C r).subst g = C r := subst_C r
    simp only [← coe_substAlgHom hg, map_sum, map_mul, map_pow, substAlgHom_X]
    simp only [coe_substAlgHom hg, hC]
  -- Multiplication by the unit `ϖ⁻ᴺ` turns the two sides of the congruence into partial sums.
  have hC := (Units.map (C (R := R) : R →* R⟦X⟧) ϖ).inv_pow_mul_sum_sub_eq q N X g
  simp only [← map_inv, ← map_pow, Units.coe_map, MonoidHom.coe_ofClass] at hC
  have hu := ((Units.map (C (R := R) : R →* R⟦X⟧) ϖ)⁻¹ ^ N).isUnit
  simp only [← map_inv, ← map_pow, Units.coe_map, MonoidHom.coe_ofClass] at hu
  rw [← hu.dvd_mul_left]
  simp only [← map_pow]
  rw [hC, ← hS]
  refine (dvd_iff_dvd_of_dvd_sub ?_).symm
  rw [subst_sub hg] at h₁
  convert dvd_sub h₁ h₂ using 1
  ring

/-- For a prime number `p`, or any natural number which is a unit `ϖ` of the `ℚ`-algebra `K`,
Honda's logarithm of height `h` is the series `∑ₙ ϖ⁻ⁿ X ^ qⁿ` with `q = pʰ`. -/
theorem _root_.Units.toPowerSeries_hondaLog_eq_ramifiedHondaLogSeries {K : Type*} [CommRing K]
    [Algebra ℚ K] (ϖ : Kˣ) {p : ℕ} (hϖ : (ϖ : K) = p) (h : ℕ+) :
    (hondaLog p h K).toPowerSeries = ϖ.ramifiedHondaLogSeries (p ^ (h : ℕ)) := by
  have hh : (h : ℕ) ≠ 0 := h.ne_zero
  rcases p.eq_zero_or_pos with rfl | hp₀
  · have : Subsingleton K :=
      subsingleton_of_zero_eq_one (isUnit_zero_iff.1 (by simpa [hϖ] using ϖ.isUnit))
    exact Subsingleton.elim _ _
  rcases (Nat.succ_le_of_lt hp₀).eq_or_lt with rfl | hp
  · ext k
    rcases eq_or_ne k 1 with rfl | hk
    · simp [hondaLog_def]
    · rw [hondaLog_def, coeff_hazewinkelLog_eq_zero _ (by simpa using hk.symm),
        ϖ.coeff_ramifiedHondaLogSeries_eq_zero (by simpa using hk.symm)]
  have hq : 1 < p ^ (h : ℕ) := Nat.one_lt_pow hh hp
  ext k
  by_cases hk : ∃ n, (p ^ (h : ℕ)) ^ n = k
  · obtain ⟨n, rfl⟩ := hk
    rw [ϖ.coeff_ramifiedHondaLogSeries_pow hq, ← pow_mul, mul_comm, coeff_hondaLog_pow_mul hp]
    refine (inv_pow ϖ n ▸ Units.inv_eq_of_mul_eq_one_right ?_).symm
    have hp' : (p : ℚ) ^ n ≠ 0 := by positivity
    have h₁ : (p : K) ^ n * algebraMap ℚ K ((p : ℚ) ^ n)⁻¹ = 1 := by
      simpa using congrArg (algebraMap ℚ K) (mul_inv_cancel₀ hp')
    rwa [Units.val_pow_eq_pow_val, hϖ, ← Algebra.algebraMap_eq_smul_one]
  · push Not at hk
    rw [ϖ.coeff_ramifiedHondaLogSeries_eq_zero hk, coeff_hondaLog_eq_zero hp h fun n ↦ ?_]
    rw [mul_comm, pow_mul]
    exact hk n

/-- For `q > 1` and a unit `ϖ = p` of a field, the series `∑ₙ ϖ⁻ⁿ X ^ qⁿ` is the logarithm
`TauCeti.twistedLog` in one variable. -/
theorem twistedLog_eq_ramifiedHondaLogSeries {K : Type*} [Field K] {p q : ℕ} (hq : 1 < q)
    {ϖ : Kˣ} (hϖ : (ϖ : K) = p) (ς : Unit → Unit) (x : Unit) :
    (twistedLog K p ς q x : K⟦X⟧) = ϖ.ramifiedHondaLogSeries q := by
  ext k
  by_cases hk : ∃ n, q ^ n = k
  · obtain ⟨n, rfl⟩ := hk
    rw [ϖ.coeff_ramifiedHondaLogSeries_pow hq,
      PowerSeries.coeff_def (s := Finsupp.single (ς^[n] x) (q ^ n)) (by simp),
      coeff_single_iterate_twistedLog hq]
    simp [hϖ]
  · push Not at hk
    rw [ϖ.coeff_ramifiedHondaLogSeries_eq_zero hk,
      PowerSeries.coeff_def (s := Finsupp.single () k) (by simp), coeff_twistedLog_of_ne]
    intro n h
    exact hk n (by simpa using (congrArg Finsupp.degree h).symm)

end TauCeti
