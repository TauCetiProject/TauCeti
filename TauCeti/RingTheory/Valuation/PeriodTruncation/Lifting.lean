/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.Integers
import TauCeti.Data.ENat.Monoid
import TauCeti.RingTheory.AdicCompletion.Newton
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.Valuation.PeriodTruncation.Basic

/-!
# Hensel lifting and period-ideal precision in discrete valuation rings

This module provides multivariable Hensel lifting for Fontaine's exact period equations
`z t ^ p = (-p) ^ (weight t) * ∑ s, Amat s t * z s` over an adically complete discrete valuation
ring `O₁`, together with the comparison translating the multiplicative period-ideal cutoff
`v₁ x ^ (p - 1) < v₁ p ^ r` into a power of the maximal ideal of `O₁`.

## Main results

* `TauCeti.IsDiscreteValuationRing.add_pow_sub_pow_mem_maximalIdeal_pow`: DVR specialization of
  `Valuation.valuation_pow_sub_pow_lt`, giving `(z + δ) ^ p - z ^ p ∈ 𝔪 ^ (e * w + m₀ + n + 1)`.
* `TauCeti.IsDiscreteValuationRing.exists_exact_lift_of_isAdicComplete`: multivariable Newton/Hensel
  lifting for approximate solutions of `z t ^ p = (-p) ^ (weight t) * ∑ s, Amat s t * z s` when
  `IsUnit Amat.det` and `e * r < (p - 1) * m₀`.
* `Valuation.Integers.pow_sub_one_lt_pow_iff_mem_maximalIdeal_pow`: equivalence between the
  period-ideal condition `v₁ x ^ (p - 1) < v₁ p ^ r` on `O₁` and membership in
  `𝔪 ^ ((e * r) / (p - 1) + 1)`.
-/

public section

namespace TauCeti.IsDiscreteValuationRing

section Hensel

open Valuation _root_.IsLocalRing IsDedekindDomain.HeightOneSpectrum

/-- DVR specialization of `Valuation.valuation_pow_sub_pow_lt`: if `z ^ p = (-p) ^ w * q` and
`δ ∈ maximalIdeal O₁ ^ (m₀ + n)` with `w ≤ r < p - 1`, `(p : O₁) = u_p * ϖ ^ e`, and
`e * r < (p - 1) * m₀`, then `(z + δ) ^ p - z ^ p ∈ maximalIdeal O₁ ^ (e * w + m₀ + n + 1)`. -/
theorem add_pow_sub_pow_mem_maximalIdeal_pow {O₁ : Type*} [CommRing O₁] [IsDomain O₁]
    [_root_.IsDiscreteValuationRing O₁] {p r w e m₀ n : ℕ} [hp : Fact p.Prime] (hr : r + 1 < p)
    (he : 1 ≤ e) (hw : w ≤ r) (hm0 : e * r < (p - 1) * m₀) {ϖ u_p : O₁}
    (hϖ : Irreducible ϖ) (hu_p : IsUnit u_p) (hp_fac : (p : O₁) = u_p * ϖ ^ e)
    {z q δ : O₁} (hz : z ^ p = (-(p : O₁)) ^ w * q)
    (hδ : δ ∈ maximalIdeal O₁ ^ (m₀ + n)) :
    (z + δ) ^ p - z ^ p ∈ maximalIdeal O₁ ^ (e * w + m₀ + n + 1) := by
  -- Evaluate the normalized `𝔪`-adic valuation `v₀` at `ϖ`, `u_p`, and `p`.
  let v₀ := (_root_.IsDiscreteValuationRing.maximalIdeal O₁).valuation (FractionRing O₁)
  let ι : O₁ →+* FractionRing O₁ := algebraMap O₁ (FractionRing O₁)
  have hϖ_val : v₀ (ι ϖ) = WithZero.exp (-1 : ℤ) := by
    rw [valuation_of_algebraMap]
    exact intValuation_singleton _ hϖ.ne_zero hϖ.maximalIdeal_eq
  have hu_val : v₀ (ι u_p) = 1 :=
    (valuation_eq_one_iff_notMem _).2 (notMem_maximalIdeal.2 hu_p)
  have hp_val : v₀ (p : FractionRing O₁) = WithZero.exp (-(e : ℤ)) := by
    have hp' := congrArg ι hp_fac
    rw [map_natCast, map_mul, map_pow] at hp'
    rw [hp', map_mul, map_pow, hu_val, one_mul, hϖ_val, ← WithZero.exp_nsmul, nsmul_eq_mul,
      mul_neg_one]
  -- Check the hypotheses of `Valuation.valuation_pow_sub_pow_lt` for `Mval = ι (ϖ ^ (m₀ + n))`.
  have hp0 : (p : FractionRing O₁) ≠ 0 := by
    rw [← map_natCast ι, hp_fac]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero
      (mul_ne_zero hu_p.ne_zero (pow_ne_zero e hϖ.ne_zero)))
  have hp1 : v₀ (p : FractionRing O₁) < 1 := by
    rw [hp_val, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have hMpos : 0 < v₀ (ι (ϖ ^ (m₀ + n))) := by
    rw [map_pow, map_pow, hϖ_val, ← WithZero.exp_nsmul]
    exact WithZero.zero_lt_coe _
  have hδM : v₀ (ι δ) ≤ v₀ (ι (ϖ ^ (m₀ + n))) := by
    rw [valuation_of_algebraMap, map_pow, map_pow, hϖ_val, ← WithZero.exp_nsmul, nsmul_eq_mul,
      mul_neg_one]
    exact (intValuation_le_pow_iff_mem _ δ (m₀ + n)).2 hδ
  have ha : v₀ (ι z) ^ p ≤ v₀ (p : FractionRing O₁) ^ w := by
    have hz' := congrArg ι hz
    simp only [map_pow, map_mul] at hz'
    rw [← _root_.map_pow, hz', map_mul, map_pow, _root_.map_neg, v₀.map_neg, _root_.map_natCast]
    exact mul_le_of_le_one_right zero_le (valuation_le_one _ q)
  have hM : v₀ (ι (ϖ ^ (m₀ + n))) ^ (p - 1) < v₀ (p : FractionRing O₁) ^ r := by
    rw [map_pow, map_pow, hϖ_val, hp_val, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul,
      ← WithZero.exp_nsmul, WithZero.exp_lt_exp]
    simp only [nsmul_eq_mul]
    have hlt : e * r < (m₀ + n) * (p - 1) := by
      nlinarith [hm0, Nat.zero_le n, hp.out.one_lt]
    zify at hlt ⊢
    linarith
  -- Convert the resulting strict valuation bound into `maximalIdeal O₁ ^ (e * w + m₀ + n + 1)`.
  have hlt := valuation_pow_sub_pow_lt v₀ hp0 hp1 hr hw hMpos hδM ha hM
  simp only [← _root_.map_add, ← _root_.map_pow, ← _root_.map_sub] at hlt
  rw [valuation_of_algebraMap] at hlt
  have hrhs : v₀ ((p : FractionRing O₁) ^ w) * v₀ (ι (ϖ ^ (m₀ + n))) =
      WithZero.exp (-((e * w + m₀ + n : ℕ) : ℤ)) := by
    rw [map_pow, hp_val, map_pow, map_pow, hϖ_val, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul,
      ← WithZero.exp_add]
    congr 1
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [hrhs] at hlt
  -- `(_root_.IsDiscreteValuationRing.maximalIdeal O₁).asIdeal` is `maximalIdeal O₁`.
  have hmem : (z + δ) ^ p - z ^ p ∈
      (_root_.IsDiscreteValuationRing.maximalIdeal O₁).asIdeal ^ (e * w + m₀ + n + 1) := by
    simpa [add_assoc] using
      (_root_.IsDiscreteValuationRing.maximalIdeal O₁).intValuation_lt_exp_iff_mem_succ.1 hlt
  exact hmem

private lemma exists_neg_natCast_pow_mul_mem {O₁ : Type*} [CommRing O₁] [IsDomain O₁]
    [_root_.IsDiscreteValuationRing O₁] {p w e m : ℕ} {ϖ u_p x : O₁}
    (hϖ : Irreducible ϖ) (hu_p : IsUnit u_p) (hp_fac : (p : O₁) = u_p * ϖ ^ e)
    (hx : x ∈ maximalIdeal O₁ ^ (e * w + m)) :
    ∃ err ∈ maximalIdeal O₁ ^ m, (-(p : O₁)) ^ w * err = x := by
  have hneg_fac : -(p : O₁) = (-u_p) * ϖ ^ e := by rw [hp_fac, neg_mul]
  exact TauCeti.IsLocalRing.exists_mul_pow_mem_maximalIdeal_pow hϖ.maximalIdeal_eq
    hu_p.neg hneg_fac hx

private lemma exists_scalar_correction {O₁ : Type*} [CommRing O₁] [IsDomain O₁]
    [_root_.IsDiscreteValuationRing O₁] {p r w e m₀ : ℕ} [Fact p.Prime] (hr : r + 1 < p)
    (he : 1 ≤ e) (hw : w ≤ r) (hm0 : e * r < (p - 1) * m₀) {ϖ u_p : O₁}
    (hϖ : Irreducible ϖ) (hu_p : IsUnit u_p) (hp_fac : (p : O₁) = u_p * ϖ ^ e)
    {z₀ q₀ : O₁} (hz₀ : z₀ ^ p = (-(p : O₁)) ^ w * q₀) (y : O₁) :
    ∃ g : O₁, ϖ ∣ g ∧
      (-(p : O₁)) ^ w * (ϖ ^ m₀ * g) = (z₀ + ϖ ^ m₀ * y) ^ p - z₀ ^ p ∧
      (y = 0 → g = 0) := by
  by_cases hy0 : y = 0
  · subst hy0
    exact ⟨0, dvd_zero ϖ, by simp, fun _ => rfl⟩
  have hδ : ϖ ^ m₀ * y ∈ maximalIdeal O₁ ^ (m₀ + 0) := by
    rw [TauCeti.IsLocalRing.mem_maximalIdeal_pow_iff_dvd hϖ.maximalIdeal_eq, add_zero]
    exact ⟨y, rfl⟩
  have hmem : (z₀ + ϖ ^ m₀ * y) ^ p - z₀ ^ p ∈ maximalIdeal O₁ ^ (e * w + (m₀ + 1)) := by
    simpa [add_assoc] using
      add_pow_sub_pow_mem_maximalIdeal_pow hr he hw hm0 hϖ hu_p hp_fac hz₀ hδ
  obtain ⟨err, herr_mem, herr_eq⟩ := exists_neg_natCast_pow_mul_mem hϖ hu_p hp_fac hmem
  rw [TauCeti.IsLocalRing.mem_maximalIdeal_pow_iff_dvd hϖ.maximalIdeal_eq, pow_succ] at herr_mem
  obtain ⟨g₀, hg₀⟩ := herr_mem
  refine ⟨ϖ * g₀, dvd_mul_right ϖ g₀, ?_, fun h => absurd h hy0⟩
  rw [← herr_eq, hg₀]
  ring

private lemma pow_dvd_scalar_correction_sub {O₁ : Type*} [CommRing O₁] [IsDomain O₁]
    [_root_.IsDiscreteValuationRing O₁] {p r w e m₀ k : ℕ} [Fact p.Prime] (hr : r + 1 < p)
    (he : 1 ≤ e) (hw : w ≤ r) (hm0 : e * r < (p - 1) * m₀) {ϖ u_p : O₁}
    (hϖ : Irreducible ϖ) (hu_p : IsUnit u_p) (hp_fac : (p : O₁) = u_p * ϖ ^ e)
    {z₀ q₀ y y' g g' : O₁} (hz₀ : z₀ ^ p = (-(p : O₁)) ^ w * q₀)
    (hg : (-(p : O₁)) ^ w * (ϖ ^ m₀ * g) = (z₀ + ϖ ^ m₀ * y) ^ p - z₀ ^ p)
    (hg' : (-(p : O₁)) ^ w * (ϖ ^ m₀ * g') = (z₀ + ϖ ^ m₀ * y') ^ p - z₀ ^ p)
    (hyy' : ϖ ^ k ∣ y' - y) : ϖ ^ (k + 1) ∣ g' - g := by
  have hpO0 : (p : O₁) ≠ 0 := by
    rw [hp_fac]
    exact mul_ne_zero hu_p.ne_zero (pow_ne_zero e hϖ.ne_zero)
  have hc0 : ϖ ^ m₀ ≠ 0 := pow_ne_zero m₀ hϖ.ne_zero
  have hnegp_pow : (-(p : O₁)) ^ w ≠ 0 := pow_ne_zero w (neg_ne_zero.2 hpO0)
  let c : O₁ := ϖ ^ m₀
  let z : O₁ := z₀ + c * y
  let q : O₁ := q₀ + c * g
  let δ : O₁ := c * (y' - y)
  have hshift : z + δ = z₀ + c * y' := by dsimp [z, δ]; ring
  have hz : z ^ p = (-(p : O₁)) ^ w * q := by
    dsimp [z, q, c]
    rw [mul_add, ← hz₀, hg]
    ring
  have hδ : δ ∈ maximalIdeal O₁ ^ (m₀ + k) := by
    rw [TauCeti.IsLocalRing.mem_maximalIdeal_pow_iff_dvd hϖ.maximalIdeal_eq, pow_add]
    exact mul_dvd_mul_left c hyy'
  have hmem : (z₀ + c * y') ^ p - (z₀ + c * y) ^ p ∈
      maximalIdeal O₁ ^ (e * w + (m₀ + (k + 1))) := by
    have hexp : e * w + m₀ + k + 1 = e * w + (m₀ + (k + 1)) := by omega
    rw [← hshift, ← hexp]
    exact add_pow_sub_pow_mem_maximalIdeal_pow hr he hw hm0 hϖ hu_p hp_fac hz hδ
  obtain ⟨err, herr_mem, herr_eq⟩ := exists_neg_natCast_pow_mul_mem hϖ hu_p hp_fac hmem
  have hmul : (-(p : O₁)) ^ w * (c * (g' - g)) = (-(p : O₁)) ^ w * err := by
    rw [mul_sub, mul_sub, hg', hg, herr_eq]
    ring
  have hcerr : c * (g' - g) = err := mul_left_cancel₀ hnegp_pow hmul
  rw [TauCeti.IsLocalRing.mem_maximalIdeal_pow_iff_dvd hϖ.maximalIdeal_eq, pow_add] at herr_mem
  obtain ⟨w', hw'⟩ := herr_mem
  exact ⟨w', mul_left_cancel₀ hc0 (by rw [hcerr, hw']; ring)⟩

/-- Multivariable Hensel lifting over an adically complete discrete valuation ring `O₁`:
given an approximate solution `z₀` of `z t ^ p = (-p) ^ (weight t) * ∑ s, Amat s t * z s`
modulo `maximalIdeal O₁ ^ m₀` with `e * r < (p - 1) * m₀` and `IsUnit Amat.det`, there exists an
exact solution `z` congruent to `z₀` modulo `maximalIdeal O₁ ^ m₀`. -/
theorem exists_exact_lift_of_isAdicComplete {O₁ ι : Type*} [CommRing O₁] [IsDomain O₁]
    [_root_.IsDiscreteValuationRing O₁] [IsAdicComplete (maximalIdeal O₁) O₁]
    [Fintype ι] [DecidableEq ι] {p r e m₀ : ℕ} [Fact p.Prime] (hr : r + 1 < p) (he : 1 ≤ e)
    {weight : ι → ℕ} (hw : ∀ t, weight t ≤ r) (hm0 : e * r < (p - 1) * m₀) {ϖ u_p : O₁}
    (hϖ : Irreducible ϖ) (hu_p : IsUnit u_p) (hp_fac : (p : O₁) = u_p * ϖ ^ e)
    {Amat : Matrix ι ι O₁} (hAmat : IsUnit Amat.det) (z₀ q₀ : ι → O₁)
    (hz₀ : ∀ t, z₀ t ^ p = (-(p : O₁)) ^ weight t * q₀ t)
    (hu₀ : ∀ t, (∑ s, Amat s t * z₀ s) - q₀ t ∈ maximalIdeal O₁ ^ m₀) :
    ∃ z : ι → O₁, (∀ t, z t - z₀ t ∈ maximalIdeal O₁ ^ m₀) ∧
      (∀ t, z t ^ p = (-(p : O₁)) ^ weight t * ∑ s, Amat s t * z s) := by
  have _ : IsAdicComplete (Ideal.span {ϖ}) O₁ := hϖ.maximalIdeal_eq ▸ inferInstance
  -- Parametrize `z = z₀ + ϖ ^ m₀ * y` with initial defect `r₀` and higher-order error `g`.
  let c : O₁ := ϖ ^ m₀
  have hr₀_ex : ∀ t, ∃ r₀ : O₁, c * r₀ = (∑ s, Amat s t * z₀ s) - q₀ t := fun t => by
    obtain ⟨r₀, hr₀⟩ := (TauCeti.IsLocalRing.mem_maximalIdeal_pow_iff_dvd hϖ.maximalIdeal_eq).1
      (hu₀ t)
    exact ⟨r₀, hr₀.symm⟩
  choose r₀ hr₀ using hr₀_ex
  have hg_ex : ∀ (t : ι) (y : O₁), ∃ g : O₁, ϖ ∣ g ∧
      (-(p : O₁)) ^ weight t * (c * g) = (z₀ t + c * y) ^ p - z₀ t ^ p ∧ (y = 0 → g = 0) :=
    fun t y => exists_scalar_correction hr he (hw t) hm0 hϖ hu_p hp_fac (hz₀ t) y
  choose g hg_dvd hg_eq hg_zero using hg_ex
  -- Define `F y = 0` with invertible Jacobian `Amat.transpose` and Newton seed `y₀`.
  let F : (ι → O₁) → (ι → O₁) := fun y t => r₀ t + (Amat.transpose.mulVec y) t - g t (y t)
  let y₀ : ι → O₁ := -(Amat.transpose⁻¹.mulVec (F 0))
  have hAT : IsUnit Amat.transpose.det := Matrix.isUnit_det_transpose Amat hAmat
  have hF0 : F 0 = r₀ := funext fun t => by simp [F, hg_zero t 0 rfl]
  have hy₀_mul : Amat.transpose.mulVec y₀ = -r₀ := by
    simp only [y₀, hF0, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hAT, Matrix.one_mulVec]
  -- Verify `ϖ ∣ F y₀` and that differences satisfy the multivariable Newton contraction `hA`.
  have h₀ : ∀ t, ϖ ∣ F y₀ t := fun t => by
    have ht := congrFun hy₀_mul t
    simp only [F, ht, Pi.neg_apply, add_neg_cancel, zero_sub, dvd_neg]
    exact hg_dvd t (y₀ t)
  have hA : ∀ u u' : (ι → O₁), (∀ i, ϖ ∣ u i - y₀ i) → (∀ i, ϖ ∣ u' i - y₀ i) →
      ∀ k : ℕ, 1 ≤ k → (∀ i, ϖ ^ k ∣ u' i - u i) →
        ∀ i, ϖ ^ (k + 1) ∣ F u' i - F u i - (Amat.transpose.mulVec (u' - u)) i := by
    intro y y' _ _ k _ hyy' t
    have hFsub :
        F y' t - F y t - (Amat.transpose.mulVec (y' - y)) t = -(g t (y' t) - g t (y t)) := by
      simp only [F, Matrix.mulVec_sub, Pi.sub_apply]
      ring
    rw [hFsub, dvd_neg]
    exact pow_dvd_scalar_correction_sub hr he (hw t) hm0 hϖ hu_p hp_fac (hz₀ t)
      (hg_eq t (y t)) (hg_eq t (y' t)) (hyy' t)
  -- Run multivariable Newton iteration and translate `F y = 0` back to the exact equations.
  obtain ⟨y, ⟨_, hFy⟩, -⟩ :=
    TauCeti.IsAdicComplete.existsUnique_eq_zero_of_isUnit_det ϖ F hAT y₀ h₀ hA
  refine ⟨fun t => z₀ t + c * y t, fun t => ?_, fun t => ?_⟩
  · rw [add_sub_cancel_left, TauCeti.IsLocalRing.mem_maximalIdeal_pow_iff_dvd hϖ.maximalIdeal_eq]
    exact ⟨y t, rfl⟩
  · have hFt := congrFun hFy t
    simp only [F, Pi.zero_apply, sub_eq_zero, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply] at hFt
    have hq_eq : q₀ t + c * g t (y t) = ∑ s, Amat s t * (z₀ s + c * y s) := by
      rw [← hFt, mul_add, hr₀ t]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm (Amat _ t) c]
      ring
    rw [← hq_eq, mul_add, ← hz₀ t, hg_eq t (y t)]
    ring

end Hensel

end TauCeti.IsDiscreteValuationRing

namespace Valuation.Integers

section PrecisionComparison

open IsLocalRing

/-- For a discrete valuation ring `O₁` realizing the integers of `(E₁, v₁)`
(`hv₁ : v₁.Integers O₁`), with `(p : O₁) = u_p * ϖ ^ e`, the period-ideal cutoff
`v₁ x ^ (p - 1) < v₁ p ^ r` for `x : O₁` coincides with membership in
`maximalIdeal O₁ ^ ((e * r) / (p - 1) + 1)`. -/
theorem pow_sub_one_lt_pow_iff_mem_maximalIdeal_pow {O₁ E₁ Γ₀ : Type*} [CommRing O₁] [IsDomain O₁]
    [IsDiscreteValuationRing O₁] [Field E₁] [LinearOrderedCommGroupWithZero Γ₀]
    [Algebra O₁ E₁] {v₁ : Valuation E₁ Γ₀} (hv₁ : v₁.Integers O₁)
    {p r e : ℕ} (hp : 1 < p) {ϖ u_p : O₁} (hϖ : Irreducible ϖ) (hu_p : IsUnit u_p)
    (hp_fac : (p : O₁) = u_p * ϖ ^ e) (x : O₁) :
    v₁ (algebraMap O₁ E₁ x) ^ (p - 1) < v₁ (p : E₁) ^ r ↔
      x ∈ maximalIdeal O₁ ^ ((e * r) / (p - 1) + 1) := by
  have haddVal_p :
      IsDiscreteValuationRing.addVal O₁ ((p : O₁) ^ r) = ((e * r : ℕ) : ℕ∞) := by
    rw [AddValuation.map_pow, IsDiscreteValuationRing.addVal_def (p : O₁) hu_p.unit hϖ e
      hp_fac, nsmul_eq_mul, ← Nat.cast_mul, mul_comm]
  have haddVal_x :
      IsDiscreteValuationRing.addVal O₁ (x ^ (p - 1)) =
        (p - 1) • IsDiscreteValuationRing.addVal O₁ x :=
    AddValuation.map_pow _ _ _
  calc
    v₁ (algebraMap O₁ E₁ x) ^ (p - 1) < v₁ (p : E₁) ^ r
        ↔ ¬ v₁ (algebraMap O₁ E₁ ((p : O₁) ^ r)) ≤ v₁ (algebraMap O₁ E₁ (x ^ (p - 1))) := by
          simp [not_le]
    _ ↔ ¬ (x ^ (p - 1) ∣ (p : O₁) ^ r) := not_congr hv₁.dvd_iff_le.symm
    _ ↔ ¬ (IsDiscreteValuationRing.addVal O₁ (x ^ (p - 1)) ≤
          IsDiscreteValuationRing.addVal O₁ ((p : O₁) ^ r)) :=
          not_congr IsDiscreteValuationRing.addVal_le_iff_dvd.symm
    _ ↔ IsDiscreteValuationRing.addVal O₁ ((p : O₁) ^ r) <
          IsDiscreteValuationRing.addVal O₁ (x ^ (p - 1)) := not_le
    _ ↔ ((e * r : ℕ) : ℕ∞) <
          ((p - 1 : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal O₁ x := by
          rw [haddVal_p, haddVal_x, nsmul_eq_mul]
    _ ↔ (((e * r) / (p - 1) + 1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal O₁ x :=
          ENat.natCast_lt_natCast_mul_iff (Nat.sub_pos_of_lt hp) _
    _ ↔ x ∈ maximalIdeal O₁ ^ ((e * r) / (p - 1) + 1) :=
          TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.symm

end PrecisionComparison

end Valuation.Integers
