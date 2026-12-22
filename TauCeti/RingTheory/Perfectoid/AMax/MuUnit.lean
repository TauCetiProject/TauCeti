/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.AwayPeriod

/-!
# The cyclotomic period of `A_max` is `μ` times a unit

Let `S` be a perfect ring of characteristic `p` and `ε : S`, with `μ = [ε] - 1` and
`τ = φ⁻¹(μ) = [ε ^ (1 / p)] - 1`. In `A_max = AMax p ε`, `μ = p τ (ξ / p)`
(`AMax.algebraMap_mu_eq_natCast_mul`) and `τ (ξ / p)` lies in the Jacobson radical
(`AMax.frobeniusEquiv_symm_mu_mul_xiDivP_mem_jacobson`), since `p ∣ τ ^ (p - 1)`.

The image in `A_max` of the crystalline period `t = log[ε] = ∑_{n ≥ 1} (-1) ^ (n + 1) μ ^ n / n`
is therefore `μ` times the convergent series
`u = ∑_{n ≥ 0} (-1) ^ n p ^ n / (n + 1) (τ (ξ / p)) ^ n`, which is a unit since `u - 1` lies in
the Jacobson radical. Hence `t` and `μ` are associated in `A_max` and in `B⁺_max`, and the
localization `B⁺_max[1/t]` is also the localization of `B⁺_max` away from `μ`. No hypothesis on
`ε` is needed, and `p = 2` is included.

## Main results

* `TauCeti.Perfectoid.associated_toAMax_cyclotomicLogarithm_mu`: `t = log[ε]` is associated to
  `μ` in `A_max`.
* `TauCeti.Perfectoid.associated_toBMaxPlus_bCrisPlusPeriod_mu`: the same in `B⁺_max`.
* `TauCeti.Perfectoid.BMaxAwayPeriod.isLocalization_away_mu`: `B⁺_max[1/t]` is the localization
  of `B⁺_max` away from `μ`.

## Provenance

The community Riemann hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descending from `grh-lean`, https://github.com/lsernau/grh-lean) defines `B_max` as the
localization `B⁺[1/μ]` (`New.Period.Bmax` in
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean`).
Here `B_max` is the localization at the logarithmic period, and the presentation `B⁺[1/μ]` is
proved from the unit relation `log[ε] = μ u` by the series argument above.
-/

public section

open _root_.WittVector

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [Algebra ℤ_[p] (WittVector p S)]

local notation "W" => WittVector p S

/-- The coefficients `a n = (-1) ^ n g n (τ (ξ / p)) ^ n` of the quotient `t / μ = ∑ n! a n` in
`A_max`, where `γ_(n + 1)(p) = p g n` in `ℤ_p` and `τ = φ⁻¹(μ)`. -/
private noncomputable def AMax.cyclotomicLogarithmDivMuCoeff (ε : S) (g : ℕ → ℤ_[p]) (n : ℕ) :
    AMax p ε :=
  (-1) ^ n * algebraMap ℤ_[p] (AMax p ε) (g n) *
    (algebraMap W (AMax p ε) ((frobeniusEquiv p S).symm (mu p ε)) * AMax.xiDivP p ε) ^ n

/-- Given `g` with `γ_(n + 1)(p) = p g n` in `ℤ_p`, the image in `A_max` of the partial sum up to
index `N` of the series for `t = log[ε]` is `μ` times `∑ n < N, n! a n`, where
`a = AMax.cyclotomicLogarithmDivMuCoeff p ε g`. -/
private theorem toAMax_cyclotomicLogarithm_partialSum_eq_mu_mul (ε : S) {g : ℕ → ℤ_[p]}
    (hg : ∀ n, (PadicInt.dividedPowers p).dpow (n + 1) (p : ℤ_[p]) = p * g n) (N : ℕ) :
    toAMax p ε (algebraMap (periodPDEnvelope p W (xi p ε))
      (periodPDEnvelopeCompletion p W (xi p ε)) (∑ n ∈ Finset.range N,
        (-1) ^ n * (n.factorial : periodPDEnvelope p W (xi p ε)) *
          (algebraMap W _ ((frobeniusEquiv p S).symm (mu p ε)) ^ (n + 1) *
            periodPDEnvelope.dp p W (xi p ε) (n + 1)))) =
      algebraMap W (AMax p ε) (mu p ε) * ∑ n ∈ Finset.range N,
        (n.factorial : AMax p ε) * AMax.cyclotomicLogarithmDivMuCoeff p ε g n := by
  rw [map_sum, map_sum, Finset.mul_sum, AMax.algebraMap_mu_eq_natCast_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, toAMax_dp,
    ← IsScalarTower.algebraMap_apply, AlgHom.commutes, hg, AMax.cyclotomicLogarithmDivMuCoeff]
  ring

/-- The image in `A_max` of the crystalline period `t = log[ε]` is associated to `μ = [ε] - 1`:
`t = μ u` for the unit `u = ∑_{n ≥ 0} (-1) ^ n p ^ n / (n + 1) (φ⁻¹(μ) (ξ / p)) ^ n`. -/
theorem associated_toAMax_cyclotomicLogarithm_mu (ε : S) :
    Associated (toAMax p ε (cyclotomicLogarithm p ε)) (algebraMap W (AMax p ε) (mu p ε)) := by
  -- `γ_(n + 1)(p) = p g n` in `ℤ_p`
  have hg (n : ℕ) : ∃ c : ℤ_[p], (PadicInt.dividedPowers p).dpow (n + 1) (p : ℤ_[p]) = p * c :=
    Ideal.mem_span_singleton.mp ((PadicInt.dividedPowers p).dpow_mem (Nat.succ_ne_zero n)
      (Ideal.mem_span_singleton_self _))
  choose g hg using hg
  have hg0 : g 0 = 1 := by
    have h := hg 0
    rw [zero_add, (PadicInt.dividedPowers p).dpow_one (Ideal.mem_span_singleton_self _)] at h
    exact (mul_eq_left₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).mp h.symm
  -- `t = μ v` with `v = ∑ n! a n`, and `v` is `∑ n < p, n! a n` modulo `p`
  obtain ⟨v, hv, hvp⟩ := exists_toAMax_cyclotomicLogarithm_eq_add_mul p ε
    (AMax.cyclotomicLogarithmDivMuCoeff p ε g) 0 _ 0 fun N ↦ by
      rw [add_zero, zero_add, toAMax_cyclotomicLogarithm_partialSum_eq_mu_mul p ε hg]
  rw [zero_add] at hv
  have hvp := hvp (k := 1) (N := p) (pow_one p).le
  rw [pow_one] at hvp
  -- `v - 1` lies in the Jacobson radical: modulo `p` it is a multiple of `τ (ξ / p)`
  set J := Ring.jacobson (AMax p ε)
  have hx := AMax.frobeniusEquiv_symm_mu_mul_xiDivP_mem_jacobson p ε
  have hu : IsUnit v := by
    refine Ideal.isUnit_of_sub_one_mem_jacobson _ ?_
    rw [← sub_add_sub_cancel _ (∑ n ∈ Finset.range p, (n.factorial : AMax p ε) *
      AMax.cyclotomicLogarithmDivMuCoeff p ε g n)]
    refine J.add_mem (IsAdicComplete.le_jacobson _ hvp) ?_
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Fact.out : p.Prime).pos]
    simp only [AMax.cyclotomicLogarithmDivMuCoeff, hg0, Nat.factorial_zero, pow_zero, map_one,
      Nat.cast_one, mul_one, add_sub_cancel_left]
    exact J.sum_mem fun n hn ↦
      J.mul_mem_left _ (J.mul_mem_left _ (J.pow_mem_of_mem hx _ (Finset.mem_Ico.mp hn).1))
  exact (Associated.symm ⟨hu.unit, by rw [IsUnit.unit_spec, hv]⟩)

/-- The period `t` of `B⁺_max` is associated to `μ = [ε] - 1`. -/
theorem associated_toBMaxPlus_bCrisPlusPeriod_mu (ε : S) :
    Associated (toBMaxPlus p ε (bCrisPlusPeriod p ε)) (algebraMap W (BMaxPlus p ε) (mu p ε)) := by
  rw [bCrisPlusPeriod_def, toBMaxPlus_algebraMap,
    IsScalarTower.algebraMap_apply W (AMax p ε) (BMaxPlus p ε)]
  exact (associated_toAMax_cyclotomicLogarithm_mu p ε).map _

/-- `B⁺_max[1/t]` is the localization of `B⁺_max` away from `μ = [ε] - 1`. -/
instance BMaxAwayPeriod.isLocalization_away_mu (ε : S) :
    IsLocalization.Away (algebraMap W (BMaxPlus p ε) (mu p ε)) (BMaxAwayPeriod p ε) :=
  IsLocalization.Away.of_associated (associated_toBMaxPlus_bCrisPlusPeriod_mu p ε)

end TauCeti.Perfectoid
