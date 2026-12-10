/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.ACris
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Logarithm.Basic
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.Perfectoid.AMax.Reduction
import TauCeti.RingTheory.Perfectoid.AMax.Theta
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Factorial

/-!
# The cyclotomic period in `A_max`

Let `S` be a perfect ring of characteristic `p` and `ε : S`. In `A_max = AMax p ε` the image of
the crystalline period `t = log[ε]` under `toAMax` is congruent to `μ = [ε] - 1` modulo
`(ξ / p)²`. When `S` is the tilt of a `p`-adically complete ring `A` on which Fontaine's map kills
`ξ`, `ξ` is regular modulo `p`, and `ε ^ (1 / p)` does not untilt to `1`, the period is nonzero in
`A_max` and in `B⁺_max`. If moreover `A` is a domain and `ξ` generates the kernel of Fontaine's
map, the period is a nonzerodivisor of `B⁺_max`.

Since `μ = ξ φ⁻¹(μ) = p (ξ / p) φ⁻¹(μ)`, the congruence gives the factorization
`t = (ξ / p) (p φ⁻¹(μ) + (ξ / p) w)` in `A_max` (`exists_toAMax_cyclotomicLogarithm_eq_xiDivP_mul`).
Cancelling the nonzerodivisor `ξ / p`, reducing the residual factor `p φ⁻¹(μ) + (ξ / p) w` modulo
`p` and then applying Fontaine's map shows that it is nonzero, hence that `t` is nonzero. Since
`ξ / p` is a nonzerodivisor, the same factorization reduces the question whether `t` is a
nonzerodivisor of `B⁺_max` to the residual factor `u`, whose image `p θ(φ⁻¹(μ))` under `θ` is a
nonzerodivisor of `A[1/p]`; such an element is a nonzerodivisor of `B⁺_max` by
`BMaxPlus.mem_nonZeroDivisors_of_theta_mem_nonZeroDivisors`.

## Main results

* `TauCeti.Perfectoid.exists_toAMax_cyclotomicLogarithm_eq`: `t = μ + (ξ / p)² w` in `A_max`.
* `TauCeti.Perfectoid.exists_toAMax_cyclotomicLogarithm_eq_xiDivP_mul`: the factorization
  `t = (ξ / p) (p φ⁻¹(μ) + (ξ / p) w)` in `A_max`.
* `TauCeti.Perfectoid.frobenius_toBMaxPlus_bCrisPlusPeriod`: `φ(t) = p t` in `B⁺_max`.
* `TauCeti.Perfectoid.isSMulRegular_xi`: `ξ` is regular modulo `p` when `ε ^ (1 / p) - 1` is a
  nonzerodivisor of `S`.
* `TauCeti.Perfectoid.toAMax_cyclotomicLogarithm_ne_zero`,
  `TauCeti.Perfectoid.toBMaxPlus_cyclotomicLogarithm_ne_zero`: `t ≠ 0` in `A_max` and `B⁺_max`.
* `TauCeti.Perfectoid.toBMaxPlus_cyclotomicLogarithm_mem_nonZeroDivisors`: `t` is a nonzerodivisor
  of `B⁺_max`.

## Provenance

The nonvanishing argument follows the community Riemann hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descending from `grh-lean`, https://github.com/lsernau/grh-lean),
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` (lines 530-956, where `t` is shown nonzero
through the domain `B⁺` and the discrete valuation ring `B_dR⁺`). Here it is replaced by the
factorization `t = (ξ / p) (p φ⁻¹(μ) + (ξ / p) w)` in Tau Ceti's `AMax p ε`, the regularity of
`ξ / p` and the reduction of `A_max` modulo `p`. The nonzerodivisor statement is not in the
community repository; it is proved here from the criterion
`BMaxPlus.mem_nonZeroDivisors_of_theta_mem_nonZeroDivisors`, which combines the kernel of `θ` on
`B⁺_max` (`BMaxPlus.ker_theta`, adapted from `New.Period.thetaBPlus_eq_zero_iff` in the same file)
with the `ξ`-adic separatedness `BMaxPlus.eq_zero_of_forall_pow_dvd`.
-/

public section

open _root_.WittVector Polynomial

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [Algebra ℤ_[p] (WittVector p S)]

local notation "W" => WittVector p S

/-- The coefficients `a n` of the tail of the crystalline period in `A_max`: the image under
`toAMax` of the term of index `n + 1` of the series for `t = log[ε]` is `n! (ξ / p)² a n`
(`toAMax_cyclotomicLogarithm_partialSum`). -/
private noncomputable def AMax.cyclotomicLogarithmTailCoeff (ε : S) (n : ℕ) : AMax p ε :=
  ((n + 1 : ℕ) : AMax p ε) * (-1) ^ (n + 1) *
    algebraMap W (AMax p ε) ((frobeniusEquiv p S).symm (mu p ε)) ^ (n + 2) *
    algebraMap ℤ_[p] (AMax p ε) ((PadicInt.dividedPowers p).dpow (n + 2) (p : ℤ_[p])) *
    AMax.xiDivP p ε ^ n

/-- The image in `A_max` of the partial sum up to index `N` of the series for `t = log[ε]` is
`μ = [ε] - 1` plus `(ξ / p)²` times `∑ n < N, n! a n`, where
`a = AMax.cyclotomicLogarithmTailCoeff p ε`. -/
private theorem toAMax_cyclotomicLogarithm_partialSum (ε : S) (N : ℕ) :
    toAMax p ε (algebraMap (periodPDEnvelope p W (xi p ε))
      (periodPDEnvelopeCompletion p W (xi p ε)) (∑ n ∈ Finset.range (N + 1),
        (-1) ^ n * (n.factorial : periodPDEnvelope p W (xi p ε)) *
          (algebraMap W _ ((frobeniusEquiv p S).symm (mu p ε)) ^ (n + 1) *
            periodPDEnvelope.dp p W (xi p ε) (n + 1)))) =
      algebraMap W (AMax p ε) (mu p ε) + AMax.xiDivP p ε ^ 2 * ∑ n ∈ Finset.range N,
        (n.factorial : AMax p ε) * AMax.cyclotomicLogarithmTailCoeff p ε n := by
  set τ := (frobeniusEquiv p S).symm (mu p ε)
  set X := AMax.xiDivP p ε
  have hterm (n : ℕ) : toAMax p ε (algebraMap (periodPDEnvelope p W (xi p ε))
      (periodPDEnvelopeCompletion p W (xi p ε)) ((-1) ^ n *
        (n.factorial : periodPDEnvelope p W (xi p ε)) *
        (algebraMap W _ τ ^ (n + 1) * periodPDEnvelope.dp p W (xi p ε) (n + 1)))) =
      (-1) ^ n * n.factorial * (algebraMap W (AMax p ε) τ ^ (n + 1) *
        (algebraMap ℤ_[p] (AMax p ε) ((PadicInt.dividedPowers p).dpow (n + 1) (p : ℤ_[p])) *
          X ^ (n + 1))) := by
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, toAMax_dp,
      ← IsScalarTower.algebraMap_apply, AlgHom.commutes, X]
  rw [map_sum, map_sum, Finset.sum_range_succ', Finset.mul_sum, hterm, add_comm]
  congr 1
  -- the term of index `0` is `p τ (ξ / p) = ξ τ = μ`
  · rw [DividedPowers.dpow_one _ (Ideal.mem_span_singleton_self _), map_natCast,
      mu_eq_xi_mul_frobeniusEquiv_symm, map_mul, ← AMax.natCast_mul_xiDivP]
    ring
  -- the term of index `n + 1` is `n! (ξ / p)² a n`
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hterm, Nat.factorial_succ]
    push_cast [AMax.cyclotomicLogarithmTailCoeff]
    ring

/-- The image in `A_max` of the crystalline period `t = log[ε]` is `μ = [ε] - 1` plus a multiple
of `(ξ / p)²`. -/
theorem exists_toAMax_cyclotomicLogarithm_eq (ε : S) :
    ∃ w : AMax p ε, toAMax p ε (cyclotomicLogarithm p ε) =
      algebraMap W (AMax p ε) (mu p ε) + AMax.xiDivP p ε ^ 2 * w := by
  let : WithIdeal (AMax p ε) := ⟨Ideal.span {(p : AMax p ε)}⟩
  -- the topology just introduced is the `p`-adic one by definition
  have hI : IsAdic (Ideal.span {(p : AMax p ε)}) := rfl
  have : CompleteSpace (AMax p ε) := (hI.isAdicComplete_iff.mp inferInstance).1
  have : T2Space (AMax p ε) := (hI.isAdicComplete_iff.mp inferInstance).2
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hs := hI.summable_natCast_factorial_mul hp0 (Ideal.mem_span_singleton_self _)
    (AMax.cyclotomicLogarithmTailCoeff p ε)
  refine ⟨∑' n, (n.factorial : AMax p ε) * AMax.cyclotomicLogarithmTailCoeff p ε n, ?_⟩
  rw [← sub_eq_zero]
  refine IsHausdorff.eq_zero_of_forall_pow_dvd (p : AMax p ε) fun k ↦ ?_
  have hpow (x : AMax p ε) (hx : x ∈ Ideal.span {(p : AMax p ε)} ^ k) : (p : AMax p ε) ^ k ∣ x := by
    rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
  -- the series for `t` and for `w` are computed modulo `p ^ k` by their first terms
  have ht := periodPDEnvelopeCompletion.logOneAdd_sub_sum_mem p W (xi p ε) (muPD p ε)
    (N := p ^ k + 1) (Nat.le_succ _)
  simp only [coe_muPD, dividedPowers_dpow_algebraMap_mu, ← cyclotomicLogarithm_eq_logOneAdd] at ht
  have ht' := hpow _ (by
    simpa only [map_sub, Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast] using
      Ideal.mem_map_of_mem (toAMax p ε) ht)
  have hw := hpow _ (hI.tsum_natCast_factorial_mul_sub_sum_mem hp0
    (Ideal.mem_span_singleton_self _) _ hs (N := p ^ k) le_rfl)
  -- the partial sums agree by `toAMax_cyclotomicLogarithm_partialSum`
  rw [toAMax_cyclotomicLogarithm_partialSum] at ht'
  have := dvd_sub ht' (dvd_mul_of_dvd_right hw (AMax.xiDivP p ε ^ 2))
  convert this using 1
  ring

/-- The image in `A_max` of the crystalline period `t = log[ε]` factors as
`t = (ξ / p) (p φ⁻¹(μ) + (ξ / p) w)`, by `exists_toAMax_cyclotomicLogarithm_eq` and
`μ = ξ φ⁻¹(μ) = p (ξ / p) φ⁻¹(μ)`. -/
theorem exists_toAMax_cyclotomicLogarithm_eq_xiDivP_mul (ε : S) :
    ∃ w : AMax p ε, toAMax p ε (cyclotomicLogarithm p ε) = AMax.xiDivP p ε *
      (p * algebraMap W (AMax p ε) ((frobeniusEquiv p S).symm (mu p ε)) + AMax.xiDivP p ε * w) := by
  obtain ⟨w, hw⟩ := exists_toAMax_cyclotomicLogarithm_eq p ε
  refine ⟨w, ?_⟩
  conv_lhs => rw [hw, mu_eq_xi_mul_frobeniusEquiv_symm, map_mul, ← AMax.natCast_mul_xiDivP]
  ring

/-- Frobenius multiplies the period `t` of `B⁺_max` by `p`. -/
@[simp]
theorem frobenius_toBMaxPlus_bCrisPlusPeriod (ε : S) :
    BMaxPlus.frobenius p ε (toBMaxPlus p ε (bCrisPlusPeriod p ε)) =
      p * toBMaxPlus p ε (bCrisPlusPeriod p ε) := by
  simp [frobenius_toBMaxPlus]

omit [Algebra ℤ_[p] W] in
/-- `ξ` is regular modulo `p` when `ε ^ (1 / p) - 1` is a nonzerodivisor of `S`. Under
`W(S) ⧸ p ≃+* S` the image of `ξ` is `∑_{j < p} ε ^ (j / p)`, and multiplying it by
`ε ^ (1 / p) - 1` gives `(ε ^ (1 / p) - 1) ^ p`. -/
theorem isSMulRegular_xi (ε : S)
    (hε : (_root_.frobeniusEquiv S p).symm ε - 1 ∈ nonZeroDivisors S) :
    IsSMulRegular (W ⧸ Ideal.span {(p : W)}) (xi p ε) := by
  set x := (_root_.frobeniusEquiv S p).symm ε
  have hc : constantCoeff (xi p ε) = ∑ j ∈ Finset.range p, x ^ j := by
    simp only [xi_eq, map_sum, map_pow]
    simp [x, teichmuller_coeff_zero]
  have hmem : ∑ j ∈ Finset.range p, x ^ j ∈ nonZeroDivisors S := by
    have h : (x - 1) * ∑ j ∈ Finset.range p, x ^ j = (x - 1) ^ p := by
      rw [mul_geom_sum, sub_pow_char, one_pow]
    exact (mul_mem_nonZeroDivisors.mp (h ▸ pow_mem hε p)).2
  intro a b hab
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  simp only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul] at hab
  have h : constantCoeff (xi p ε * a) = constantCoeff (xi p ε * b) :=
    congrArg (quotientPEquiv (p := p) (k := S)) hab
  rw [map_mul, map_mul, hc, mul_cancel_left_mem_nonZeroDivisors hmem] at h
  exact (quotientPEquiv (p := p) (k := S)).injective h

section Tilt

variable {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A]
  [Algebra ℤ_[p] (WittVector p (PreTilt A p))]

/-- The crystalline period `t = log[ε]` is nonzero in `A_max` when `ε ^ (1 / p)` does not untilt
to `1`, provided `ξ` is regular modulo `p` and Fontaine's map kills `ξ`. -/
theorem toAMax_cyclotomicLogarithm_ne_zero (ε : PreTilt A p)
    (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸ Ideal.span {(p : WittVector p (PreTilt A p))})
      (xi p ε))
    (hθ : WittVector.fontaineTheta A p (xi p ε) = 0)
    (hε : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε) ≠ 1) :
    toAMax p ε (cyclotomicLogarithm p ε) ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_toAMax_cyclotomicLogarithm_eq_xiDivP_mul p ε
  set τ := algebraMap (WittVector p (PreTilt A p)) (AMax p ε)
    ((frobeniusEquiv p (PreTilt A p)).symm (mu p ε))
  set X := AMax.xiDivP p ε
  intro h0
  -- `t = (ξ / p) (p τ + (ξ / p) w)`, and `ξ / p` is regular
  have h₁ : (p : AMax p ε) * τ + X * w = 0 := by
    refine (mem_nonZeroDivisors_iff_left.mp (AMax.xiDivP_mem_nonZeroDivisors p ε hξ)) _ ?_
    rw [← h0, hw]
  -- modulo `p`, `(ξ / p) w` vanishes, so `w = p w'`
  obtain ⟨w', rfl⟩ : (p : AMax p ε) ∣ w := by
    rw [AMax.natCast_dvd_iff_reductionModP_eq_zero p ε hξ]
    simpa [X, AMax.natCast_eq_zero_quotient, monic_X.mul_right_eq_zero_iff] using
      congrArg (AMax.reductionModP p ε hξ) h₁
  -- then `τ + (ξ / p) w' = 0`, which `θ` contradicts
  have h₃ : τ + X * w' = 0 :=
    (mul_cancel_left_mem_nonZeroDivisors (AMax.natCast_mem_nonZeroDivisors p ε)).mp
      (by linear_combination h₁)
  refine PreTilt.fontaineTheta_frobeniusEquiv_symm_mu_ne_zero ε hε ?_
  simpa [τ, X, AMax.theta_xiDivP, AMax.theta_algebraMap] using
    congrArg (AMax.theta p ε hξ hθ) h₃

/-- The crystalline period `t = log[ε]` is nonzero in `B⁺_max` when `ε ^ (1 / p)` does not untilt
to `1`, provided `ξ` is regular modulo `p` and Fontaine's map kills `ξ`. -/
theorem toBMaxPlus_cyclotomicLogarithm_ne_zero (ε : PreTilt A p)
    (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸ Ideal.span {(p : WittVector p (PreTilt A p))})
      (xi p ε))
    (hθ : WittVector.fontaineTheta A p (xi p ε) = 0)
    (hε : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε) ≠ 1) :
    toBMaxPlus p ε (algebraMap _ _ (cyclotomicLogarithm p ε)) ≠ 0 := by
  rw [toBMaxPlus_algebraMap]
  exact (map_ne_zero_iff _ (BMaxPlus.algebraMap_injective p ε)).mpr
    (toAMax_cyclotomicLogarithm_ne_zero p ε hξ hθ hε)

/-- The crystalline period `t = log[ε]` is a nonzerodivisor of `B⁺_max` when `A` is a domain, `ξ`
is regular modulo `p` and generates the kernel of Fontaine's map, and `ε ^ (1 / p)` does not untilt
to `1`. -/
theorem toBMaxPlus_cyclotomicLogarithm_mem_nonZeroDivisors [IsDomain A] (ε : PreTilt A p)
    (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸ Ideal.span {(p : WittVector p (PreTilt A p))})
      (xi p ε))
    (hker : RingHom.ker (WittVector.fontaineTheta A p) = Ideal.span {xi p ε})
    (hε : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε) ≠ 1) :
    toBMaxPlus p ε (algebraMap _ _ (cyclotomicLogarithm p ε)) ∈ nonZeroDivisors (BMaxPlus p ε) := by
  have hθ : WittVector.fontaineTheta A p (xi p ε) = 0 := by
    rw [← RingHom.mem_ker, hker]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨w, hw⟩ := exists_toAMax_cyclotomicLogarithm_eq_xiDivP_mul p ε
  set τ := algebraMap (WittVector p (PreTilt A p)) (AMax p ε)
    ((frobeniusEquiv p (PreTilt A p)).symm (mu p ε))
  set X := AMax.xiDivP p ε
  set u := algebraMap (AMax p ε) (BMaxPlus p ε) (p * τ + X * w)
  -- `t = (ξ / p) u`, and `ξ / p` is regular
  have ht : toBMaxPlus p ε (algebraMap _ _ (cyclotomicLogarithm p ε)) =
      algebraMap (AMax p ε) (BMaxPlus p ε) X * u := by
    rw [toBMaxPlus_algebraMap, hw, map_mul]
  rw [ht]
  refine mul_mem (IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (p : AMax p ε)) _
    (AMax.xiDivP_mem_nonZeroDivisors p ε hξ))
    (BMaxPlus.mem_nonZeroDivisors_of_theta_mem_nonZeroDivisors p ε hξ hθ hker ?_)
  -- `θ u = p θ(φ⁻¹(μ))` is a nonzerodivisor of `A[1/p]`
  have hθu : BMaxPlus.theta p ε hξ hθ u = algebraMap A (Localization.Away (p : A)) p *
      algebraMap A _ (WittVector.fontaineTheta A p ((frobeniusEquiv p (PreTilt A p)).symm
        (mu p ε))) := by
    simp [u, τ, X]
  rw [hθu]
  exact mul_mem (IsLocalization.Away.algebraMap_isUnit (p : A)).mem_nonZeroDivisors
    (IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (p : A)) _
      (mem_nonZeroDivisors_of_ne_zero
        (PreTilt.fontaineTheta_frobeniusEquiv_symm_mu_ne_zero ε hε)))

end Tilt

end TauCeti.Perfectoid
