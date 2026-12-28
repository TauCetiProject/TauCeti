/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Logarithm
public import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Completion
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Mu
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Factorial

/-!
# Logarithms in the completed maximal period envelope

Let `I` be an ideal of a `ℤ_p`-algebra `A` and `x ∈ I`. The logarithm
`log (1 + x) = ∑ (-1) ^ n n! γ_(n + 1)(x)` converges in the completed divided-power envelope of `I`.
Its image in the completion `Â` of `A[I/p]` is `x` times
`∑ (-1) ^ n (p ^ n / (n + 1)) (x / p) ^ n`, which is `1` plus a multiple of `x / p`. If `x / p` lies
in the Jacobson radical of `Â`, the second factor is a unit.

This applies to `A = W(S)`, for a perfect ring `S` of characteristic `p`, and `x = μ = [ε] - 1`, if
`I` contains `ξ = μ / φ⁻¹(μ)`. Hence `log [ε]` is `μ` times a unit of `Â`. No other hypothesis on
`ε` or on `I` is needed, and `p = 2` is included.

## Main results

The names are in the namespace `TauCeti.periodPDEnvelopeOfIdeal`.

* `exists_completionToMax_logOneAdd_eq_mul`: `log (1 + x) = x (1 + (x / p) w)` for some `w ∈ Â`.
* `associated_completionToMax_logOneAdd`: `log (1 + x)` is associated to `x` if `x / p` lies in the
  Jacobson radical.
* `associated_completionToMax_logOneAdd_mu`: `log [ε]` is associated to `μ`.

## Provenance

The community Riemann hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descending from `grh-lean`, https://github.com/lsernau/grh-lean) defines `B_max` as the
localization `B⁺[1/μ]` (`New.Period.Bmax` in
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean`). The relation between `log [ε]` and `μ`
proved here compares that ring with the localization at the logarithmic period.
-/

public section

open _root_.WittVector TauCeti.Perfectoid

namespace TauCeti.periodPDEnvelopeOfIdeal

open periodMaxEnvelopeOfIdeal.Completion (divP)

variable {p : ℕ} [Fact p.Prime]

section General

variable {A : Type*} [CommRing A] [Algebra ℤ_[p] A] {I : Ideal A}

local notation "Â" => periodMaxEnvelopeOfIdeal.Completion p I

/-- The image of `γ_n(x) = x ^ n / n!` in the completion of `A[I/p]` is `(p ^ n / n!) (x / p) ^ n`,
where `p ^ n / n!` is a `p`-adic integer. -/
private theorem completionToMax_dpow (x : I) (n : ℕ) :
    completionToMax p I ((Completion.dividedPowers p I).dpow n (algebraMap A _ (x : A))) =
      algebraMap ℤ_[p] Â ((PadicInt.dividedPowers p).dpow n (p : ℤ_[p])) * divP p I x ^ n := by
  have h : toMax p I (inclusion p I x (periodPDEnvelope.dp p A x n)) =
      algebraMap ℤ_[p] _ ((PadicInt.dividedPowers p).dpow n (p : ℤ_[p])) *
        periodMaxEnvelopeOfIdeal.divP p I x ^ n := by
    apply Subtype.ext
    rw [coe_toMax, coe_inclusion, periodPDEnvelope.coe_dp, inverse_factorial_mul_pow_eq,
      IsScalarTower.algebraMap_apply ℤ_[p] A (periodMaxEnvelopeOfIdeal p I),
      IsScalarTower.algebraMap_apply ℤ_[p] A (Localization.Away (p : A)), Subalgebra.coe_mul,
      Subalgebra.coe_pow, Subalgebra.coe_algebraMap, periodMaxEnvelopeOfIdeal.coe_divP]
  rw [Completion.dividedPowers_dpow_algebraMap, completionToMax_algebraMap, h, map_mul, map_pow,
    periodMaxEnvelopeOfIdeal.Completion.algebraMap_divP,
    ← IsScalarTower.algebraMap_apply ℤ_[p] (periodMaxEnvelopeOfIdeal p I) Â]

/-- For `x ∈ I`, the image of `log (1 + x)` in the completion of `A[I/p]` is `x (1 + (x / p) w)` for
some `w`. -/
theorem exists_completionToMax_logOneAdd_eq_mul (x : I) :
    ∃ w : Â, completionToMax p I ((Completion.dividedPowers p I).logOneAdd (RingHom.id _)
        ⟨algebraMap A _ (x : A), Completion.algebraMap_mem_pdIdeal p I x.property⟩) =
      algebraMap A Â (x : A) * (1 + divP p I x * w) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set L := (Completion.dividedPowers p I).logOneAdd (RingHom.id _)
    ⟨algebraMap A _ (x : A), Completion.algebraMap_mem_pdIdeal p I x.property⟩ with hL
  set y := divP p I x
  -- `γ_(n + 1)(p) = p g n` in `ℤ_p`
  have hg (n : ℕ) : ∃ c : ℤ_[p], (PadicInt.dividedPowers p).dpow (n + 1) (p : ℤ_[p]) = p * c :=
    Ideal.mem_span_singleton.mp ((PadicInt.dividedPowers p).dpow_mem (Nat.succ_ne_zero n)
      (Ideal.mem_span_singleton_self _))
  choose g hg using hg
  have hg0 : g 0 = 1 := by
    have h := hg 0
    rw [zero_add, (PadicInt.dividedPowers p).dpow_one (Ideal.mem_span_singleton_self _)] at h
    exact (mul_eq_left₀ (Nat.cast_ne_zero.mpr hp0)).mp h.symm
  -- the partial sums of the series are `x (1 + (x / p) ∑ n! c n)`
  let c (n : ℕ) : Â := (n + 1) * (-1) ^ (n + 1) * algebraMap ℤ_[p] Â (g (n + 1)) * y ^ n
  have hterm (n : ℕ) : completionToMax p I ((-1) ^ n * (n.factorial : Completion p I) *
      (Completion.dividedPowers p I).dpow (n + 1) (algebraMap A _ (x : A))) =
        algebraMap A Â (x : A) * ((-1) ^ n * n.factorial * algebraMap ℤ_[p] Â (g n) * y ^ n) := by
    rw [map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, completionToMax_dpow, hg, map_mul,
      map_natCast, ← periodMaxEnvelopeOfIdeal.Completion.natCast_mul_divP p I x]
    ring
  have hpartial (N : ℕ) : completionToMax p I (∑ n ∈ Finset.range (N + 1),
      (-1) ^ n * (n.factorial : Completion p I) *
        (Completion.dividedPowers p I).dpow (n + 1) (algebraMap A _ (x : A))) =
        algebraMap A Â (x : A) * (1 + y * ∑ n ∈ Finset.range N, (n.factorial : Â) * c n) := by
    rw [map_sum, Finset.sum_congr rfl fun n _ ↦ hterm n, ← Finset.mul_sum, Finset.sum_range_succ',
      Finset.mul_sum, add_comm]
    congr 2
    · simp [hg0]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [c, Nat.factorial_succ]
      push_cast
      ring
  -- pass to the limit
  let : WithIdeal Â := ⟨Ideal.span {(p : Â)}⟩
  -- the topology just introduced is the `p`-adic one by definition
  have hI : IsAdic (Ideal.span {(p : Â)}) := rfl
  have : CompleteSpace Â := (hI.isAdicComplete_iff.mp inferInstance).1
  have : T2Space Â := (hI.isAdicComplete_iff.mp inferInstance).2
  have hpI : (p : Â) ∈ Ideal.span {(p : Â)} := Ideal.mem_span_singleton_self _
  have hs := hI.summable_natCast_factorial_mul hp0 hpI c
  refine ⟨∑' n, (n.factorial : Â) * c n, ?_⟩
  rw [← sub_eq_zero]
  refine IsHausdorff.eq_zero_of_forall_pow_dvd (p : Â) fun k ↦ ?_
  have hpow (z : Â) (hz : z ∈ Ideal.span {(p : Â)} ^ k) : (p : Â) ^ k ∣ z := by
    rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hz
  have hw := hpow _ (hI.tsum_natCast_factorial_mul_sub_sum_mem hp0 hpI c hs le_rfl)
  have ht := (Completion.dividedPowers p I).logOneAdd_sub_sum_mem (RingHom.id _)
    (Completion.isAdic p I) hp0 (Ideal.mem_span_singleton_self _)
    ⟨algebraMap A _ (x : A), Completion.algebraMap_mem_pdIdeal p I x.property⟩
    (N := p ^ k + 1) (Nat.le_add_right _ _)
  rw [← hL, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ht
  have ht' := map_dvd (completionToMax p I) ht
  rw [map_pow, map_natCast, map_sub, RingHom.id_apply, hpartial] at ht'
  convert dvd_sub ht' (dvd_mul_of_dvd_right hw (algebraMap A Â (x : A) * y)) using 1
  ring

/-- If `x / p` lies in the Jacobson radical of the completion of `A[I/p]`, for `x ∈ I`, then the
image of `log (1 + x)` there is associated to `x`. -/
theorem associated_completionToMax_logOneAdd {x : I} (hx : divP p I x ∈ Ring.jacobson Â) :
    Associated (completionToMax p I ((Completion.dividedPowers p I).logOneAdd (RingHom.id _)
        ⟨algebraMap A _ (x : A), Completion.algebraMap_mem_pdIdeal p I x.property⟩))
      (algebraMap A Â (x : A)) := by
  obtain ⟨w, hw⟩ := exists_completionToMax_logOneAdd_eq_mul (p := p) x
  have hu : IsUnit (1 + divP p I x * w) := Ideal.isUnit_of_sub_one_mem_jacobson _ <| by
    rw [add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _ hx
  exact Associated.symm ⟨hu.unit, by rw [IsUnit.unit_spec, hw]⟩

end General

/-- Let `S` be a perfect ring of characteristic `p`, `ε : S` and `μ = [ε] - 1`, and let `I` be an
ideal of `W(S)` which contains `ξ = μ / φ⁻¹(μ)`. In the completion of `W(S)[I/p]`, the image of
`log [ε]` is associated to `μ`. -/
theorem associated_completionToMax_logOneAdd_mu {S : Type*} [CommRing S] [CharP S p]
    [PerfectRing S p] [Algebra ℤ_[p] (WittVector p S)] {I : Ideal (WittVector p S)} {ε : S}
    (hξ : xi p ε ∈ I) (hμ : algebraMap _ (Completion p I) (mu p ε) ∈ Completion.pdIdeal p I) :
    Associated (completionToMax p I ((Completion.dividedPowers p I).logOneAdd (RingHom.id _)
        ⟨_, hμ⟩))
      (algebraMap (WittVector p S) (periodMaxEnvelopeOfIdeal.Completion p I) (mu p ε)) := by
  have hI : mu p ε ∈ I := by
    rw [mu_eq_xi_mul_frobeniusEquiv_symm]
    exact I.mul_mem_right _ hξ
  refine associated_completionToMax_logOneAdd (p := p) (x := ⟨mu p ε, hI⟩) ?_
  have hdiv : divP p I ⟨mu p ε, hI⟩ =
      algebraMap _ _ ((frobeniusEquiv p S).symm (mu p ε)) * divP p I ⟨xi p ε, hξ⟩ :=
    (periodMaxEnvelopeOfIdeal.Completion.eq_divP_iff p).mpr
      (periodMaxEnvelopeOfIdeal.Completion.algebraMap_mu_eq_natCast_mul hξ).symm |>.symm
  rw [hdiv]
  exact periodMaxEnvelopeOfIdeal.Completion.frobeniusEquiv_symm_mu_mul_divP_mem_jacobson hξ

end TauCeti.periodPDEnvelopeOfIdeal
