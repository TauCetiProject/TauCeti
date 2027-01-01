/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Completion
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Divisibility

/-!
# The element `μ` in the completed maximal period envelope

Let `S` be a perfect ring of characteristic `p`, let `ε : S`, and put `μ = [ε] - 1` and
`ξ = xi p ε` in `W(S)`, so that `μ = ξ φ⁻¹(μ)`. Let `I` be any ideal of `W(S)` which contains `ξ`.
This file computes with `μ = φ⁻¹(μ) ξ` in the completion of `W(S)[I/p]`, where `ξ = p (ξ / p)`.

## Main results

* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.algebraMap_mu_eq_natCast_mul`:
  `μ = p (φ⁻¹(μ) (ξ / p))`.
* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.natCast_dvd_frobeniusEquiv_symm_mu_pow`,
  `TauCeti.periodMaxEnvelopeOfIdeal.Completion.natCast_pow_dvd_mu_pow`: `p ∣ φ⁻¹(μ) ^ (p - 1)` and
  `p ^ p ∣ μ ^ (p - 1)`.
* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.frobeniusEquiv_symm_mu_mul_divP_mem_jacobson`:
  `φ⁻¹(μ) (ξ / p)` lies in the Jacobson radical.
* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.natCast_pow_dvd_algebraMap_iterate_frobenius_mu`:
  `p ^ (k + 1)` divides `φ ^ k μ`.

## Provenance

The proof of `natCast_pow_dvd_algebraMap_iterate_frobenius_mu` is adapted and generalized from
`grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Crystalline/ComparisonMap.lean` (`New.Variety.exists_crysPeriodAlgebra`).
-/

public section

open _root_.WittVector TauCeti.Perfectoid

namespace TauCeti.periodMaxEnvelopeOfIdeal.Completion

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  {I : Ideal (WittVector p S)} {ε : S} (hξ : xi p ε ∈ I)

/-- `μ = p (φ⁻¹(μ) (ξ / p))` in the completion of `W(S)[I/p]`. -/
theorem algebraMap_mu_eq_natCast_mul :
    algebraMap (WittVector p S) (Completion p I) (mu p ε) =
      p * (algebraMap (WittVector p S) (Completion p I) ((frobeniusEquiv p S).symm (mu p ε)) *
        divP p I ⟨xi p ε, hξ⟩) := by
  conv_lhs => rw [mu_eq_xi_mul_frobeniusEquiv_symm, map_mul]
  linear_combination -algebraMap (WittVector p S) (Completion p I)
    ((frobeniusEquiv p S).symm (mu p ε)) * natCast_mul_divP p I ⟨xi p ε, hξ⟩

include hξ in
/-- `p` divides `φ⁻¹(μ) ^ (p - 1)` in the completion of `W(S)[I/p]`. -/
theorem natCast_dvd_frobeniusEquiv_symm_mu_pow :
    (p : Completion p I) ∣ algebraMap (WittVector p S) (Completion p I)
      ((frobeniusEquiv p S).symm (mu p ε)) ^ (p - 1) := by
  have h := map_dvd (algebraMap (WittVector p S) (Completion p I))
    (natCast_dvd_xi_sub_frobeniusEquiv_symm_mu_pow p ε)
  rw [map_natCast, map_sub, map_pow] at h
  exact (dvd_sub_right ⟨_, (natCast_mul_divP p I ⟨xi p ε, hξ⟩).symm⟩).mp h

include hξ in
/-- `p ^ p` divides `μ ^ (p - 1)` in the completion of `W(S)[I/p]`. In particular `p ^ 2` divides
it, also for `p = 2`. -/
theorem natCast_pow_dvd_mu_pow :
    (p : Completion p I) ^ p ∣
      algebraMap (WittVector p S) (Completion p I) (mu p ε) ^ (p - 1) := by
  rw [algebraMap_mu_eq_natCast_mul hξ, mul_pow, mul_pow,
    ← pow_sub_one_mul (Fact.out : p.Prime).ne_zero (p : Completion p I)]
  exact mul_dvd_mul_left _ ((natCast_dvd_frobeniusEquiv_symm_mu_pow hξ).mul_right _)

/-- `φ⁻¹(μ) (ξ / p)` lies in the Jacobson radical of the completion of `W(S)[I/p]`, because `p`
divides its `(p - 1)`-st power. -/
theorem frobeniusEquiv_symm_mu_mul_divP_mem_jacobson :
    algebraMap (WittVector p S) (Completion p I) ((frobeniusEquiv p S).symm (mu p ε)) *
        divP p I ⟨xi p ε, hξ⟩ ∈ Ring.jacobson (Completion p I) := by
  have hrad := (⊥ : Ideal (Completion p I)).isRadical_jacobson
  rw [Ideal.jacobson_bot] at hrad
  refine hrad ⟨p - 1, ?_⟩
  rw [mul_pow]
  exact IsAdicComplete.le_jacobson (Ideal.span {(p : Completion p I)})
    (Ideal.mul_mem_right _ _
      (Ideal.mem_span_singleton.mpr (natCast_dvd_frobeniusEquiv_symm_mu_pow hξ)))

include hξ in
/-- `p ^ (k + 1)` divides `φ ^ k μ` in the completion of `W(S)[I/p]`. -/
theorem natCast_pow_dvd_algebraMap_iterate_frobenius_mu (k : ℕ) :
    (p : Completion p I) ^ (k + 1) ∣
      algebraMap (WittVector p S) (Completion p I) (WittVector.frobenius^[k] (mu p ε)) := by
  -- `[ε] ≡ 1` modulo `I + (p)`, so `[ε] ^ p ^ k ≡ 1` modulo `(I + (p)) ^ (k + 1)`
  have hbase : teichmuller p ε - 1 ∈ I ⊔ Ideal.span {(p : WittVector p S)} := by
    rw [← mu_eq, mu_eq_xi_mul_frobeniusEquiv_symm]
    exact Ideal.mem_sup_left (Ideal.mul_mem_right _ _ hξ)
  have hpow := Ideal.pow_pow_sub_pow_pow_mem_pow_succ (n := p)
    (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) (Commute.all _ _) hbase k
  have h := iterate_frobeniusEquiv_mu p ε k
  simp only [WittVector.frobeniusEquiv_apply] at h
  rw [h, mu_eq, map_pow]
  exact natCast_pow_dvd_algebraMap_of_mem_pow (by simpa only [one_pow] using hpow)

end TauCeti.periodMaxEnvelopeOfIdeal.Completion
