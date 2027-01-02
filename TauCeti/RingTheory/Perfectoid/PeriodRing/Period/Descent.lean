/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Specialization.Kernel
public import TauCeti.RingTheory.Perfectoid.PeriodRing.BMax.Plus
import TauCeti.Algebra.Divisibility.Hom
import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Mu.Principal
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Regular
import TauCeti.RingTheory.Perfectoid.PeriodRing.Theta

/-!
# Frobenius descent of divisibility by `τ = φ⁻¹(μ)` in `B⁺_max`

Let `V` be a `p`-adically complete valuation ring in which every nonzero element divides some power
of every nonunit, for instance the valuation ring of a complete nonarchimedean field or `𝓞_ℂ_[p]`.
Let `ε` be an element of its tilt such that `ξ = xi p ε` generates the kernel of `θ : W(V♭) → V` and
the untilt of `ε ^ (1 / p)` is a primitive `p`-th root of unity, and put `μ = [ε] - 1` and
`τ = φ⁻¹(μ)`. Divisibility by powers of `τ` descends along the Frobenius of
`B⁺_max`: if `φ(τ) ^ n ∣ φ(b)`, then `τ ^ n ∣ b`. For `n = 1` this follows from the description of
`(τ) ⊆ A_inf` by the vanishing of `θ ∘ φ ^ (j + 1)` for all `j`, and the general case follows
because `φ(τ) = μ` is a nonzerodivisor.

## Main results

* `TauCeti.Perfectoid.BMaxPlus.algebraMap_frobeniusEquiv_symm_mu_pow_dvd`:
  `φ(τ) ^ n ∣ φ(b)` implies `τ ^ n ∣ b`.

## Provenance

Adapted from the community Riemann Hypothesis project
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descending from `grh-lean`, https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean`
(`New.Lift.Chart.tau_pow_dvd_of_frobEnd_tau_pow_dvd`), where `C = ℂ_p` and `τ ≠ 0` gives the
nonzerodivisor property in a domain. Here `V` is any valuation ring as above and `B⁺_max` is not
assumed to be a domain.
-/

public section

open _root_.WittVector TauCeti.periodMaxEnvelopeOfIdeal
open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid.BMaxPlus

variable {p : ℕ} [Fact p.Prime] {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V]
  [Fact ¬IsUnit (p : V)] [IsAdicComplete (Ideal.span {(p : V)}) V]
  (hV : ∀ ⦃x d : V⦄, ¬IsUnit x → d ≠ 0 → ∃ n, d ∣ x ^ n) (ε : PreTilt V p)
  (hker : RingHom.ker (fontaineTheta V p) = Ideal.span {xi p ε})
  (hε : IsPrimitiveRoot (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt V p) p).symm ε)) p)

include hV hker hε in
/-- If `ξ` generates the kernel of `θ`, the sharp of `ε ^ (1 / p)` is a primitive `p`-th root of
unity and `φ(τ) ^ n = μ ^ n` divides `φ(b)` in `B⁺_max`, then `τ ^ n` divides `b`, for
`τ = φ⁻¹(μ)`. -/
theorem algebraMap_frobeniusEquiv_symm_mu_pow_dvd {b : BMaxPlus p V} {n : ℕ}
    (h : algebraMap (WittVector p (PreTilt V p)) (BMaxPlus p V) (mu p ε) ^ n ∣
      frobenius p V b) :
    algebraMap (WittVector p (PreTilt V p)) (BMaxPlus p V)
      ((frobeniusEquiv p (PreTilt V p)).symm (mu p ε)) ^ n ∣ b := by
  have hτ : (frobenius p V : BMaxPlus p V →+* BMaxPlus p V)
      (algebraMap (WittVector p (PreTilt V p)) (BMaxPlus p V)
        ((frobeniusEquiv p (PreTilt V p)).symm (mu p ε))) =
      algebraMap (WittVector p (PreTilt V p)) (BMaxPlus p V) (mu p ε) :=
    (frobenius_algebraMap_wittVector p _).trans
      (congrArg _ ((frobeniusEquiv p (PreTilt V p)).apply_symm_apply _))
  have hp : IsSMulRegular V (p : V) := by
    have := hε.neZero'
    exact (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (NeZero.ne _))
  refine pow_dvd_of_map_pow_dvd (frobenius p V : BMaxPlus p V →+* BMaxPlus p V) ?_
    (fun b hb ↦ ?_) (hτ ▸ h)
  · rw [hτ, isRegular_iff_mem_nonZeroDivisors]
    exact Completion.algebraMap_mu_mem_nonZeroDivisors hker
      (PreTilt.isSMulRegular_xi_of_untilt_ne_one ε (hε.ne_one (Fact.out : p.Prime).one_lt))
  · rw [hτ] at hb
    obtain ⟨q, hq⟩ := hb
    rw [RingHom.coe_coe] at hq
    refine dvd_of_forall_theta_iterate_frobenius_eq_zero p hp hker (s := fun j ↦ j + 1)
      (fun a ha ↦ Ideal.mem_span_singleton.mp
        ((PreTilt.mem_span_frobeniusEquiv_symm_mu_iff_of_forall_exists_dvd_pow hV ε hker hε).mpr
          ha)) fun j ↦ ?_
    rw [Function.iterate_succ_apply, hq, iterate_map_mul, iterate_frobenius_algebraMap_wittVector,
      map_mul, theta_algebraMap_wittVector]
    have h0 := PreTilt.fontaineTheta_iterate_frobeniusEquiv_mu_eq_zero ε
      (PreTilt.untilt_eq_one_of_isPrimitiveRoot ε hε) j
    simp only [WittVector.frobeniusEquiv_apply] at h0
    rw [h0, map_zero, zero_mul]

end TauCeti.Perfectoid.BMaxPlus
