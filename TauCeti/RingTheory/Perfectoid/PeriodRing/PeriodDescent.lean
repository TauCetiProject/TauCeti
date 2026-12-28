/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Specialization.Kernel
public import TauCeti.RingTheory.Perfectoid.PeriodRing.BMaxPlus
import TauCeti.Algebra.Divisibility.Hom
import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.MuPrincipal
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Regular
import TauCeti.RingTheory.Perfectoid.PeriodRing.Theta

/-!
# Frobenius descent of divisibility by `τ = φ⁻¹(μ)` in `B⁺_max`

Let `C` be a complete perfectoid nonarchimedean field with valuation ring `𝒪[C]`, let `ε` be an
element of its tilt such that the untilt of `ε ^ (1 / p)` is a primitive `p`-th root of unity, and
put `μ = [ε] - 1` and `τ = φ⁻¹(μ)`. Divisibility by powers of `τ` descends along the Frobenius of
`B⁺_max`: if `φ(τ) ^ n ∣ φ(b)`, then `τ ^ n ∣ b`. For `n = 1` this follows from the description of
`(τ) ⊆ A_inf` by the vanishing of `θ ∘ φ ^ (j + 1)` for all `j`, and the general case follows
because `φ(τ) = μ` is a nonzerodivisor.

## Main results

* `TauCeti.Perfectoid.Canonical.BMaxPlus.algebraMap_frobeniusEquiv_symm_mu_pow_dvd`:
  `φ(τ) ^ n ∣ φ(b)` implies `τ ^ n ∣ b`.

## Provenance

Adapted from the community Riemann Hypothesis project
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descending from `grh-lean`, https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean`
(`New.Lift.Chart.tau_pow_dvd_of_frobEnd_tau_pow_dvd`), where `C = ℂ_p` and `τ ≠ 0` gives the
nonzerodivisor property in a domain. Here `B⁺_max` is not assumed to be a domain.
-/

public section

open _root_.WittVector TauCeti.periodMaxEnvelopeOfIdeal
open scoped NormedField Valued TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid.Canonical.BMaxPlus

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsPerfectoidTateRing p C] [Fact ¬IsUnit (p : 𝒪[C])]
  [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) 𝒪[C]]
  (ε : PreTilt 𝒪[C] p)
  (hε : IsPrimitiveRoot (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt 𝒪[C] p) p).symm ε)) p)

include hε in
/-- If the sharp of `ε ^ (1 / p)` is a primitive `p`-th root of unity and `φ(τ) ^ n = μ ^ n` divides
`φ(b)` in `B⁺_max`, then `τ ^ n` divides `b`, for `τ = φ⁻¹(μ)`. -/
theorem algebraMap_frobeniusEquiv_symm_mu_pow_dvd {b : BMaxPlus p 𝒪[C]} {n : ℕ}
    (h : algebraMap (WittVector p (PreTilt 𝒪[C] p)) (BMaxPlus p 𝒪[C]) (mu p ε) ^ n ∣
      frobenius p 𝒪[C] b) :
    algebraMap (WittVector p (PreTilt 𝒪[C] p)) (BMaxPlus p 𝒪[C])
      ((frobeniusEquiv p (PreTilt 𝒪[C] p)).symm (mu p ε)) ^ n ∣ b := by
  have hker := PreTilt.ker_fontaineTheta_eq_span_xi ε hε
  have hτ : (frobenius p 𝒪[C] : BMaxPlus p 𝒪[C] →+* BMaxPlus p 𝒪[C])
      (algebraMap (WittVector p (PreTilt 𝒪[C] p)) (BMaxPlus p 𝒪[C])
        ((frobeniusEquiv p (PreTilt 𝒪[C] p)).symm (mu p ε))) =
      algebraMap (WittVector p (PreTilt 𝒪[C] p)) (BMaxPlus p 𝒪[C]) (mu p ε) :=
    (frobenius_algebraMap_wittVector p _).trans
      (congrArg _ ((frobeniusEquiv p (PreTilt 𝒪[C] p)).apply_symm_apply _))
  have hp : IsSMulRegular 𝒪[C] (p : 𝒪[C]) := by
    have := hε.neZero'
    exact (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (NeZero.ne _))
  refine pow_dvd_of_map_pow_dvd (frobenius p 𝒪[C] : BMaxPlus p 𝒪[C] →+* BMaxPlus p 𝒪[C]) ?_
    (fun b hb ↦ ?_) (hτ ▸ h)
  · rw [hτ, isRegular_iff_mem_nonZeroDivisors]
    exact Completion.algebraMap_mu_mem_nonZeroDivisors hker
      (PreTilt.isSMulRegular_xi_of_untilt_ne_one ε (hε.ne_one (Fact.out : p.Prime).one_lt))
  · rw [hτ] at hb
    obtain ⟨q, hq⟩ := hb
    replace hq : frobenius p 𝒪[C] b = _ * q := hq
    refine dvd_of_forall_theta_iterate_frobenius_eq_zero p hp hker (s := fun j ↦ j + 1)
      (fun a ha ↦ PreTilt.frobeniusEquiv_symm_mu_dvd_of_forall_fontaineTheta_iterate_succ_eq_zero
        ε hε ha) fun j ↦ ?_
    rw [Function.iterate_succ_apply, hq, iterate_map_mul, iterate_frobenius_algebraMap_wittVector,
      map_mul, theta_algebraMap_wittVector]
    have h0 := PreTilt.fontaineTheta_iterate_frobeniusEquiv_mu_eq_zero ε
      (PreTilt.untilt_eq_one_of_isPrimitiveRoot ε hε) j
    simp only [WittVector.frobeniusEquiv_apply] at h0
    rw [h0, map_zero, zero_mul]

end TauCeti.Perfectoid.Canonical.BMaxPlus
