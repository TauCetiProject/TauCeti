/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.Theta
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Specialization.Kernel
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Regular
import TauCeti.Algebra.Divisibility.Hom
import TauCeti.RingTheory.Perfectoid.AMax.Reduction

/-!
# The period `τ = φ⁻¹(μ)` in `B⁺_max`

Let `S` be a perfect ring of characteristic `p` and `ε ∈ S`, with `μ = [ε] - 1`, `ξ = xi p ε`,
`τ = φ⁻¹(μ)` and `B⁺_max = BMaxPlus p ε`. If `ξ` is regular modulo `p`, then `τ` and `μ = ξ τ`
are nonzerodivisors of `B⁺_max`: `τ` divides `ξ - p = p (ξ / p - 1)`, whose image in `A_max` is a
nonzerodivisor since `ξ / p - 1` is a monic polynomial in `ξ / p`.

Now let `C` be a complete perfectoid nonarchimedean field with valuation ring `𝒪[C]`, and let the
untilt of `ε ^ (1 / p)` be a primitive `p`-th root of unity. Then divisibility by powers of `τ`
descends along Frobenius: if `φ(τ) ^ n ∣ φ(b)` in `B⁺_max`, then `τ ^ n ∣ b`. The case `n = 1`
transfers the description of `(τ) ⊆ A_inf` by the vanishing of `θ ∘ φ ^ (j + 1)`
(`PreTilt.frobeniusEquiv_symm_mu_dvd_of_forall_fontaineTheta_iterate_succ_eq_zero`) to `B⁺_max`,
using `TauCeti.Perfectoid.BMaxPlus.dvd_of_forall_theta_iterate_frobenius_eq_zero`; the general case
follows by `TauCeti.pow_dvd_of_map_pow_dvd`, since `φ(τ) = μ` is a nonzerodivisor.

## Main results

* `TauCeti.Perfectoid.BMaxPlus.algebraMap_frobeniusEquiv_symm_mu_mem_nonZeroDivisors`,
  `TauCeti.Perfectoid.BMaxPlus.algebraMap_mu_mem_nonZeroDivisors`: `τ` and `μ` are nonzerodivisors
  of `B⁺_max` when `ξ` is regular modulo `p`.
* `TauCeti.Perfectoid.BMaxPlus.algebraMap_frobeniusEquiv_symm_mu_dvd_of_frobenius_dvd_frobenius`
  and its power version
  `BMaxPlus.algebraMap_frobeniusEquiv_symm_mu_pow_dvd_of_frobenius_pow_dvd_frobenius`:
  `φ(τ) ^ n ∣ φ(b)` implies `τ ^ n ∣ b`.

## Provenance

Adapted from the community Riemann Hypothesis project
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descending from `grh-lean`, https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean`
(`New.Lift.Chart.tau_pow_dvd_of_frobEnd_tau_pow_dvd`), where `C = ℂ_p` and `τ ≠ 0` gives the
nonzerodivisor property in a domain. Here the statements are made for any perfect ring `S` (the
first two) and any complete perfectoid field (the last two), without assuming that `B⁺_max` is a
domain, so the nonzerodivisor property of `τ` is derived from that of `ξ`.
-/

public section

open _root_.WittVector Polynomial
open scoped NormedField Valued

namespace TauCeti.Perfectoid.BMaxPlus

section General

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p] (ε : S)
  (hξ : IsSMulRegular (WittVector p S ⧸ Ideal.span {(p : WittVector p S)}) (xi p ε))
include hξ

/-- If `ξ = xi p ε` is regular modulo `p`, then `τ = φ⁻¹(μ)` is a nonzerodivisor of `B⁺_max`. -/
theorem algebraMap_frobeniusEquiv_symm_mu_mem_nonZeroDivisors :
    algebraMap (WittVector p S) (BMaxPlus p ε)
      ((frobeniusEquiv p S).symm (mu p ε)) ∈ nonZeroDivisors (BMaxPlus p ε) := by
  obtain ⟨r, hr⟩ := frobeniusEquiv_symm_mu_dvd_xi_sub_natCast p ε
  -- in `A_max`, `ξ - p = p (ξ / p - 1)` is a nonzerodivisor
  have hA : algebraMap (WittVector p S) (AMax p ε) (xi p ε - p) ∈ nonZeroDivisors (AMax p ε) := by
    have h : algebraMap (WittVector p S) (AMax p ε) (xi p ε - p) =
        p * aeval (AMax.xiDivP p ε) (X - C 1 : (WittVector p S)[X]) := by
      rw [map_sub, map_natCast, ← AMax.natCast_mul_xiDivP]
      simp [mul_sub]
    rw [h]
    exact mul_mem (AMax.natCast_mem_nonZeroDivisors p ε)
      (AMax.aeval_xiDivP_mem_nonZeroDivisors p ε hξ (monic_X_sub_C 1))
  have hB := IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (p : AMax p ε))
    (BMaxPlus p ε) hA
  rw [Submonoid.mem_comap, ← IsScalarTower.algebraMap_apply, hr, map_mul] at hB
  exact (mul_mem_nonZeroDivisors.mp hB).1

/-- If `ξ = xi p ε` is regular modulo `p`, then `μ` is a nonzerodivisor of `B⁺_max`. -/
theorem algebraMap_mu_mem_nonZeroDivisors :
    algebraMap (WittVector p S) (BMaxPlus p ε) (mu p ε) ∈ nonZeroDivisors (BMaxPlus p ε) := by
  rw [mu_eq_xi_mul_frobeniusEquiv_symm p ε, map_mul]
  exact mul_mem (algebraMap_xi_mem_nonZeroDivisors p ε hξ)
    (algebraMap_frobeniusEquiv_symm_mu_mem_nonZeroDivisors p ε hξ)

end General

section PerfectoidField

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsPerfectoidTateRing p C] [Fact ¬IsUnit (p : 𝒪[C])]
  [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) 𝒪[C]]
  (ε : PreTilt 𝒪[C] p)
  (hε : IsPrimitiveRoot (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt 𝒪[C] p) p).symm ε)) p)

include hε in
/-- If the sharp of `ε ^ (1 / p)` is a primitive `p`-th root of unity and `φ(τ)` divides `φ(b)` in
`B⁺_max`, then `τ = φ⁻¹(μ)` divides `b`. -/
theorem algebraMap_frobeniusEquiv_symm_mu_dvd_of_frobenius_dvd_frobenius {b : BMaxPlus p ε}
    (h : frobenius p ε (algebraMap (WittVector p (PreTilt 𝒪[C] p)) (BMaxPlus p ε)
        ((frobeniusEquiv p (PreTilt 𝒪[C] p)).symm (mu p ε))) ∣ frobenius p ε b) :
    algebraMap (WittVector p (PreTilt 𝒪[C] p)) (BMaxPlus p ε)
      ((frobeniusEquiv p (PreTilt 𝒪[C] p)).symm (mu p ε)) ∣ b := by
  have hξ := PreTilt.isSMulRegular_xi_of_untilt_ne_one ε (hε.ne_one (Fact.out : p.Prime).one_lt)
  have hθ := PreTilt.fontaineTheta_xi_eq_zero ε hε
  obtain ⟨q, hq⟩ := h
  refine dvd_of_forall_theta_iterate_frobenius_eq_zero p ε hξ hθ ?_ (s := fun j ↦ j + 1)
    (fun a ha ↦ PreTilt.frobeniusEquiv_symm_mu_dvd_of_forall_fontaineTheta_iterate_succ_eq_zero
      ε hε ha) fun j ↦ ?_
  · have := hε.neZero'
    exact mem_nonZeroDivisors_of_ne_zero (NeZero.ne _)
  · rw [Function.iterate_succ_apply, hq, frobenius_algebraMap_wittVector,
      RingEquiv.apply_symm_apply, iterate_map_mul, iterate_frobenius_algebraMap_wittVector,
      map_mul, theta_algebraMap_wittVector, PreTilt.fontaineTheta_iterate_frobeniusEquiv_mu_eq_zero
        ε (PreTilt.untilt_eq_one_of_isPrimitiveRoot ε hε) j, map_zero, zero_mul]

include hε in
/-- If the sharp of `ε ^ (1 / p)` is a primitive `p`-th root of unity and `φ(τ) ^ n` divides `φ(b)`
in `B⁺_max`, then `τ ^ n` divides `b`, for `τ = φ⁻¹(μ)`. -/
theorem algebraMap_frobeniusEquiv_symm_mu_pow_dvd_of_frobenius_pow_dvd_frobenius
    {b : BMaxPlus p ε} {n : ℕ}
    (h : frobenius p ε (algebraMap (WittVector p (PreTilt 𝒪[C] p)) (BMaxPlus p ε)
        ((frobeniusEquiv p (PreTilt 𝒪[C] p)).symm (mu p ε))) ^ n ∣ frobenius p ε b) :
    algebraMap (WittVector p (PreTilt 𝒪[C] p)) (BMaxPlus p ε)
      ((frobeniusEquiv p (PreTilt 𝒪[C] p)).symm (mu p ε)) ^ n ∣ b := by
  have hξ := PreTilt.isSMulRegular_xi_of_untilt_ne_one ε (hε.ne_one (Fact.out : p.Prime).one_lt)
  have hμ : frobenius p ε (algebraMap (WittVector p (PreTilt 𝒪[C] p)) (BMaxPlus p ε)
      ((frobeniusEquiv p (PreTilt 𝒪[C] p)).symm (mu p ε))) ∈ nonZeroDivisors (BMaxPlus p ε) := by
    rw [frobenius_algebraMap_wittVector, RingEquiv.apply_symm_apply]
    exact algebraMap_mu_mem_nonZeroDivisors p ε hξ
  exact pow_dvd_of_map_pow_dvd (frobenius p ε) (isRegular_iff_mem_nonZeroDivisors.mpr hμ)
    (fun _ ↦ algebraMap_frobeniusEquiv_symm_mu_dvd_of_frobenius_dvd_frobenius ε hε) h

end PerfectoidField

end TauCeti.Perfectoid.BMaxPlus
