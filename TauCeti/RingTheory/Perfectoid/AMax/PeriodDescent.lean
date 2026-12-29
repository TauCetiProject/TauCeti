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
# Frobenius descent of divisibility by `τ = φ⁻¹(μ)` in `B⁺_max`

Let `V` be a `p`-adically complete valuation ring in which every nonzero element divides some power
of every nonunit, for instance the valuation ring of a complete nonarchimedean field or `𝓞_ℂ_[p]`.
Let `ε` be an element of its tilt with `μ = [ε] - 1`, `τ = φ⁻¹(μ)` and `B⁺_max = BMaxPlus p ε`, such
that `ξ = xi p ε` generates the kernel of `θ : W(V♭) → V` and the untilt of `ε ^ (1 / p)` is a
primitive `p`-th root of unity. Then divisibility by powers of `τ` descends along Frobenius: if
`φ(τ) ^ n ∣ φ(b)` in `B⁺_max`, then `τ ^ n ∣ b`. The case `n = 1` transfers the description of
`(τ) ⊆ A_inf` by the vanishing of `θ ∘ φ ^ (j + 1)`
(`PreTilt.mem_span_frobeniusEquiv_symm_mu_iff_of_forall_exists_dvd_pow`) to `B⁺_max`,
using `TauCeti.Perfectoid.BMaxPlus.dvd_of_forall_theta_iterate_frobenius_eq_zero`; the general case
follows by `TauCeti.pow_dvd_of_map_pow_dvd`, since `φ(τ) = μ` is a nonzerodivisor
(`TauCeti.Perfectoid.BMaxPlus.algebraMap_mu_mem_nonZeroDivisors`).

## Main results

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
nonzerodivisor property in a domain. Here the statements are made for any valuation ring `V` as
above, without assuming that `B⁺_max` is a domain.
-/

public section

open _root_.WittVector

namespace TauCeti.Perfectoid.BMaxPlus

variable {p : ℕ} [Fact p.Prime] {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V]
  [Fact ¬IsUnit (p : V)] [IsAdicComplete (Ideal.span {(p : V)}) V]
  (hV : ∀ ⦃x d : V⦄, ¬IsUnit x → d ≠ 0 → ∃ n, d ∣ x ^ n) (ε : PreTilt V p)
  (hker : RingHom.ker (fontaineTheta V p) = Ideal.span {xi p ε})
  (hε : IsPrimitiveRoot (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt V p) p).symm ε)) p)

include hV hker hε

/-- If `ξ` generates the kernel of `θ`, the sharp of `ε ^ (1 / p)` is a primitive `p`-th root of
unity and `φ(τ)` divides `φ(b)` in `B⁺_max`, then `τ = φ⁻¹(μ)` divides `b`. -/
theorem algebraMap_frobeniusEquiv_symm_mu_dvd_of_frobenius_dvd_frobenius {b : BMaxPlus p ε}
    (h : frobenius p ε (algebraMap (WittVector p (PreTilt V p)) (BMaxPlus p ε)
        ((frobeniusEquiv p (PreTilt V p)).symm (mu p ε))) ∣ frobenius p ε b) :
    algebraMap (WittVector p (PreTilt V p)) (BMaxPlus p ε)
      ((frobeniusEquiv p (PreTilt V p)).symm (mu p ε)) ∣ b := by
  have hξ := PreTilt.isSMulRegular_xi_of_untilt_ne_one ε (hε.ne_one (Fact.out : p.Prime).one_lt)
  have hθ := PreTilt.fontaineTheta_xi_eq_zero ε hε
  obtain ⟨q, hq⟩ := h
  refine dvd_of_forall_theta_iterate_frobenius_eq_zero p ε hξ hθ ?_ (s := fun j ↦ j + 1)
    (fun a ha ↦ Ideal.mem_span_singleton.mp
      ((PreTilt.mem_span_frobeniusEquiv_symm_mu_iff_of_forall_exists_dvd_pow hV ε hker hε).mpr ha))
    fun j ↦ ?_
  · have := hε.neZero'
    exact mem_nonZeroDivisors_of_ne_zero (NeZero.ne _)
  · rw [Function.iterate_succ_apply, hq, frobenius_algebraMap_wittVector,
      RingEquiv.apply_symm_apply, iterate_map_mul, iterate_frobenius_algebraMap_wittVector,
      map_mul, theta_algebraMap_wittVector, PreTilt.fontaineTheta_iterate_frobeniusEquiv_mu_eq_zero
        ε (PreTilt.untilt_eq_one_of_isPrimitiveRoot ε hε) j, map_zero, zero_mul]

/-- If `ξ` generates the kernel of `θ`, the sharp of `ε ^ (1 / p)` is a primitive `p`-th root of
unity and `φ(τ) ^ n` divides `φ(b)` in `B⁺_max`, then `τ ^ n` divides `b`, for `τ = φ⁻¹(μ)`. -/
theorem algebraMap_frobeniusEquiv_symm_mu_pow_dvd_of_frobenius_pow_dvd_frobenius
    {b : BMaxPlus p ε} {n : ℕ}
    (h : frobenius p ε (algebraMap (WittVector p (PreTilt V p)) (BMaxPlus p ε)
        ((frobeniusEquiv p (PreTilt V p)).symm (mu p ε))) ^ n ∣ frobenius p ε b) :
    algebraMap (WittVector p (PreTilt V p)) (BMaxPlus p ε)
      ((frobeniusEquiv p (PreTilt V p)).symm (mu p ε)) ^ n ∣ b := by
  have hξ := PreTilt.isSMulRegular_xi_of_untilt_ne_one ε (hε.ne_one (Fact.out : p.Prime).one_lt)
  have hμ : frobenius p ε (algebraMap (WittVector p (PreTilt V p)) (BMaxPlus p ε)
      ((frobeniusEquiv p (PreTilt V p)).symm (mu p ε))) ∈ nonZeroDivisors (BMaxPlus p ε) := by
    rw [frobenius_algebraMap_wittVector, RingEquiv.apply_symm_apply]
    exact algebraMap_mu_mem_nonZeroDivisors p ε hξ
  exact pow_dvd_of_map_pow_dvd (frobenius p ε) (isRegular_iff_mem_nonZeroDivisors.mpr hμ)
    (fun _ ↦ algebraMap_frobeniusEquiv_symm_mu_dvd_of_frobenius_dvd_frobenius hV ε hker hε) h

end TauCeti.Perfectoid.BMaxPlus
