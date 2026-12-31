/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Chart.BMaxPlus
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic

import TauCeti.RingTheory.Perfectoid.Cyclotomic.Specialization.Kernel

/-!
# Endomorphisms fixing a chart move `S_B` by multiples of `z φ⁻¹(μ)`

Let `V` be a `p`-adically complete valuation ring in which every nonzero element divides some power
of every nonunit, for instance the valuation ring of a complete nonarchimedean field or `𝓞_ℂ_[p]`.
Let `c` be a chart over `V` with ring `S_B ⊆ B⁺_max` (`c.SB`), and `ε ∈ V♭` with `(ε ^ (1 / p))♯` a
primitive `p`-th root of unity, `μ = [ε] - 1`. Let `τ` be a ring endomorphism of `V` that fixes the
constants of the chart and `θ(z)` (for instance a Galois element fixing the chart), and `σ` a ring
endomorphism of `B⁺_max` that commutes with the Frobenius and extends the map of `A_inf` induced by
`τ`. Then `σ` moves `S_B` by multiples of `z φ⁻¹(μ)`. This is `z_mul_dvd_map_sub` for
`ν = φ⁻¹(μ)`, whose hypothesis on `ν` comes from
`Cyclotomic/Specialization/Kernel.lean`. The map of `A_inf` moves `z` by a multiple of `E` because
`θ(z)` is fixed, and sends it to a multiple of `z` because divisibility in the tilt is detected by
the untilt.

## Main results

* `z_mul_frobeniusEquiv_symm_mu_dvd_map_sub`: `z φ⁻¹(μ) ∣ σ y - y` for `y ∈ S_B`.

## Provenance

Adapted from `New.Lift.Chart.tau_mul_z_dvd_smul_sub` in `src/Lib/PadicHodge/RadiusLemma.lean` of
the community GRH project (https://github.com/leanprover-community/riemann-hypothesis at commit
`bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC), for ring endomorphisms instead of the
Galois action.
-/

public section

open _root_.WittVector

namespace TauCeti.Perfectoid.Chart

section ValuationRing

variable {p : ℕ} [Fact p.Prime] {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V]
  [Fact ¬IsUnit (p : V)] [IsAdicComplete (Ideal.span {(p : V)}) V]
  {f : ℕ} (c : Chart p V f) {ε : PreTilt V p}

/-- Let `(ε ^ (1 / p))♯` be a primitive `p`-th root of unity, let `τ : V →+* V` fix the
constants of the chart and `θ(z)`, and let `σ` commute with the Frobenius of `B⁺_max` and extend
the map of `A_inf` induced by `τ`. Then `z φ⁻¹(μ) ∣ σ y - y` for every `y ∈ S_B`. -/
theorem z_mul_frobeniusEquiv_symm_mu_dvd_map_sub
    (hV : ∀ ⦃x d : V⦄, ¬IsUnit x → d ≠ 0 → ∃ n, d ∣ x ^ n)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt V p) p).symm ε)) p)
    (τ : V →+* V)
    (hconst : ∀ x : frobeniusFixedSubring (PreTilt V p) p f, PreTilt.map p τ x = x)
    (hz : τ (fontaineTheta V p c.z) = fontaineTheta V p c.z)
    {σ : BMaxPlus p V →+* BMaxPlus p V}
    (hσ : ∀ a, σ (algebraMap (WittVector p (PreTilt V p)) (BMaxPlus p V) a) =
      algebraMap (WittVector p (PreTilt V p)) (BMaxPlus p V)
        (WittVector.map (PreTilt.map p τ) a))
    (hφ : Function.Commute (BMaxPlus.frobenius p V) σ) {y : BMaxPlus p V} (hy : y ∈ c.SB) :
    algebraMap (WittVector p (PreTilt V p)) (BMaxPlus p V)
      (c.z * (frobeniusEquiv p (PreTilt V p)).symm (mu p ε)) ∣ σ y - y := by
  have hker := c.ker_fontaineTheta_eq_span_xi (PreTilt.fontaineTheta_xi_eq_zero ε hε)
  -- `z` and its image are Teichmüller lifts of elements with the same untilt
  have hzz : c.z ∣ WittVector.map (PreTilt.map p τ) c.z := by
    rw [c.z_def, map_teichmuller]
    refine map_dvd _ (PreTilt.untilt_dvd_untilt_iff.mp (dvd_of_eq ?_))
    rw [PreTilt.untilt_natural]
    simpa [c.fontaineTheta_z] using hz.symm
  have hEz : c.E ∣ WittVector.map (PreTilt.map p τ) c.z - c.z := by
    rw [← Ideal.mem_span_singleton, ← c.ker_fontaineTheta_eq_span_E, RingHom.mem_ker, map_sub,
      WittVector.theta_natural, hz, sub_self]
  exact c.z_mul_dvd_map_sub (c.isWeaklyRegular_natCast_E_of_isPrimitiveRoot hε) hσ hker
    (fun _ ha ↦ Ideal.mem_span_singleton.mp
      ((PreTilt.mem_span_frobeniusEquiv_symm_mu_iff_of_forall_exists_dvd_pow hV ε hker hε).mpr ha))
    (WittVector.map_map_subtype_eq _ _ hconst) hEz hzz hφ hy

end ValuationRing

end TauCeti.Perfectoid.Chart
