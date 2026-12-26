/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Chart.BMaxPlus
public import TauCeti.RingTheory.Perfectoid.Chart.Cyclotomic.Invariance

import TauCeti.RingTheory.Perfectoid.Cyclotomic.Regular
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Specialization.Kernel

/-!
# Endomorphisms fixing a chart move `S_B` by multiples of `z φ⁻¹(μ)`

Let `C` be a complete perfectoid field, `c` a chart over `𝒪[C]` with ring `S_B ⊆ B⁺_max`
(`TauCeti.Perfectoid.Chart.SB`), and `ε ∈ 𝒪[C]♭` with `(ε ^ (1 / p))♯` a primitive `p`-th root of
unity, `μ = [ε] - 1`. Let `τ` be a ring endomorphism of `𝒪[C]` that fixes the constants of the
chart and `θ(z)` (for instance a Galois element fixing the chart), and `σ` a ring endomorphism of
`B⁺_max` that commutes with the Frobenius and extends the map of `A_inf` induced by `τ`. Then `σ`
moves `S_B` by multiples of `z φ⁻¹(μ)`. This is `Chart.z_mul_dvd_map_sub` for `ν = φ⁻¹(μ)`, whose
hypotheses on `ν` and on the map of `A_inf` come from the cyclotomic results of
`Chart/Cyclotomic/Invariance.lean` and `Cyclotomic/Specialization/Kernel.lean`.

## Main results

* `TauCeti.Perfectoid.Chart.z_mul_frobeniusEquiv_symm_mu_dvd_map_sub`: over `𝒪[C]`,
  `z φ⁻¹(μ) ∣ σ y - y` for `y ∈ S_B`.

## Provenance

Adapted from `New.Lift.Chart.tau_mul_z_dvd_smul_sub` in `src/Lib/PadicHodge/RadiusLemma.lean` of
the community GRH project (https://github.com/leanprover-community/riemann-hypothesis at commit
`bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC), for ring endomorphisms instead of the
Galois action.
-/

public section

open scoped _root_.NormedField Valued
open _root_.WittVector

namespace TauCeti.Perfectoid.Chart

section PerfectoidField

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsPerfectoidTateRing p C]
  [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) (𝒪[C])]
  {f : ℕ} (c : Chart p 𝒪[C] f) {ε : PreTilt (𝒪[C]) p}

/-- Let `(ε ^ (1 / p))♯` be a primitive `p`-th root of unity, let `τ : 𝒪[C] →+* 𝒪[C]` fix the
constants of the chart and `θ(z)`, and let `σ` commute with the Frobenius of `B⁺_max` and extend
the map of `A_inf` induced by `τ`. Then `z φ⁻¹(μ) ∣ σ y - y` for every `y ∈ S_B`. -/
theorem z_mul_frobeniusEquiv_symm_mu_dvd_map_sub
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)
    (τ : 𝒪[C] →+* 𝒪[C])
    (hconst : ∀ x : frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f, PreTilt.map p τ x = x)
    (hz : τ (fontaineTheta (𝒪[C]) p c.z) = fontaineTheta (𝒪[C]) p c.z)
    {σ : BMaxPlus p ε →+* BMaxPlus p ε}
    (hσ : ∀ a, σ (algebraMap (WittVector p (PreTilt (𝒪[C]) p)) (BMaxPlus p ε) a) =
      algebraMap (WittVector p (PreTilt (𝒪[C]) p)) (BMaxPlus p ε)
        (WittVector.map (PreTilt.map p τ) a))
    (hφ : Function.Commute (BMaxPlus.frobenius p ε) σ) {y : BMaxPlus p ε} (hy : y ∈ c.SB ε) :
    algebraMap (WittVector p (PreTilt (𝒪[C]) p)) (BMaxPlus p ε)
      (c.z * (frobeniusEquiv p (PreTilt (𝒪[C]) p)).symm (mu p ε)) ∣ σ y - y := by
  have hzz : c.z ∣ WittVector.map (PreTilt.map p τ) c.z := by
    obtain ⟨d, hd⟩ := c.z_mul_mu_dvd_map_sub ε hε τ hconst hz c.z_mem_S
    exact ⟨1 + mu p ε * d, by rw [eq_add_of_sub_eq hd]; ring⟩
  have := hε.neZero'
  exact c.z_mul_dvd_map_sub
    (ε.isSMulRegular_xi_of_untilt_ne_one (hε.ne_one (Fact.out : p.Prime).one_lt))
    (c.associated_E_xi ε hε) hσ (mem_nonZeroDivisors_of_ne_zero (NeZero.ne _))
    (fun _ ha ↦ PreTilt.frobeniusEquiv_symm_mu_dvd_of_forall_fontaineTheta_iterate_succ_eq_zero
      ε hε ha) (WittVector.map_map_subtype_eq _ _ hconst)
    ((dvd_mul_left c.E _).trans
      (c.z_mul_frobeniusEquiv_symm_mu_mul_E_dvd_map_sub ε hε τ hconst hz c.z_mem_S)) hzz hφ hy

end PerfectoidField

end TauCeti.Perfectoid.Chart
