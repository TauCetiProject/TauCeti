/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Chart
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map

import TauCeti.RingTheory.Perfectoid.Chart.Invariance
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Specialization.Kernel

/-!
# Cyclotomic divisibility and endomorphism invariance for chart rings

Let `C` be a complete perfectoid nonarchimedean field of residue characteristic `p`, with
valuation ring `𝒪[C]`, tilt `𝒪[C]♭ = PreTilt 𝒪[C] p`, and `A_inf = W(𝒪[C]♭)`. Fix `ε ∈ 𝒪[C]♭`
such that `(ε ^ (1 / p))♯` is a primitive `p`-th root of unity, with cyclotomic period
`μ = [ε] - 1` and shifted period `φ⁻¹(μ)`.

Combining `PreTilt.teichmuller_mul_mu_dvd_sub_of_untilt_eq` (`[ϖ] * μ ∣ [ϖ'] - [ϖ]` whenever
`ϖ'♯ = ϖ♯`), `Chart.dvd_map_sub`, and `Chart.associated_E_xi` (`c.E ~ ξ`), which together with
`μ = ξ * φ⁻¹(μ)` gives `Chart.associated_E_mul_frobeniusEquiv_symm_mu`
(`Associated (c.E * φ⁻¹(μ)) μ`), any endomorphism of `𝒪[C]♭` fixing `𝔽_{p^f}` and preserving
`c.uniformizer.untilt`—in particular `PreTilt.map p τ` for `τ : 𝒪[C] →+* 𝒪[C]` whose induced map
on the tilt fixes `𝔽_{p^f}` and fixes `θ(c.z)`—satisfies `c.z * μ ∣ σ s - s` and
`c.z * φ⁻¹(μ) * c.E ∣ σ s - s` for all `s ∈ c.S`.

## Main results

* `TauCeti.Perfectoid.Chart.z_mul_mu_dvd_map_sub_of_untilt_eq`:
  `c.z * μ ∣ WittVector.map g s - s` on `c.S`.
* `TauCeti.Perfectoid.Chart.z_mul_mu_dvd_map_sub`,
  `TauCeti.Perfectoid.Chart.z_mul_frobeniusEquiv_symm_mu_mul_E_dvd_map_sub`: both `c.z * μ` and
  `c.z * φ⁻¹(μ) * c.E` divide `WittVector.map (PreTilt.map p τ) s - s` on `c.S`.

## Provenance

Adapted from `New.Lift.KummerChart.zTau_mul_E_dvd_smul_sub` in
`src/Lib/PadicHodge/Kisin/KummerChartDeRham.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `ℂ_p` and the Galois action to arbitrary complete nonarchimedean perfectoid
fields `C` and arbitrary ring endomorphisms.

## References

* M. Kisin, *Crystalline representations and F-crystals*, Progr. Math. 253 (2006).
* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  §3–§4.
-/

public section

open scoped _root_.NormedField Valued
open _root_.WittVector

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsPerfectoidTateRing p C]
  [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) (𝒪[C])]
  {f : ℕ} (c : Chart p 𝒪[C] f)

/-- If an endomorphism `g : 𝒪[C]♭ →+* 𝒪[C]♭` fixes `𝔽_{p^f}` pointwise and preserves the untilt of
`c.uniformizer`, then `c.z * μ` divides `WittVector.map g s - s` for every `s ∈ c.S`. -/
theorem z_mul_mu_dvd_map_sub_of_untilt_eq (ε : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)
    (g : PreTilt (𝒪[C]) p →+* PreTilt (𝒪[C]) p)
    (hconst : ∀ x : frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f, g x = x)
    (hz : (g c.uniformizer).untilt = c.uniformizer.untilt)
    {s : WittVector p (PreTilt (𝒪[C]) p)} (hs : s ∈ c.S) :
    c.z * mu p ε ∣ WittVector.map g s - s := by
  refine c.dvd_map_sub (WittVector.map g) (fun a ↦ ?_) ?_ hs
  · have hcomp : g.comp (frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f).subtype =
        (frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f).subtype := RingHom.ext hconst
    rw [← RingHom.comp_apply, ← WittVector.map_comp, hcomp]
  · rw [c.z_def, map_teichmuller]
    exact PreTilt.teichmuller_mul_mu_dvd_sub_of_untilt_eq ε hε hz

/-- If a ring endomorphism `τ : 𝒪[C] →+* 𝒪[C]` induces a map on the tilt fixing `𝔽_{p^f}` pointwise
and fixes `θ(c.z)`, then `c.z * μ` divides `WittVector.map (PreTilt.map p τ) s - s` for every
`s ∈ c.S`. -/
theorem z_mul_mu_dvd_map_sub (ε : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)
    (τ : 𝒪[C] →+* 𝒪[C])
    (hconst : ∀ x : frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f, PreTilt.map p τ x = x)
    (hz : τ (fontaineTheta (𝒪[C]) p c.z) = fontaineTheta (𝒪[C]) p c.z)
    {s : WittVector p (PreTilt (𝒪[C]) p)} (hs : s ∈ c.S) :
    c.z * mu p ε ∣ WittVector.map (PreTilt.map p τ) s - s := by
  refine c.z_mul_mu_dvd_map_sub_of_untilt_eq ε hε (PreTilt.map p τ) hconst ?_ hs
  rw [PreTilt.untilt_natural]
  simpa [c.fontaineTheta_z] using hz

/-- If a ring endomorphism `τ : 𝒪[C] →+* 𝒪[C]` induces a map on the tilt fixing `𝔽_{p^f}` pointwise
and fixes `θ(c.z)`, then `c.z * φ⁻¹(μ) * c.E` divides `WittVector.map (PreTilt.map p τ) s - s` for
every `s ∈ c.S`. -/
theorem z_mul_frobeniusEquiv_symm_mu_mul_E_dvd_map_sub (ε : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)
    (τ : 𝒪[C] →+* 𝒪[C])
    (hconst : ∀ x : frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f, PreTilt.map p τ x = x)
    (hz : τ (fontaineTheta (𝒪[C]) p c.z) = fontaineTheta (𝒪[C]) p c.z)
    {s : WittVector p (PreTilt (𝒪[C]) p)} (hs : s ∈ c.S) :
    c.z * (frobeniusEquiv p (PreTilt (𝒪[C]) p)).symm (mu p ε) * c.E ∣
      WittVector.map (PreTilt.map p τ) s - s := by
  have hdvd : c.z * (frobeniusEquiv p (PreTilt (𝒪[C]) p)).symm (mu p ε) * c.E ∣ c.z * mu p ε := by
    rw [mul_assoc, mul_comm ((frobeniusEquiv p (PreTilt (𝒪[C]) p)).symm (mu p ε)) c.E]
    exact mul_dvd_mul_left c.z (c.associated_E_mul_frobeniusEquiv_symm_mu ε hε).dvd
  exact hdvd.trans (c.z_mul_mu_dvd_map_sub ε hε τ hconst hz hs)

end TauCeti.Perfectoid.Chart
