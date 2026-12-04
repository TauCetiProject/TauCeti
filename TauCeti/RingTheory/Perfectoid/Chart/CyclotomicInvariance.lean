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
import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing

/-!
# Cyclotomic divisibility and endomorphism invariance for chart rings

Let `C` be a complete perfectoid nonarchimedean field of residue characteristic `p`, with
valuation ring `𝒪[C]`, tilt `𝒪[C]♭ = PreTilt 𝒪[C] p`, and `A_inf = W(𝒪[C]♭)`. Fix `ε ∈ 𝒪[C]♭`
such that `(ε ^ (1 / p))♯` is a primitive `p`-th root of unity, with cyclotomic period
`μ = [ε] - 1` and shifted period `φ⁻¹(μ)`.

Whenever `ϖ, ϖ' ∈ 𝒪[C]♭` satisfy `ϖ'♯ = ϖ♯`, we have `[ϖ] * μ ∣ [ϖ'] - [ϖ]` in `A_inf`: writing
`ϖ' = ϖ * η` with `η♯ = 1` (or `ϖ = ϖ' = 0` when `ϖ♯ = 0`), every Frobenius translate of `[η] - 1`
lies in `ker θ`, so `μ ∣ [η] - 1`. Combined with `Chart.dvd_map_sub` and `Chart.associated_E_xi`
(`Associated (c.E * φ⁻¹(μ)) μ`), any endomorphism of `𝒪[C]♭` fixing `𝔽_{p^f}` and preserving
`c.uniformizer.untilt`—in particular `PreTilt.map p τ` for `τ : 𝒪[C] →+* 𝒪[C]` fixing `𝔽_{p^f}`
and `θ(c.z)`—satisfies `c.z * μ ∣ σ s - s` and `c.z * φ⁻¹(μ) * c.E ∣ σ s - s` for all `s ∈ c.S`.

## Main results

* `TauCeti.Perfectoid.mu_dvd_teichmuller_sub_one`: if `η♯ = 1`, then `μ ∣ [η] - 1`.
* `TauCeti.Perfectoid.teichmuller_mul_mu_dvd_sub_of_untilt_eq`: if `ϖ'♯ = ϖ♯`, then
  `[ϖ] * μ ∣ [ϖ'] - [ϖ]`.
* `TauCeti.Perfectoid.Chart.associated_E_mul_frobeniusEquiv_symm_mu`: `Associated (c.E * φ⁻¹(μ)) μ`.
* `TauCeti.Perfectoid.Chart.z_mul_mu_dvd_wittMap_sub`: `c.z * μ ∣ WittVector.map g s - s` on `c.S`.
* `TauCeti.Perfectoid.Chart.z_mul_mu_dvd_map_sub`,
  `TauCeti.Perfectoid.Chart.z_mul_frobeniusEquiv_symm_mu_mul_E_dvd_map_sub`: both `c.z * μ` and
  `c.z * φ⁻¹(μ) * c.E` divide `WittVector.map (PreTilt.map p τ) s - s` on `c.S`.

## Provenance

Adapted from `teichmuller_mul_mu_dvd_sub_of_untilt_eq` and
`New.Lift.KummerChart.zTau_mul_E_dvd_smul_sub` in `src/Lib/PadicHodge/Kisin/KummerChartDeRham.lean`
of grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `ℂ_p` and the Galois action to arbitrary complete nonarchimedean perfectoid
fields `C` and arbitrary ring endomorphisms, and dropping `ϖ.untilt ≠ 0`.

## References

* M. Kisin, *Crystalline representations and F-crystals*, Progr. Math. 253 (2006).
* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  §3–§4.
-/

public section

open scoped _root_.NormedField Valued
open _root_.WittVector

namespace TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsPerfectoidTateRing p C]
  [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) (𝒪[C])]

/-- If `η ∈ 𝒪[C]♭` has untilt `1`, then `μ = [ε] - 1` divides `[η] - 1` in `W(𝒪[C]♭)`. -/
theorem mu_dvd_teichmuller_sub_one (ε : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)
    {η : PreTilt (𝒪[C]) p} (hη : η.untilt = 1) :
    mu p ε ∣ teichmuller p η - 1 := by
  rw [← mu_eq]
  exact PreTilt.mu_dvd_of_forall_fontaineTheta_iterate_eq_zero ε hε
    (PreTilt.fontaineTheta_iterate_frobeniusEquiv_mu_eq_zero η hη)

/-- **Teichmüller difference divisibility.** If two elements `ϖ, ϖ' ∈ 𝒪[C]♭` have the same untilt,
then `[ϖ] * μ` divides `[ϖ'] - [ϖ]` in `W(𝒪[C]♭)`. -/
theorem teichmuller_mul_mu_dvd_sub_of_untilt_eq (ε : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)
    {ϖ ϖ' : PreTilt (𝒪[C]) p} (heq : ϖ'.untilt = ϖ.untilt) :
    teichmuller p ϖ * mu p ε ∣ teichmuller p ϖ' - teichmuller p ϖ := by
  by_cases hϖ : ϖ.untilt = 0
  · have h0 : ϖ = 0 := zero_dvd_iff.mp <|
      PreTilt.untilt_dvd_untilt_iff.mp (by simp [hϖ])
    have h0' : ϖ' = 0 := zero_dvd_iff.mp <|
      PreTilt.untilt_dvd_untilt_iff.mp (by simp [heq, hϖ])
    simp [h0, h0']
  · obtain ⟨η, hη⟩ : ϖ ∣ ϖ' := PreTilt.untilt_dvd_untilt_iff.mp heq.symm.dvd
    have hη_one : η.untilt = 1 :=
      (mul_eq_left₀ hϖ).mp (by simpa [hη] using heq)
    rw [hη, map_mul, ← mul_sub_one]
    exact mul_dvd_mul_left _ (mu_dvd_teichmuller_sub_one ε hε hη_one)

namespace Chart

variable {f : ℕ} (c : Chart p 𝒪[C] f)

/-- For a chart `c` in `W(𝒪[C]♭)`, the product `c.E * φ⁻¹(μ)` is associated to `μ`. -/
theorem associated_E_mul_frobeniusEquiv_symm_mu (ε : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p) :
    Associated (c.E * (frobeniusEquiv p (PreTilt (𝒪[C]) p)).symm (mu p ε)) (mu p ε) := by
  conv_rhs => rw [mu_eq_xi_mul_frobeniusEquiv_symm p ε]
  exact (c.associated_E_xi ε hε).mul_right _

/-- If an endomorphism `g : 𝒪[C]♭ →+* 𝒪[C]♭` fixes `𝔽_{p^f}` pointwise and preserves the untilt of
`c.uniformizer`, then `c.z * μ` divides `WittVector.map g s - s` for every `s ∈ c.S`. -/
theorem z_mul_mu_dvd_wittMap_sub (ε : PreTilt (𝒪[C]) p)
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
    exact teichmuller_mul_mu_dvd_sub_of_untilt_eq ε hε hz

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
  refine c.z_mul_mu_dvd_wittMap_sub ε hε (PreTilt.map p τ) hconst ?_ hs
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

end Chart

end TauCeti.Perfectoid
