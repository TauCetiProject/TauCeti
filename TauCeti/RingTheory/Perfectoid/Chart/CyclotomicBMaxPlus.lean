/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Chart.BMaxPlus
public import TauCeti.RingTheory.Perfectoid.Chart.CyclotomicInvariance

import TauCeti.RingTheory.Perfectoid.AMax.Theta
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Specialization.Kernel

/-!
# Endomorphisms fixing a chart move `S_B` by multiples of `z φ⁻¹(μ)`

Let `C` be a complete perfectoid nonarchimedean field of characteristic zero and residue
characteristic `p`, with valuation ring `𝒪[C]`, `A_inf = W(𝒪[C]♭)` and `B⁺_max`
(`TauCeti.Perfectoid.BMaxPlus`). Fix `ε ∈ 𝒪[C]♭` such that `(ε ^ (1 / p))♯` is a primitive
`p`-th root of unity, with `μ = [ε] - 1`, and a chart `c` with `E` associated to `ξ`, with ring
`S_B ⊆ B⁺_max` (`TauCeti.Perfectoid.Chart.SB`).

Let `τ : 𝒪[C] →+* 𝒪[C]` fix the constants of the chart and `θ(z)`, and let `σ` be a ring
endomorphism of `B⁺_max` that commutes with the Frobenius and extends the map of `A_inf` induced
by `τ` (for instance the action of a Galois element fixing the chart). `Chart.z_dvd_map_sub`
shows that `z` divides `σ y - y` for `y ∈ S_B`; here this is sharpened to `z φ⁻¹(μ)`.

## Main results

* `TauCeti.Perfectoid.Chart.E_dvd_map_E`: `E` divides its image under the map of `A_inf` induced
  by a ring endomorphism of `𝒪[C]`.
* `TauCeti.Perfectoid.Chart.algebraMap_E_dvd_map_sub`: `E ∣ σ y - y` for `y ∈ S_B`.
* `TauCeti.Perfectoid.Chart.frobeniusEquiv_symm_mu_dvd_of_map_sub_eq_z_mul`: if
  `σ y - y = z b` with `y ∈ S_B`, then `φ⁻¹(μ) ∣ b` in `B⁺_max`.
* `TauCeti.Perfectoid.Chart.z_mul_frobeniusEquiv_symm_mu_dvd_map_sub`: `z φ⁻¹(μ) ∣ σ y - y` for
  `y ∈ S_B`.

## Implementation notes

Write `σ y - y = z b`. The divisibility `φ⁻¹(μ) ∣ b` is tested by `θ ∘ φ ^ (m + 1)` for all `m`
(`TauCeti.Perfectoid.BMaxPlus.dvd_of_forall_theta_iterate_frobenius_eq_zero`). As `φ` maps `S_B`
into itself and commutes with `σ`, `φ ^ (m + 1) (σ y - y) = σ y' - y'` with `y' ∈ S_B`, a
multiple of `E`, which `θ` kills; and `θ (φ ^ (m + 1) z)` is a power of `θ(z) ≠ 0`.

## Provenance

Adapted from `New.Lift.Chart.tau_mul_z_dvd_smul_sub` in `src/Lib/PadicHodge/RadiusLemma.lean` of
the community GRH project (https://github.com/leanprover-community/riemann-hypothesis at commit
`bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `ℂ_p` and the
Galois action to complete perfectoid fields `C` and ring endomorphisms.

## References

* M. Kisin, *Crystalline representations and F-crystals*, Progr. Math. 253 (2006), Lemma 1.2.6.
-/

public section

open scoped _root_.NormedField Valued
open _root_.WittVector

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) (𝒪[C])]
  {f : ℕ} (c : Chart p 𝒪[C] f)

/-- `E` divides its image under the map of `A_inf` induced by a ring endomorphism of `𝒪[C]`:
Fontaine's map is natural and `E` generates its kernel. -/
theorem E_dvd_map_E (τ : 𝒪[C] →+* 𝒪[C]) : c.E ∣ WittVector.map (PreTilt.map p τ) c.E := by
  rw [← Ideal.mem_span_singleton, ← c.ker_fontaineTheta_eq_span_E, RingHom.mem_ker,
    theta_natural, c.fontaineTheta_E, map_zero]

/-- `θ (φ ^ n z) ≠ 0` in characteristic zero: `φ ^ n z = z ^ p ^ n`, and `θ(z) ^ e` is `-p` up to
a unit. -/
theorem fontaineTheta_iterate_frobeniusEquiv_z_ne_zero [CharZero C] (n : ℕ) :
    fontaineTheta (𝒪[C]) p ((frobeniusEquiv p (PreTilt (𝒪[C]) p))^[n] c.z) ≠ 0 := by
  induction n with
  | zero =>
    intro h
    have h' := c.untilt_pow_mul_fontaineTheta_unitSeries
    rw [Function.iterate_zero_apply, c.fontaineTheta_z] at h
    rw [h, zero_pow c.e_ne_zero, zero_mul, zero_eq_neg] at h'
    exact (Fact.out : p.Prime).ne_zero (by simpa using congrArg ((↑) : 𝒪[C] → C) h')
  | succ n ih =>
    rw [WittVector.frobeniusEquiv_apply] at ih ⊢
    rw [Function.iterate_succ_apply, c.z_def, frobenius_teichmuller, ← c.z_def,
      iterate_map_pow, map_pow]
    exact pow_ne_zero _ ih

variable [CompleteSpace C] [IsPerfectoidTateRing p C] {ε : PreTilt (𝒪[C]) p}
  (hξ : IsSMulRegular (WittVector p (PreTilt (𝒪[C]) p) ⧸
    Ideal.span {(p : WittVector p (PreTilt (𝒪[C]) p))}) (xi p ε))
  (hE : Associated c.E (xi p ε))
  (hε : IsPrimitiveRoot (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)
  (τ : 𝒪[C] →+* 𝒪[C])
  (hconst : ∀ x : frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f, PreTilt.map p τ x = x)
  (hz : τ (fontaineTheta (𝒪[C]) p c.z) = fontaineTheta (𝒪[C]) p c.z)
  {σ : BMaxPlus p ε →+* BMaxPlus p ε}
  (hσ : ∀ a, σ (algebraMap (WittVector p (PreTilt (𝒪[C]) p)) (BMaxPlus p ε) a) =
    algebraMap (WittVector p (PreTilt (𝒪[C]) p)) (BMaxPlus p ε)
      (WittVector.map (PreTilt.map p τ) a))

include hξ hE hε hconst hz hσ in
/-- `σ` moves the elements of `S_B` by multiples of `E`: write `p ^ (1 + n) y = s + E w` with
`s ∈ S` and `w ∈ S_B`; then `σ` moves `s` by a multiple of `E` and sends `E` to a multiple
of `E`. -/
theorem algebraMap_E_dvd_map_sub {y : BMaxPlus p ε} (hy : y ∈ c.SB ε) :
    algebraMap (WittVector p (PreTilt (𝒪[C]) p)) (BMaxPlus p ε) c.E ∣ σ y - y := by
  have hϖ := c.uniformizer_ne_zero_of_associated hξ hE
  obtain ⟨⟨a, _, n, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers (p : AMax p ε)) y
  have hν : c.E ∣ xi p ε - p * 0 := by
    rw [mul_zero, sub_zero]
    exact hE.dvd
  obtain ⟨s, w, -, h⟩ := c.exists_natCast_pow_mul_extendedCoord_eq_add hξ hE hϖ (c.oneIndex hϖ)
    ⟨c.E, c.E_mem_S⟩ hν a 1
  have hya : algebraMap (AMax p ε) (BMaxPlus p ε) a = (p : BMaxPlus p ε) ^ n * y := by
    dsimp only at ha
    rw [← ha, map_pow, map_natCast, mul_comm]
  rw [hya, c.extendedCoord_mul_of_mem_SB hξ hE hϖ _ (pow_mem (natCast_mem _ p) n),
    c.extendedCoord_oneIndex_eq_self hξ hE hϖ hy, algebraMap_S_eq, algebraMap_S_eq] at h
  obtain ⟨u, hu⟩ := (dvd_mul_left c.E _).trans
    (c.z_mul_frobeniusEquiv_symm_mu_mul_E_dvd_map_sub ε hε τ hconst hz s.property)
  obtain ⟨v, hv⟩ := c.E_dvd_map_E τ
  have h1 := congrArg σ h
  simp only [map_mul, map_pow, map_natCast, map_add, hσ] at h1
  have hu' := congrArg (algebraMap (WittVector p (PreTilt (𝒪[C]) p)) (BMaxPlus p ε)) hu
  have hv' := congrArg (algebraMap (WittVector p (PreTilt (𝒪[C]) p)) (BMaxPlus p ε)) hv
  simp only [map_mul, map_sub] at hu' hv'
  refine ((BMaxPlus.isUnit_natCast p ε).pow (1 + n)).dvd_mul_left.mp
    ⟨algebraMap _ _ u + algebraMap _ _ v * σ w - w, ?_⟩
  linear_combination h1 - h + hu' + σ w * hv'

include hξ hE hε hconst hz hσ in
/-- If `σ y - y = z b` with `y ∈ S_B`, then `φ⁻¹(μ) ∣ b` in `B⁺_max`. This is tested by
`θ ∘ φ ^ (m + 1)`, which kills `σ y - y` but not `z`. -/
theorem frobeniusEquiv_symm_mu_dvd_of_map_sub_eq_z_mul [CharZero C]
    (hφ : Function.Commute (BMaxPlus.frobenius p ε) σ) {y : BMaxPlus p ε} (hy : y ∈ c.SB ε)
    {b : BMaxPlus p ε}
    (hb : σ y - y = algebraMap (WittVector p (PreTilt (𝒪[C]) p)) (BMaxPlus p ε) c.z * b) :
    algebraMap (WittVector p (PreTilt (𝒪[C]) p)) (BMaxPlus p ε)
      ((frobeniusEquiv p (PreTilt (𝒪[C]) p)).symm (mu p ε)) ∣ b := by
  have hθ : fontaineTheta (𝒪[C]) p (xi p ε) = 0 := by
    obtain ⟨u, hu⟩ := hE
    rw [← hu, map_mul, c.fontaineTheta_E, zero_mul]
  have hp : (p : 𝒪[C]) ≠ 0 := fun h ↦
    (Fact.out : p.Prime).ne_zero (by simpa using congrArg ((↑) : 𝒪[C] → C) h)
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hp
  have : IsDomain (Localization.Away (p : 𝒪[C])) := IsLocalization.isDomain_localization hle
  have hW (n : ℕ) (a : WittVector p (PreTilt (𝒪[C]) p)) :
      (BMaxPlus.frobenius p ε)^[n] (algebraMap _ (BMaxPlus p ε) a) =
        algebraMap _ (BMaxPlus p ε) ((frobeniusEquiv p (PreTilt (𝒪[C]) p))^[n] a) :=
    (Function.Semiconj.iterate_right
      (fun a ↦ (BMaxPlus.frobenius_algebraMap_wittVector p ε a).symm) n a).symm
  refine BMaxPlus.dvd_of_forall_theta_iterate_frobenius_eq_zero p ε hξ hθ
    (mem_nonZeroDivisors_of_ne_zero hp) (s := fun m ↦ m + 1)
    (fun a ha ↦ PreTilt.frobeniusEquiv_symm_mu_dvd_of_forall_fontaineTheta_iterate_succ_eq_zero
      ε hε ha) fun m ↦ ?_
  have hy' : (BMaxPlus.frobenius p ε)^[m + 1] y ∈ c.SB ε :=
    Set.MapsTo.iterate (fun _ ↦ c.frobenius_mem_SB hξ hE) _ hy
  obtain ⟨u, hu⟩ := c.algebraMap_E_dvd_map_sub hξ hE hε τ hconst hz hσ hy'
  have h1 := congrArg (BMaxPlus.frobenius p ε)^[m + 1] hb
  rw [iterate_map_sub, hφ.iterate_left (m + 1) y, hu, iterate_map_mul, hW] at h1
  have h2 := congrArg (BMaxPlus.theta p ε hξ hθ) h1
  rw [map_mul, map_mul, BMaxPlus.theta_algebraMap_wittVector,
    BMaxPlus.theta_algebraMap_wittVector, c.fontaineTheta_E, map_zero, zero_mul, eq_comm,
    mul_eq_zero, map_eq_zero_iff _ (IsLocalization.injective _ hle)] at h2
  exact h2.resolve_left (c.fontaineTheta_iterate_frobeniusEquiv_z_ne_zero _)

include hξ hE hε hconst hz hσ in
/-- `σ` moves the elements of `S_B` by multiples of `z φ⁻¹(μ)` (CRKM 2.3 (d)). -/
theorem z_mul_frobeniusEquiv_symm_mu_dvd_map_sub [CharZero C]
    (hφ : Function.Commute (BMaxPlus.frobenius p ε) σ) {y : BMaxPlus p ε} (hy : y ∈ c.SB ε) :
    algebraMap (WittVector p (PreTilt (𝒪[C]) p)) (BMaxPlus p ε)
      (c.z * (frobeniusEquiv p (PreTilt (𝒪[C]) p)).symm (mu p ε)) ∣ σ y - y := by
  have hconstW (w : WittVector p (frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f)) :
      WittVector.map (PreTilt.map p τ)
          (WittVector.map (frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f).subtype w) =
        WittVector.map (frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f).subtype w := by
    have hcomp : (PreTilt.map p τ).comp (frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f).subtype =
        (frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f).subtype := RingHom.ext hconst
    rw [← RingHom.comp_apply, ← WittVector.map_comp, hcomp]
  have hzz : c.z ∣ WittVector.map (PreTilt.map p τ) c.z := by
    obtain ⟨d, hd⟩ := c.z_mul_mu_dvd_map_sub ε hε τ hconst hz c.z_mem_S
    exact ⟨1 + mu p ε * d, by rw [eq_add_of_sub_eq hd]; ring⟩
  obtain ⟨b, hb⟩ := c.z_dvd_map_sub hξ hE hσ hconstW hzz hy
  obtain ⟨d, rfl⟩ :=
    c.frobeniusEquiv_symm_mu_dvd_of_map_sub_eq_z_mul hξ hE hε τ hconst hz hσ hφ hy hb
  exact ⟨d, by rw [hb, map_mul]; ring⟩

end TauCeti.Perfectoid.Chart
