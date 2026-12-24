/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Chart.BMaxPlus
public import TauCeti.RingTheory.Perfectoid.Chart.Cyclotomic.Invariance

import TauCeti.RingTheory.Perfectoid.AMax.Theta
import TauCeti.RingTheory.Perfectoid.Chart.Invariance
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Specialization.Kernel
import TauCeti.RingTheory.Perfectoid.ShiftedFontaineTheta

/-!
# Endomorphisms fixing a chart move `S_B` by multiples of `z φ⁻¹(μ)`

Let `A` be a `p`-adically complete ring, `A_inf = W(A♭)`, `c` a chart over `A` whose `E` is
associated to `ξ`, and `S_B ⊆ B⁺_max` its ring (`TauCeti.Perfectoid.Chart.SB`). Let `σ` be a ring
endomorphism of `B⁺_max` that commutes with the Frobenius and extends a ring endomorphism `σW` of
`A_inf` which fixes the constants of the chart and satisfies `E ∣ σW z - z` and `z ∣ σW z` (so
that `σW` moves every element of `S` by a multiple of `E`). By `Chart.z_dvd_map_sub`, `z` divides
`σ y - y` for `y ∈ S_B`; here this is sharpened to `z ν` for every `ν ∈ A_inf` that divides all
`a` with `θ (φ ^ (m + 1) a) = 0` for all `m`.

For a complete perfectoid field `C`, `ε ∈ 𝒪[C]♭` with `(ε ^ (1 / p))♯` a primitive `p`-th root of
unity and `μ = [ε] - 1`, the element `ν = φ⁻¹(μ)` has this property, and the maps `σW` induced by
ring endomorphisms of `𝒪[C]` that fix the constants of the chart and `θ(z)` (for instance Galois
elements fixing the chart) satisfy the hypotheses: such a `σ` moves `S_B` by multiples of
`z φ⁻¹(μ)`.

## Main results

* `TauCeti.Perfectoid.Chart.isUnit_algebraMap_fontaineTheta_iterate_frobeniusEquiv_z`:
  `θ (φ ^ n z)` is a unit of `A[1/p]`.
* `TauCeti.Perfectoid.Chart.dvd_of_map_sub_eq_z_mul`: if `σ y - y = z b` with `y ∈ S_B`, then
  `ν ∣ b` in `B⁺_max`.
* `TauCeti.Perfectoid.Chart.z_mul_dvd_map_sub`: `z ν ∣ σ y - y` for `y ∈ S_B`.
* `TauCeti.Perfectoid.Chart.z_mul_frobeniusEquiv_symm_mu_dvd_map_sub`: over `𝒪[C]`,
  `z φ⁻¹(μ) ∣ σ y - y` for `y ∈ S_B`.

## Implementation notes

Write `σ y - y = z b`. The divisibility `ν ∣ b` is tested by `θ ∘ φ ^ (m + 1)` for all `m`
(`TauCeti.Perfectoid.BMaxPlus.dvd_of_forall_theta_iterate_frobenius_eq_zero`). As `φ` maps `S_B`
into itself and commutes with `σ`, `φ ^ (m + 1) (σ y - y) = σ y' - y'` with `y' ∈ S_B`, a
multiple of `E` (`Chart.algebraMap_E_dvd_map_sub`), which `θ` kills; and `θ (φ ^ (m + 1) z)` is a
power of `θ(z)`, a unit of `A[1/p]` because `θ(z) ^ e` is `-p` times a unit of `A`.

## Provenance

Adapted from `New.Lift.Chart.tau_mul_z_dvd_smul_sub` in `src/Lib/PadicHodge/RadiusLemma.lean` of
the community GRH project (https://github.com/leanprover-community/riemann-hypothesis at commit
`bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `ℂ_p` and the
Galois action to rings `A` and ring endomorphisms.
-/

public section

open scoped _root_.NormedField Valued
open _root_.WittVector

namespace TauCeti.Perfectoid.Chart

section General

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A] {f : ℕ} (c : Chart p A f)

/-- `θ (φ ^ n z)` is a unit of `A[1/p]`. -/
theorem isUnit_algebraMap_fontaineTheta_iterate_frobeniusEquiv_z (n : ℕ) :
    IsUnit (algebraMap A (Localization.Away (p : A))
      (fontaineTheta A p ((frobeniusEquiv p (PreTilt A p))^[n] c.z))) := by
  -- `θ(z) ^ e θ(A(z)) = -p`, and `p` is a unit of `A[1/p]`
  have h := congrArg (algebraMap A (Localization.Away (p : A)))
    c.untilt_pow_mul_fontaineTheta_unitSeries
  rw [map_mul, map_pow, map_neg] at h
  have hp := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : A))
    (p : A)).neg
  rw [← h] at hp
  rw [c.z_def, TauCeti.WittVector.fontaineTheta_iterate_frobeniusEquiv_teichmuller, map_pow]
  exact ((isUnit_pow_iff c.e_ne_zero).mp (isUnit_of_mul_isUnit_left hp)).pow _

variable [IsDomain (PreTilt A p)] {ε : PreTilt A p}
  (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸
    Ideal.span {(p : WittVector p (PreTilt A p))}) (xi p ε))
  (hE : Associated c.E (xi p ε))
  {σW : WittVector p (PreTilt A p) →+* WittVector p (PreTilt A p)}
  (hS : ∀ s ∈ c.S, c.E ∣ σW s - s)
  {σ : BMaxPlus p ε →+* BMaxPlus p ε}
  (hσ : ∀ a, σ (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) a) =
    algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (σW a))

include hξ hE hS hσ in
/-- Let `p` be a nonzerodivisor of `A` and let `σ` commute with the Frobenius of `B⁺_max` and
extend a ring endomorphism `σW` of `A_inf` that moves every `s ∈ S` by a multiple of `E`. Let
`ν ∈ A_inf` divide every `a` with `θ (φ ^ (m + 1) a) = 0` for all `m`. If `σ y - y = z b` with
`y ∈ S_B`, then `ν ∣ b` in `B⁺_max`. -/
theorem dvd_of_map_sub_eq_z_mul (hp : (p : A) ∈ nonZeroDivisors A)
    {ν : WittVector p (PreTilt A p)}
    (hν : ∀ a, (∀ m, fontaineTheta A p ((frobeniusEquiv p (PreTilt A p))^[m + 1] a) = 0) → ν ∣ a)
    (hφ : Function.Commute (BMaxPlus.frobenius p ε) σ) {y : BMaxPlus p ε} (hy : y ∈ c.SB ε)
    {b : BMaxPlus p ε}
    (hb : σ y - y = algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.z * b) :
    algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) ν ∣ b := by
  have hθ : fontaineTheta A p (xi p ε) = 0 := by
    obtain ⟨u, hu⟩ := hE
    rw [← hu, map_mul, c.fontaineTheta_E, zero_mul]
  -- test `ν ∣ b` by `θ ∘ φ ^ (m + 1)`: `φ ^ (m + 1) (σ y - y)` is a multiple of `E`
  refine BMaxPlus.dvd_of_forall_theta_iterate_frobenius_eq_zero p ε hξ hθ hp
    (s := fun m ↦ m + 1) hν fun m ↦ ?_
  have hy' : (BMaxPlus.frobenius p ε)^[m + 1] y ∈ c.SB ε :=
    Set.MapsTo.iterate (fun _ ↦ c.frobenius_mem_SB hξ hE) _ hy
  obtain ⟨u, hu⟩ := c.algebraMap_E_dvd_map_sub hξ hE hσ hS hy'
  have h1 := congrArg (BMaxPlus.frobenius p ε)^[m + 1] hb
  rw [iterate_map_sub, hφ.iterate_left (m + 1) y, hu, iterate_map_mul,
    BMaxPlus.iterate_frobenius_algebraMap_wittVector] at h1
  have h2 := congrArg (BMaxPlus.theta p ε hξ hθ) h1
  rw [map_mul, map_mul, BMaxPlus.theta_algebraMap_wittVector,
    BMaxPlus.theta_algebraMap_wittVector, c.fontaineTheta_E, map_zero, zero_mul, eq_comm,
    (c.isUnit_algebraMap_fontaineTheta_iterate_frobeniusEquiv_z _).mul_right_eq_zero] at h2
  exact h2

include hξ hE hσ in
/-- Let `p` be a nonzerodivisor of `A` and let `σ` commute with the Frobenius of `B⁺_max` and
extend a ring endomorphism `σW` of `A_inf` that fixes the constants of the chart and satisfies
`E ∣ σW z - z` and `z ∣ σW z`. Let `ν ∈ A_inf` divide every `a` with
`θ (φ ^ (m + 1) a) = 0` for all `m`. Then `z ν ∣ σ y - y` for every `y ∈ S_B`. -/
theorem z_mul_dvd_map_sub (hp : (p : A) ∈ nonZeroDivisors A) {ν : WittVector p (PreTilt A p)}
    (hν : ∀ a, (∀ m, fontaineTheta A p ((frobeniusEquiv p (PreTilt A p))^[m + 1] a) = 0) → ν ∣ a)
    (hconst : ∀ w, σW (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w) =
      WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w)
    (hEz : c.E ∣ σW c.z - c.z) (hz : c.z ∣ σW c.z)
    (hφ : Function.Commute (BMaxPlus.frobenius p ε) σ) {y : BMaxPlus p ε} (hy : y ∈ c.SB ε) :
    algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (c.z * ν) ∣ σ y - y := by
  obtain ⟨b, hb⟩ := c.z_dvd_map_sub hξ hE hσ hconst hz hy
  obtain ⟨d, rfl⟩ := c.dvd_of_map_sub_eq_z_mul hξ hE
    (fun s hs ↦ c.dvd_map_sub σW hconst hEz hs) hσ hp hν hφ hy hb
  exact ⟨d, by rw [hb, map_mul]; ring⟩

end General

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
