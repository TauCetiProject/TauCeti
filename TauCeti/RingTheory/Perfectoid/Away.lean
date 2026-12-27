/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Frobenius
public import TauCeti.RingTheory.Huber.LocalizationTopology.Away
public import TauCeti.RingTheory.Perfectoid.Basic
public import TauCeti.RingTheory.Perfectoid.Untilt

import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.Algebra.Ring.NonZeroDivisors
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-!
# Perfectoid Tate rings from integral perfectoid rings

Let `p` be a prime and `A₀` a commutative ring with a nonzerodivisor `π ∈ A₀` such that `π ^ p ∣ p`,
`A₀` is `π`-adically complete and separated, and relative Frobenius
`A₀ ⧸ (π) → A₀ ⧸ (π ^ p)` is bijective (so `A₀` is an integral perfectoid ring by
`TauCeti.Perfectoid.IsIntegralPerfectoid.of_bijective_frobeniusModPow`). Let `A = A₀[1/π]` carry a
topology whose neighbourhoods of zero have basis `πⁿ A₀`. Then `A` is automatically Tate, complete,
and Hausdorff (`TauCeti.Huber.isTateRing_of_hasBasis`, `completeSpace_of_hasBasis`,
`t2Space_of_hasBasis`) as well as uniform (`TauCeti.Huber.isUniform_of_dvd_of_pow_dvd_pow`), hence
a perfectoid Tate ring, and after replacing `π` by an associated element `ϖ.untilt` with compatible
`p`-power roots `wₙ = ((φ⁻¹)^[n] ϖ).untilt ∈ A₀` (`PreTilt.exists_associated_untilt`), the
power-bounded elements are `{x ∈ A | ∀ n, wₙ * x ∈ A₀}`, with `A₀ ⊆ A°` and `π A° ⊆ A₀`
(Bhatt–Morrow–Scholze, *Integral `p`-adic Hodge theory*, Lemma 3.21).

## Main results

* `TauCeti.Perfectoid.isPowerBounded_iff_forall_untilt_mul_mem_range`: under
  `[Fact ¬IsUnit (p : A₀)]`, `IsAdicComplete (span {(p : A₀)}) A₀`, regularity `π ∈ A₀⁰`, and
  the root condition `π ^ p ∣ a ^ p → π ∣ a`, if `ϖ : PreTilt A₀ p` satisfies
  `Associated π ϖ.untilt`, then `x ∈ A` is power-bounded iff `wₙ * x ∈ A₀` for all `n` along the
  compatible tower `wₙ = ((φ⁻¹)^[n] ϖ).untilt`.
* `TauCeti.Perfectoid.isPerfectoidTateRing_of_bijective_frobeniusModPow`: `A = A₀[1/π]` is a
  perfectoid Tate ring (with `IsTateRing`, `CompleteSpace`, and `T2Space` inferred from the basis)
  when `π ∈ A₀⁰`, `π ^ p ∣ p`, `A₀` is `π`-adically complete and separated, and relative Frobenius
  `A₀ ⧸ (π) → A₀ ⧸ (π ^ p)` is bijective.
* `TauCeti.Perfectoid.isPerfectoidTateRing_away_adicCompletion_of_bijective_frobeniusModPow`: the
  same for `Â₀[1/π]`, with `Â₀` the `π`-adic completion of a ring `A₀` that need not be complete,
  when `π ∈ A₀⁰`, `π ^ p ∣ p` and relative Frobenius `A₀ ⧸ (π) → A₀ ⧸ (π ^ p)` is bijective.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Lemma 3.21.
* P. Scholze, *Perfectoid spaces*, Lemmas 5.6–5.7.
-/

public section

open Filter Ideal Topology TauCeti.Huber
open scoped nonZeroDivisors

namespace TauCeti.Perfectoid

section Roots

variable {p : ℕ} [hp : Fact p.Prime] {A₀ : Type*} [CommRing A₀] {π : A₀}
  {A : Type*} [CommRing A] [Algebra A₀ A]

/-- Regularity and the root condition `w ^ p ∣ a ^ p → w ∣ a` propagate along the `p`-power root
tower of `ϖ : PreTilt A₀ p`. -/
private theorem root_tower_step [Fact ¬IsUnit (p : A₀)] [IsAdicComplete (span {(p : A₀)}) A₀]
    (hπ : π ∈ A₀⁰) (hroot : ∀ a : A₀, π ^ p ∣ a ^ p → π ∣ a)
    {ϖ : PreTilt A₀ p} (hass : Associated π ϖ.untilt) (n : ℕ) :
    (((frobeniusEquiv (PreTilt A₀ p) p).symm^[n]) ϖ).untilt ∈ A₀⁰ ∧
      ∀ a : A₀, (((frobeniusEquiv (PreTilt A₀ p) p).symm^[n]) ϖ).untilt ^ p ∣ a ^ p →
        (((frobeniusEquiv (PreTilt A₀ p) p).symm^[n]) ϖ).untilt ∣ a := by
  induction n with
  | zero =>
    obtain ⟨u, hu⟩ := hass
    refine ⟨by simpa [← hu] using mul_mem hπ u.isUnit.mem_nonZeroDivisors, fun a ha ↦ ?_⟩
    simp only [Function.iterate_zero, id_eq] at ha ⊢
    rw [← hu, mul_pow] at ha
    rw [← hu]
    exact (Units.mul_right_dvd).mpr (hroot a ((dvd_mul_right (π ^ p) ((u : A₀) ^ p)).trans ha))
  | succ n ih =>
    set w1 := (((frobeniusEquiv (PreTilt A₀ p) p).symm^[n + 1]) ϖ).untilt
    set w0 := (((frobeniusEquiv (PreTilt A₀ p) p).symm^[n]) ϖ).untilt
    have hpow : w1 ^ p = w0 := PreTilt.untilt_iterate_frobeniusEquiv_symm_succ_pow ϖ n
    have hreg : w1 ∈ A₀⁰ :=
      (TauCeti.pow_mem_nonZeroDivisors_iff hp.out.ne_zero).mp (hpow.symm ▸ ih.1)
    exact ⟨hreg, fun a ha ↦
      TauCeti.dvd_of_pow_dvd_pow hp.out.ne_zero (hpow.symm ▸ ih.1) (hpow.symm ▸ ih.2) ha⟩

/-- **Characterisation of power-bounded elements of `A₀[1/π]`** (Bhatt–Morrow–Scholze, *Integral
`p`-adic Hodge theory*, Lemma 3.21): assuming `Fact ¬IsUnit (p : A₀)`, `A₀` `p`-adically complete,
`π ∈ A₀⁰`, and `π ^ p ∣ a ^ p → π ∣ a`, if `ϖ : PreTilt A₀ p` satisfies `Associated π ϖ.untilt`,
then an element `x ∈ A₀[1/π]` is power-bounded if and only if `wₙ * x ∈ A₀` for every `n` along the
compatible `p`-power root tower `wₙ = ((φ⁻¹)^[n] ϖ).untilt` of `ϖ.untilt`. -/
theorem isPowerBounded_iff_forall_untilt_mul_mem_range
    [IsLocalization.Away π A] [TopologicalSpace A]
    [Fact ¬IsUnit (p : A₀)] [IsAdicComplete (span {(p : A₀)}) A₀]
    (h : (𝓝 (0 : A)).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (awayNhd π A n : Set A))
    (hπ : π ∈ A₀⁰) (hroot : ∀ a : A₀, π ^ p ∣ a ^ p → π ∣ a)
    {ϖ : PreTilt A₀ p} (hass : Associated π ϖ.untilt) {x : A} :
    IsPowerBounded x ↔
      ∀ n : ℕ, algebraMap A₀ A (((frobeniusEquiv (PreTilt A₀ p) p).symm^[n]) ϖ).untilt * x ∈
        (algebraMap A₀ A).range := by
  set t : ℕ → A₀ := fun n ↦ (((frobeniusEquiv (PreTilt A₀ p) p).symm^[n]) ϖ).untilt
  have ht (n : ℕ) : t (n + 1) ^ p = t n :=
    PreTilt.untilt_iterate_frobeniusEquiv_symm_succ_pow ϖ n
  have hass0 : Associated π (t 0) := by simpa [t] using hass
  have : IsLocalization.Away (t 0) A := IsLocalization.Away.of_associated hass0
  have hbasis := hasBasis_awayNhd_of_pow_associated h one_ne_zero ((pow_one (t 0)).symm ▸ hass0)
  exact isPowerBounded_iff_forall_mul_mem_range hbasis hp.out.one_lt ht
    (root_tower_step hπ hroot hass 0).1 fun z hz n ↦
      ((root_tower_step hπ hroot hass 1).2 z ((ht 0).symm ▸ hz)).mul_left (t n)

/-- **Perfectoid Tate rings from integral perfectoid rings** (Bhatt–Morrow–Scholze, *Integral
`p`-adic Hodge theory*, Lemma 3.21): if `A₀` is `π`-adically complete for a nonzerodivisor `π` with
`π ^ p ∣ p` and bijective relative Frobenius `A₀ ⧸ (π) → A₀ ⧸ (π ^ p)`, then `A = A₀[1/π]` equipped
with its `π`-adic topology is automatically a complete Hausdorff Tate ring and is a perfectoid Tate
ring. -/
theorem isPerfectoidTateRing_of_bijective_frobeniusModPow
    [IsLocalization.Away π A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    (h : (𝓝 (0 : A)).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (awayNhd π A n : Set A))
    {hdvd : π ^ p ∣ (p : A₀)} [IsAdicComplete (span {π}) A₀]
    (hπ : π ∈ A₀⁰) (hbij : Function.Bijective (frobeniusModPow p hdvd)) :
    letI : IsTateRing A := isTateRing_of_hasBasis h
    letI : CompleteSpace A := completeSpace_of_hasBasis h hπ
    letI : T2Space A := t2Space_of_hasBasis h hπ
    IsPerfectoidTateRing p A := by
  let : IsTateRing A := isTateRing_of_hasBasis h
  let : CompleteSpace A := completeSpace_of_hasBasis h hπ
  let : T2Space A := t2Space_of_hasBasis h hπ
  let ϖ : (algebraMap A₀ A).range := ⟨algebraMap A₀ A π, π, rfl⟩
  have hϖp : ϖ ^ p ∣ (p : (algebraMap A₀ A).range) := by
    obtain ⟨c, hc⟩ := hdvd
    exact ⟨⟨algebraMap A₀ A c, c, rfl⟩, Subtype.ext (by
      simpa only [Subring.coe_natCast, Subring.coe_pow, Subring.coe_mul, ϖ, ← map_pow, ← map_mul,
        map_natCast] using congrArg (algebraMap A₀ A) hc)⟩
  have hbij' : Function.Bijective (frobeniusModPow p hϖp) := by
    refine ⟨(frobeniusModPow_injective_iff hϖp).mpr
        (dvd_of_pow_dvd_pow_range_algebraMap hπ ((frobeniusModPow_injective_iff hdvd).mp hbij.1)),
      (frobeniusModPow_surjective_iff hϖp).mpr ?_⟩
    · rintro ⟨_, a, rfl⟩
      obtain ⟨b, c, hbc⟩ := (frobeniusModPow_surjective_iff hdvd).mp hbij.2 a
      refine ⟨⟨algebraMap A₀ A b, b, rfl⟩, ⟨algebraMap A₀ A c, c, rfl⟩, Subtype.ext ?_⟩
      simpa [ϖ, map_sub, map_pow, map_mul] using congrArg (algebraMap A₀ A) hbc
  exact IsPerfectoidTateRing.of_bijective_frobeniusModPow
    (isOpen_range_algebraMap_of_hasBasis h) (isBounded_range_algebraMap_of_hasBasis h)
    (isPseudoUniformizer_algebraMap_of_hasBasis h) hϖp hbij'

omit [Algebra A₀ A] in
/-- **Perfectoid Tate rings from completions.** Let `π ∈ A₀` be a nonzerodivisor with `π ^ p ∣ p`
and bijective relative Frobenius `A₀ ⧸ (π) → A₀ ⧸ (π ^ p)`; the ring `A₀` need not be `π`-adically
complete. Let `Â₀` be its `π`-adic completion. Then `A = Â₀[1/π]` with its `π`-adic topology is a
complete Hausdorff Tate ring and a perfectoid Tate ring. -/
theorem isPerfectoidTateRing_away_adicCompletion_of_bijective_frobeniusModPow
    [Algebra (AdicCompletion (span {π}) A₀) A]
    [IsLocalization.Away (algebraMap A₀ (AdicCompletion (span {π}) A₀) π) A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    (h : (𝓝 (0 : A)).HasBasis (fun _ : ℕ ↦ True) fun n ↦
      (awayNhd (algebraMap A₀ (AdicCompletion (span {π}) A₀) π) A n : Set A))
    (hdvd : π ^ p ∣ (p : A₀)) (hπ : π ∈ A₀⁰)
    (hbij : Function.Bijective (frobeniusModPow p hdvd)) :
    ∃ (_ : IsTateRing A) (_ : CompleteSpace A) (_ : T2Space A), IsPerfectoidTateRing p A := by
  have hdvd' : algebraMap A₀ (AdicCompletion (span {π}) A₀) π ^ p ∣
      (p : AdicCompletion (span {π}) A₀) := by
    simpa using map_dvd (algebraMap A₀ (AdicCompletion (span {π}) A₀)) hdvd
  have : IsAdicComplete (span {algebraMap A₀ (AdicCompletion (span {π}) A₀) π})
      (AdicCompletion (span {π}) A₀) := by
    simpa [map_span] using
      AdicCompletion.isAdicComplete_self (span {π}) (Submodule.fg_span_singleton π)
  have hπ' := isRegular_iff_mem_nonZeroDivisors.mp
    (isRegular_iff_mem_nonZeroDivisors.mpr hπ).adicCompletion
  exact ⟨isTateRing_of_hasBasis h, completeSpace_of_hasBasis h hπ', t2Space_of_hasBasis h hπ',
    isPerfectoidTateRing_of_bijective_frobeniusModPow h hπ'
      ((frobeniusModPow_adicCompletion_bijective_iff hdvd hdvd').mpr hbij)⟩

end Roots

end TauCeti.Perfectoid
