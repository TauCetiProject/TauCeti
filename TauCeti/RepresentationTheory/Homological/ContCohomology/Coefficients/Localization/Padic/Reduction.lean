/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree

/-!
# Reduction modulo `p ^ m` of `ℤ_[p]`-valued `1`-cocycles

For a `1`-cocycle `c : Γ → T` of a `ℤ_[p]`-representation `ρ` that is eventually divisible by
`p ^ m` near `1`, reducing `c` by a `Γ`-equivariant map `q : T →+ V` killed by `p ^ m` produces a
locally constant continuous `1`-cocycle in `TauCeti.ContCohomology.Z1 Γ V`. On a `p`-saturated
`ℤ_[p]`-submodule `Z ≤ (Γ → T)`, the kernel of `c ↦ q ∘ c` for `q.ker = p ^ m • T` is `p ^ m • Z`,
and surjective equivariant reduction hits every coboundary `TauCeti.ContCohomology.d0 Γ V v`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/BlochKato.lean` (`New.Period.crysCocycles.continuous_comp`,
`New.Period.IsPotentiallyCrystalline.comp_mem_Z1`,
`New.Period.IsPotentiallyCrystalline.ker_reducedCocycle`).
-/

public section

open Topology Filter

namespace TauCeti.ContCohomology

variable {p : ℕ} [Fact p.Prime] {Γ T V : Type*} [AddCommGroup T] [Module ℤ_[p] T] [AddCommGroup V]

/-- If `c : Γ → T` is a `1`-cocycle eventually divisible by `p ^ m` near `1` and `q : T →+ V`
is killed by `p ^ m`, then `q ∘ c` is locally constant. -/
theorem isLocallyConstant_comp_of_eventually_pow_smul
    [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ]
    (ρ : Representation ℤ_[p] Γ T) {c : Γ → T} (hc : ∀ g h : Γ, c (g * h) = c g + ρ g (c h))
    (m : ℕ) (hdiv : ∀ᶠ g in 𝓝 (1 : Γ), ∃ y : T, c g = (p : ℤ_[p]) ^ m • y)
    (q : T →+ V) (hq : ∀ y : T, p ^ m • q y = 0) :
    IsLocallyConstant (q ∘ c) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hmul : Filter.Tendsto (fun h : Γ ↦ g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa using ((continuous_const_mul g⁻¹).continuousAt (x := g)).tendsto
  filter_upwards [hmul.eventually hdiv] with h ⟨y, hy⟩
  have hgh : h = g * (g⁻¹ * h) := by simp
  rw [Function.comp_apply, Function.comp_apply, hgh, hc, hy]
  simp [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, hq]

/-- An equivariant reduction modulo `p ^ m` of an eventually `p ^ m`-divisible `1`-cocycle
lies in `TauCeti.ContCohomology.Z1 Γ V`. -/
theorem comp_mem_Z1_of_eventually_pow_smul
    [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [DistribMulAction Γ V]
    (ρ : Representation ℤ_[p] Γ T) {c : Γ → T} (hc : ∀ g h : Γ, c (g * h) = c g + ρ g (c h))
    (m : ℕ) (hdiv : ∀ᶠ g in 𝓝 (1 : Γ), ∃ y : T, c g = (p : ℤ_[p]) ^ m • y)
    (q : T →+ V) (hq_eq : ∀ (g : Γ) (x : T), q (ρ g x) = g • q x)
    (hq : ∀ y : T, p ^ m • q y = 0) :
    q ∘ c ∈ Z1 Γ V := by
  rw [mem_Z1_iff]
  exact ⟨(isLocallyConstant_comp_of_eventually_pow_smul ρ hc m hdiv q hq).continuous,
    fun g h ↦ by simp [hc g h, hq_eq, add_comm]⟩

/-- On a `p`-saturated `ℤ_[p]`-submodule `Z ≤ (Γ → T)`, a map `c ∈ Z` is killed by `q : T →+ V`
with kernel `p ^ m • T` if and only if `c ∈ p ^ m • Z`. -/
theorem comp_eq_zero_iff_exists_pow_smul
    {Z : Submodule ℤ_[p] (Γ → T)} (hZ : ∀ c : Γ → T, (p : ℤ_[p]) • c ∈ Z → c ∈ Z)
    {m : ℕ} {q : T →+ V}
    (hq : q.ker = (LinearMap.lsmul ℤ_[p] T ((p : ℤ_[p]) ^ m)).range.toAddSubgroup)
    {c : Γ → T} (hc : c ∈ Z) :
    q ∘ c = 0 ↔ ∃ b ∈ Z, (p : ℤ_[p]) ^ m • b = c := by
  have hsat : ∀ k : ℕ, ∀ b : Γ → T, (p : ℤ_[p]) ^ k • b ∈ Z → b ∈ Z := by
    intro k; induction k with
    | zero => intro b hb; simpa using hb
    | succ k ih => intro b hb; rw [pow_succ', mul_smul] at hb; exact ih b (hZ _ hb)
  constructor
  · intro h0
    have hdiv : ∀ g : Γ, ∃ y : T, (p : ℤ_[p]) ^ m • y = c g := fun g ↦ by
      have hg : c g ∈ q.ker := by
        rw [AddMonoidHom.mem_ker]
        simpa [Function.comp_apply, Pi.zero_apply] using congrFun h0 g
      rwa [hq] at hg
    choose b hb using hdiv
    have hbc : (p : ℤ_[p]) ^ m • b = c := funext hb
    exact ⟨b, hsat m b (hbc.symm ▸ hc), hbc⟩
  · rintro ⟨b, -, rfl⟩
    refine funext fun g ↦ ?_
    rw [Function.comp_apply, Pi.zero_apply, ← AddMonoidHom.mem_ker, hq]
    exact ⟨b g, rfl⟩

/-- Surjective `Γ`-equivariant reduction sends coboundaries of `ρ` onto all coboundaries of `V`. -/
theorem d0_mem_image_comp [Group Γ] [DistribMulAction Γ V]
    (ρ : Representation ℤ_[p] Γ T) {Z : Set (Γ → T)}
    (hZ : ∀ x : T, (fun g : Γ ↦ ρ g x - x) ∈ Z)
    {q : T →+ V} (hq_eq : ∀ (g : Γ) (x : T), q (ρ g x) = g • q x)
    (hq_surj : Function.Surjective q) (v : V) :
    d0 Γ V v ∈ (fun c ↦ q ∘ c) '' Z := by
  obtain ⟨x, rfl⟩ := hq_surj v
  exact ⟨fun g ↦ ρ g x - x, hZ x, funext fun g ↦ by simp [d0_apply, hq_eq]⟩

end TauCeti.ContCohomology
