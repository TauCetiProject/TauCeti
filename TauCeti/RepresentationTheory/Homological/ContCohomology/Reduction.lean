/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Reduction of `1`-cocycles modulo a scalar

This file provides ring-agnostic reduction lemmas for `1`-cocycles of a representation
`ρ : Representation R Γ T`:

* `Representation.isLocallyConstant_comp_of_eventually_smul` and
  `Representation.comp_mem_Z1_of_eventually_smul`: if a `1`-cocycle `c : Γ → T` is
  eventually divisible by `a : R` near `1` and `q : T →+ V` kills `a • T`, then `q ∘ c` is locally
  constant (and lies in `Z1 Γ V` when `q` is `Γ`-equivariant).
* `TauCeti.ContCohomology.comp_eq_zero_iff_exists_smul` and
  `TauCeti.ContCohomology.comp_eq_zero_iff_exists_pow_smul`: on an `a`-saturated `R`-submodule
  `Z ≤ (Γ → T)`, the kernel of `c ↦ q ∘ c` for `q.ker = a • T` (resp. `a ^ m • T`) is `a • Z`
  (resp. `a ^ m • Z`).
* `Representation.d0_mem_image_comp`: surjective `Γ`-equivariant reduction hits every
  coboundary `d0 Γ V v`.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/BlochKato.lean` (`New.Period.crysCocycles.continuous_comp`,
`New.Period.IsPotentiallyCrystalline.comp_mem_Z1`,
`New.Period.IsPotentiallyCrystalline.ker_reducedCocycle`).
-/

public section

open Topology Filter

namespace Representation

open TauCeti.ContCohomology

variable {R Γ T V : Type*} [AddCommGroup T] [AddCommGroup V]

/-- If `c : Γ → T` is a `1`-cocycle eventually divisible by `a : R` near `1` and `q : T →+ V`
kills `a • T`, then `q ∘ c` is locally constant. -/
theorem isLocallyConstant_comp_of_eventually_smul
    [Semiring R] [Module R T] [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ]
    (ρ : Representation R Γ T) {c : Γ → T} (hc : ∀ g h : Γ, c (g * h) = c g + ρ g (c h))
    (a : R) (hdiv : ∀ᶠ g in 𝓝 (1 : Γ), ∃ y : T, c g = a • y)
    (q : T →+ V) (hq : ∀ y : T, q (a • y) = 0) :
    IsLocallyConstant (q ∘ c) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hmul : Filter.Tendsto (fun h : Γ ↦ g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa using ((continuous_const_mul g⁻¹).continuousAt (x := g)).tendsto
  filter_upwards [hmul.eventually hdiv] with h ⟨y, hy⟩
  have hgh : h = g * (g⁻¹ * h) := by simp
  rw [Function.comp_apply, Function.comp_apply, hgh, hc, hy, map_add, map_smul, hq, add_zero]

/-- An equivariant reduction killing `a • T` sends an eventually `a`-divisible `1`-cocycle into
`TauCeti.ContCohomology.Z1 Γ V`. -/
theorem comp_mem_Z1_of_eventually_smul
    [Semiring R] [Module R T] [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [DistribMulAction Γ V]
    (ρ : Representation R Γ T) {c : Γ → T} (hc : ∀ g h : Γ, c (g * h) = c g + ρ g (c h))
    (a : R) (hdiv : ∀ᶠ g in 𝓝 (1 : Γ), ∃ y : T, c g = a • y)
    (q : T →+ V) (hq_eq : ∀ (g : Γ) (x : T), q (ρ g x) = g • q x)
    (hq : ∀ y : T, q (a • y) = 0) :
    q ∘ c ∈ Z1 Γ V := by
  rw [mem_Z1_iff]
  exact ⟨(isLocallyConstant_comp_of_eventually_smul ρ hc a hdiv q hq).continuous,
    fun g h ↦ by simp [hc g h, hq_eq, add_comm]⟩

end Representation

namespace TauCeti.ContCohomology

variable {R Γ T V : Type*} [AddCommGroup T] [AddCommGroup V]

/-- On an `a`-saturated `R`-submodule `Z ≤ (Γ → T)`, a map `c ∈ Z` is killed by `q : T →+ V`
with kernel `a • T` if and only if `c ∈ a • Z`. -/
theorem comp_eq_zero_iff_exists_smul
    [CommRing R] [Module R T]
    {Z : Submodule R (Γ → T)} {a : R} (hZ : ∀ c : Γ → T, a • c ∈ Z → c ∈ Z)
    {q : T →+ V} (hq : q.ker = (LinearMap.lsmul R T a).range.toAddSubgroup)
    {c : Γ → T} (hc : c ∈ Z) :
    q ∘ c = 0 ↔ ∃ b ∈ Z, a • b = c := by
  constructor
  · intro h0
    have hdiv : ∀ g : Γ, ∃ y : T, a • y = c g := fun g ↦ by
      have hg : c g ∈ q.ker := by
        rw [AddMonoidHom.mem_ker]
        simpa [Function.comp_apply, Pi.zero_apply] using congrFun h0 g
      rwa [hq] at hg
    choose b hb using hdiv
    have hbc : a • b = c := funext hb
    exact ⟨b, hZ b (hbc.symm ▸ hc), hbc⟩
  · rintro ⟨b, -, rfl⟩
    refine funext fun g ↦ ?_
    rw [Function.comp_apply, Pi.zero_apply, ← AddMonoidHom.mem_ker, hq]
    exact ⟨b g, rfl⟩

/-- On an `a`-saturated `R`-submodule `Z ≤ (Γ → T)`, a map `c ∈ Z` is killed by `q : T →+ V`
with kernel `a ^ m • T` if and only if `c ∈ a ^ m • Z`. -/
theorem comp_eq_zero_iff_exists_pow_smul
    [CommRing R] [Module R T]
    {Z : Submodule R (Γ → T)} {a : R} (hZ : ∀ c : Γ → T, a • c ∈ Z → c ∈ Z)
    {m : ℕ} {q : T →+ V} (hq : q.ker = (LinearMap.lsmul R T (a ^ m)).range.toAddSubgroup)
    {c : Γ → T} (hc : c ∈ Z) :
    q ∘ c = 0 ↔ ∃ b ∈ Z, a ^ m • b = c := by
  have hsat : ∀ k : ℕ, ∀ b : Γ → T, a ^ k • b ∈ Z → b ∈ Z := by
    intro k; induction k with
    | zero => intro b hb; simpa using hb
    | succ k ih => intro b hb; rw [pow_succ', mul_smul] at hb; exact ih b (hZ _ hb)
  exact comp_eq_zero_iff_exists_smul (hsat m) hq hc

end TauCeti.ContCohomology

namespace Representation

open TauCeti.ContCohomology

variable {R Γ T V : Type*} [AddCommGroup T] [AddCommGroup V]

/-- Surjective `Γ`-equivariant reduction sends coboundaries of `ρ` onto all coboundaries of `V`. -/
theorem d0_mem_image_comp [Semiring R] [Module R T] [Group Γ] [DistribMulAction Γ V]
    (ρ : Representation R Γ T) {Z : Set (Γ → T)}
    (hZ : ∀ x : T, (fun g : Γ ↦ ρ g x - x) ∈ Z)
    {q : T →+ V} (hq_eq : ∀ (g : Γ) (x : T), q (ρ g x) = g • q x)
    (hq_surj : Function.Surjective q) (v : V) :
    d0 Γ V v ∈ (fun c ↦ q ∘ c) '' Z := by
  obtain ⟨x, rfl⟩ := hq_surj v
  exact ⟨fun g ↦ ρ g x - x, hZ x, funext fun g ↦ by simp [d0_apply, hq_eq]⟩

end Representation
