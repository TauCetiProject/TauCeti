/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Neighborhood
public import Mathlib.Topology.UniformSpace.DiscreteUniformity
public import Mathlib.Topology.UniformSpace.Pi
public import TauCeti.RingTheory.TowerLimit

/-!
# The inverse-limit topology on a limit of a tower of discrete rings

Let `R` be the limit of a tower of rings `A₀ ← A₁ ← A₂ ← ⋯` with projections `π n : R →+* A n`
(`TauCeti.IsRingTowerLimit`). When every stage `A n` is discrete and `R` carries the topology
induced by `r ↦ (π n r)_n` into the product of the stages, the inverse-limit topology, the kernels
of the projections form a basis of neighbourhoods of zero
(`TauCeti.IsRingTowerLimit.hasBasis_nhds_zero`). An additive map from `R` to a discrete group is
then continuous exactly when it kills the kernel of some projection
(`TauCeti.IsRingTowerLimit.continuous_iff_exists_π_eq_zero`). The compatible sequences form a
closed subset of the product (`TauCeti.isClosed_ringTowerLimit`), so for the induced uniform
structure of discrete stages the limit is complete (`TauCeti.IsRingTowerLimit.completeSpace`).

## Main results

* `TauCeti.isClosed_ringTowerLimit`: the compatible sequences form a closed subset of the product
  of the discrete stages.
* `TauCeti.IsRingTowerLimit.hasBasis_nhds_zero`: the kernels of the projections form a basis of
  neighbourhoods of zero.
* `TauCeti.IsRingTowerLimit.continuous_iff_exists_π_eq_zero`: an additive map to a discrete group
  is continuous exactly when it kills the kernel of some projection.
* `TauCeti.IsRingTowerLimit.completeSpace`: the limit is complete.
-/

public section

open Filter Topology

namespace TauCeti

variable {A : ℕ → Type*} [∀ n, Ring (A n)]

section DiscreteTopology

variable [∀ n, TopologicalSpace (A n)] [∀ n, DiscreteTopology (A n)]

/-- The compatible sequences of a tower of discrete rings form a closed subset of the product of
the stages. -/
theorem isClosed_ringTowerLimit (τ : ∀ n, A (n + 1) →+* A n) :
    IsClosed (ringTowerLimit τ : Set (∀ n, A n)) := by
  have : (ringTowerLimit τ : Set (∀ n, A n)) = ⋂ n, {x | τ n (x (n + 1)) = x n} := by
    ext x
    simp
  rw [this]
  exact isClosed_iInter fun n ↦ isClosed_eq
    (continuous_of_discreteTopology.comp (continuous_apply _)) (continuous_apply _)

namespace IsRingTowerLimit

variable {τ : ∀ n, A (n + 1) →+* A n} {R : Type*} [Ring R] [TopologicalSpace R]
  {π : ∀ n, R →+* A n} (h : IsRingTowerLimit τ π) (hπ : IsInducing fun r n ↦ π n r)
include h hπ

/-- For the inverse-limit topology of discrete stages, the kernels of the projections form a basis
of neighbourhoods of zero. -/
theorem hasBasis_nhds_zero : (𝓝 (0 : R)).HasBasis (fun _ ↦ True) fun n ↦ {r | π n r = 0} := by
  have hnhds : 𝓝 (0 : R) = ⨅ n, 𝓟 {r | π n r = 0} := by
    simp_rw [hπ.nhds_eq_comap, nhds_pi, Filter.pi, comap_iInf, comap_comap, map_zero,
      nhds_discrete, ← principal_singleton, comap_principal]
    simp only [Set.preimage, Function.comp_apply, Function.eval, Set.mem_singleton_iff]
  rw [hnhds]
  exact hasBasis_iInf_principal (Antitone.directed_ge fun _ _ hnm _ hr ↦ h.π_eq_zero_of_le hnm hr)

/-- For the inverse-limit topology of discrete stages, an additive map to a discrete group is
continuous exactly when it kills the kernel of some projection. -/
theorem continuous_iff_exists_π_eq_zero {G F : Type*} [AddGroup G] [TopologicalSpace G]
    [DiscreteTopology G] [FunLike F R G] [AddMonoidHomClass F R G] (χ : F) :
    Continuous χ ↔ ∃ n, ∀ r, π n r = 0 → χ r = 0 := by
  have : IsTopologicalAddGroup R :=
    IsInducing.isTopologicalAddGroup (RingHom.pi π) hπ
  refine ⟨fun hχ ↦ ?_, fun ⟨n, hn⟩ ↦ continuous_of_continuousAt_zero χ ?_⟩
  · have : (χ : R → G) ⁻¹' {0} ∈ 𝓝 0 := hχ.continuousAt.preimage_mem_nhds (by simp)
    obtain ⟨n, -, hn⟩ := (h.hasBasis_nhds_zero hπ).mem_iff.1 this
    exact ⟨n, fun r hr ↦ hn hr⟩
  · rw [ContinuousAt, map_zero, nhds_discrete G, tendsto_pure]
    exact (h.hasBasis_nhds_zero hπ).eventually_iff.2 ⟨n, trivial, fun r hr ↦ hn r hr⟩

end IsRingTowerLimit

end DiscreteTopology

/-- The limit of a tower of rings with discrete uniform stages is complete for the uniform structure
induced by `r ↦ (π n r)_n` into the product of the stages. -/
theorem IsRingTowerLimit.completeSpace [∀ n, UniformSpace (A n)] [∀ n, DiscreteUniformity (A n)]
    {τ : ∀ n, A (n + 1) →+* A n} {R : Type*} [Ring R] [UniformSpace R] {π : ∀ n, R →+* A n}
    (h : IsRingTowerLimit τ π) (hπ : IsUniformInducing fun r n ↦ π n r) : CompleteSpace R := by
  have hrange : Set.range (fun r n ↦ π n r) = (ringTowerLimit τ : Set (∀ n, A n)) := by
    ext x
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨r, rfl⟩
      exact mem_ringTowerLimit.2 fun n ↦ h.τ_π n r
    · obtain ⟨r, hr, -⟩ := h.existsUnique x (mem_ringTowerLimit.1 hx)
      exact ⟨r, funext hr⟩
  rw [completeSpace_iff_isComplete_range hπ, hrange]
  exact (isClosed_ringTowerLimit τ).isComplete

end TauCeti
