/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.ProperAction.Orbit

/-!
# Continuity of maps into a group acting properly

If a topological group `G` acts properly and faithfully on a locally compact Hausdorff space `X`,
its topology is the topology of pointwise convergence on `X`: a map `f` into `G` is continuous as
soon as `y ↦ f y • x` is continuous for every `x`. This gives the continuity of a homomorphism to
`G` which is only described by its action on `X`.

## Main results

* `ProperSMul.tendsto_nhds_iff_forall_tendsto_smul`: convergence in `G`.
* `ProperSMul.continuous_iff_forall_continuous_smul`: continuity of maps into `G`.
-/

public section

open Filter Topology

namespace ProperSMul

variable {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X] [TopologicalSpace X]
  [ProperSMul G X] [FaithfulSMul G X] [T2Space X] [WeaklyLocallyCompactSpace X]

/-- **Convergence in a group acting properly and faithfully is pointwise convergence** on the
space. -/
@[to_additive /-- **Convergence in an additive group acting properly and faithfully is pointwise
convergence** on the space. -/]
theorem tendsto_nhds_iff_forall_tendsto_smul {Y : Type*} {l : Filter Y} {f : Y → G} {g : G} :
    Tendsto f l (𝓝 g) ↔ ∀ x : X, Tendsto (fun y ↦ f y • x) l (𝓝 (g • x)) := by
  refine ⟨fun h x ↦ h.smul_const x, fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · -- A group acting faithfully on the empty space is trivial.
    have : Subsingleton G := ⟨fun a b ↦ FaithfulSMul.eq_of_smul_eq_smul (α := X) fun x ↦
      isEmptyElim x⟩
    exact tendsto_const_nhds.congr fun y ↦ Subsingleton.elim g (f y)
  -- The values of `f` lie eventually in a compact set, and `g` is their only limit point.
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds (g • x₀)
  refine ((isProperMap_smul_const x₀).isCompact_preimage hK).tendsto_nhds_of_unique_mapClusterPt
    ((h x₀).eventually hKx) fun g' _ hg' ↦ FaithfulSMul.eq_of_smul_eq_smul (α := X) fun x ↦ ?_
  obtain ⟨U, hU, hUg⟩ := mapClusterPt_iff_ultrafilter.1 hg'
  exact tendsto_nhds_unique (hUg.smul_const x) ((h x).mono_left hU)

/-- **A map into a group acting properly and faithfully is continuous exactly when its orbit maps
are**: `f` is continuous if and only if `y ↦ f y • x` is continuous for every point `x`. -/
@[to_additive /-- **A map into an additive group acting properly and faithfully is continuous
exactly when its orbit maps are**: `f` is continuous if and only if `y ↦ f y +ᵥ x` is continuous
for every point `x`. -/]
theorem continuous_iff_forall_continuous_smul {Y : Type*} [TopologicalSpace Y] {f : Y → G} :
    Continuous f ↔ ∀ x : X, Continuous fun y ↦ f y • x := by
  simp only [continuous_iff_continuousAt, ContinuousAt,
    tendsto_nhds_iff_forall_tendsto_smul (X := X)]
  exact forall_comm

end ProperSMul
