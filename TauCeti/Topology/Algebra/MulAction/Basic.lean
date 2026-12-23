/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Continuous actions on individual orbits

A continuous action restricts to a continuous action on each orbit. For a σ-compact
subgroup with Baire orbit, the orbit map sends identity neighborhoods
to neighborhoods in the orbit.

A continuous action of a compact space fixing zero is uniformly continuous at zero in the
acted-on variable, so arbitrary multiples of a family tending to zero tend to zero
(`TauCeti.tendsto_smul_zero_of_compactSpace`).
-/

public section

namespace MulAction

instance continuousSMul_orbit {M X : Type*} [Monoid M] [TopologicalSpace M]
    [TopologicalSpace X] [MulAction M X] [ContinuousSMul M X] (x : X) :
    ContinuousSMul M (orbit M x) :=
  Topology.IsInducing.subtypeVal.continuousSMul (M := M) continuous_id
    fun {_ _} ↦ orbit.coe_smul

open Filter Set Topology

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {H : Subgroup G} [SigmaCompactSpace H] {x : X}

/-- Inside a Baire orbit, elements near the identity move the base point
over a neighborhood in the orbit. -/
theorem image_smul_mem_nhdsWithin_orbit [BaireSpace (orbit H x)]
    {V : Set G} (hv : V ∈ 𝓝 (1 : G)) :
    (fun g : G ↦ g • x) '' (V ∩ H) ∈ 𝓝[orbit H x] x := by
  let z : orbit H x := ⟨x, mem_orbit_self x⟩
  have hv' : (Subtype.val : H → G) ⁻¹' V ∈ 𝓝 (1 : H) :=
    continuous_subtypeVal.continuousAt hv
  have hi := (isOpenMap_smul_of_sigmaCompact (G := H) z).image_mem_nhds hv'
  rw [one_smul] at hi
  rw [nhdsWithin_eq_map_subtypeVal (mem_orbit_self x), Filter.mem_map]
  apply mem_of_superset hi
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g.val, ⟨hg, g.property⟩, rfl⟩

end MulAction

namespace TauCeti

open Filter Topology

/-- For a continuous scalar action of a compact space `R` fixing zero, multiplying a family tending
to zero by arbitrary scalars gives a family tending to zero: by compactness of `R`, `r • x` tends
to zero as `x` does, uniformly in `r`. Compare `IsLinearTopology.tendsto_smul_zero`, which instead
assumes a linear topology. -/
theorem tendsto_smul_zero_of_compactSpace {R E α : Type*} [TopologicalSpace R] [CompactSpace R]
    [Zero E] [TopologicalSpace E] [SMulZeroClass R E] [ContinuousSMul R E] {l : Filter α}
    (r : α → R) {f : α → E} (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun a ↦ r a • f a) l (𝓝 0) := by
  intro U hU
  have hunif : ∀ᶠ x in 𝓝 (0 : E), ∀ r ∈ Set.univ, (r : R) • x ∈ U :=
    isCompact_univ.eventually_forall_of_forall_eventually fun r _ ↦
      (continuous_snd.smul continuous_fst).tendsto' ((0 : E), r) 0 (smul_zero r) hU
  exact mem_map.2 <| (hf.eventually hunif).mono fun a ha ↦ ha (r a) trivial

end TauCeti
