/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Perfect
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Topology of individual orbits

A continuous action restricts to a continuous action on each orbit. For a σ-compact
group with Baire orbit, the orbit map sends identity neighborhoods
to neighborhoods in the orbit (`MulAction.smul_singleton_mem_nhdsWithin_orbit`,
`MulAction.smul_singleton_mem_nhds_of_isOpen_orbit` for an open orbit, and
`MulAction.image_smul_mem_nhdsWithin_orbit` for a subgroup).

If an orbit in a T1 space accumulates at `x`, infinitely many elements of the acting type move the
base point into any given neighbourhood of `x` (`AccPt.infinite_setOf_smul_mem`).

A continuous map `F (e, x)` which sends a compact set of points `x` into an open set for `e = 0`
does so for all multiples `c • e` of a small `e`, with `c` in a compact set of scalars
(`IsCompact.eventually_forall_smul_mem`).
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
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] {x : X}

open scoped Pointwise in
/-- **Inside a Baire orbit, small translates of a point form a neighborhood.** For a σ-compact
topological group `G` acting continuously on a Hausdorff space, if the orbit of `x` is a Baire
space then `U • {x}` is a neighborhood of `x` in the orbit for every neighborhood `U` of `1`. -/
theorem smul_singleton_mem_nhdsWithin_orbit [SigmaCompactSpace G] [BaireSpace (orbit G x)]
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) : U • ({x} : Set X) ∈ 𝓝[orbit G x] x := by
  have hi := smul_singleton_mem_nhds_of_sigmaCompact hU (⟨x, mem_orbit_self x⟩ : orbit G x)
  rw [smul_singleton] at hi ⊢
  rw [nhdsWithin_eq_map_subtypeVal (mem_orbit_self x), Filter.mem_map]
  apply mem_of_superset hi
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g, hg, rfl⟩

open scoped Pointwise in
/-- **Small translates of a point with open orbit form a neighbourhood.** For a σ-compact
topological group `G` acting continuously on a Hausdorff Baire space, for instance a locally
compact Hausdorff space, if the orbit of `x` is open then `U • {x}` is a neighbourhood of `x` for
every neighbourhood `U` of `1`. Without σ-compactness this fails: the real line with the discrete
topology acting on `ℝ` by translation has the open orbit `ℝ`, but `{0} • {x} = {x}` is not a
neighbourhood of `x`. -/
theorem smul_singleton_mem_nhds_of_isOpen_orbit [SigmaCompactSpace G] [BaireSpace X]
    (h : IsOpen (orbit G x)) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) : U • ({x} : Set X) ∈ 𝓝 x := by
  have : BaireSpace (orbit G x) := h.baireSpace
  simpa only [h.nhdsWithin_eq (mem_orbit_self x)] using
    smul_singleton_mem_nhdsWithin_orbit (x := x) hU

/-- Inside a Baire orbit of a σ-compact subgroup, elements of the subgroup near the identity move
the base point over a neighborhood in the orbit. -/
theorem image_smul_mem_nhdsWithin_orbit {H : Subgroup G} [SigmaCompactSpace H]
    [BaireSpace (orbit H x)] {V : Set G} (hv : V ∈ 𝓝 (1 : G)) :
    (fun g : G ↦ g • x) '' (V ∩ H) ∈ 𝓝[orbit H x] x := by
  have hv' : (Subtype.val : H → G) ⁻¹' V ∈ 𝓝 (1 : H) :=
    continuous_subtypeVal.continuousAt hv
  apply mem_of_superset (smul_singleton_mem_nhdsWithin_orbit hv')
  rw [smul_singleton]
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g.val, ⟨hg, g.property⟩, rfl⟩

end MulAction

open Filter Topology

/-- If the orbit of a point `y` of a T1 space accumulates at `x`, infinitely many scalars move `y`
into a given neighbourhood of `x`. -/
@[to_additive /-- If the additive orbit of a point `y` of a T1 space accumulates at `x`, infinitely
many elements of the acting type move `y` into a given neighbourhood of `x`. -/]
theorem AccPt.infinite_setOf_smul_mem {M X : Type*} [SMul M X] [TopologicalSpace X] [T1Space X]
    {x y : X} {V : Set X} (hy : AccPt x (𝓟 (MulAction.orbit M y))) (hV : V ∈ 𝓝 x) :
    {m : M | m • y ∈ V}.Infinite := by
  refine fun hfin ↦ (hfin.image (· • y)).not_infinite ?_
  refine (Set.Infinite.of_accPt (hy.nhds_inter hV)).mono ?_
  rintro z ⟨hzV, hz⟩
  obtain ⟨m, rfl⟩ := MulAction.mem_orbit_iff.1 hz
  exact ⟨m, hzV, rfl⟩

/-- **Small multiples keep a compact set in an open set.** If a continuous map `F` sends
`{0} × K` into an open set `U`, for a compact set `K`, then for all `e` close enough to `0` it sends
`(c • e, x)` into `U` for all `x ∈ K` and all scalars `c` in a given compact set `C`. -/
theorem IsCompact.eventually_forall_smul_mem {R E X Y : Type*} [TopologicalSpace R]
    [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y] [Zero E] [SMulZeroClass R E]
    [ContinuousSMul R E] {K : Set X} (hK : IsCompact K) {C : Set R} (hC : IsCompact C) {U : Set Y}
    (hU : IsOpen U) {F : E × X → Y} (hF : Continuous F) (hFK : ∀ x ∈ K, F (0, x) ∈ U) :
    ∀ᶠ e in 𝓝 (0 : E), ∀ c ∈ C, ∀ x ∈ K, F (c • e, x) ∈ U := by
  have h := (hC.prod hK).eventually_forall_of_forall_eventually (x₀ := (0 : E))
    (P := fun e q ↦ F (q.1 • e, q.2) ∈ U) fun q hq ↦
      (hF.comp (f := fun p : E × (R × X) ↦ (p.2.1 • p.1, p.2.2)) (by fun_prop)).continuousAt
        (hU.mem_nhds (by simpa using hFK q.2 hq.2))
  exact h.mono fun e he c hc x hx ↦ he (c, x) ⟨hc, hx⟩
