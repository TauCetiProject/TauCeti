/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Families converging on a compact set eventually map it into a compact set

Let `g i : Z → A` be a family of maps into a weakly locally compact space that converges jointly
along a filter `l` at every point of a compact set `K ⊆ Z`. Then there is one compact set `B ⊆ A`
into which `g i` maps `K` for all `i` eventually along `l`
(`IsCompact.exists_isCompact_eventually_mapsTo`). For instance, the loops `u(s, ·)` of a cylinder
`u : ℝ × ℝ → M` that converge locally uniformly as `s → ±∞` lie in a compact set for `|s|` large.
For a single point and a locally compact target, see
`Filter.Tendsto.exists_isCompact_eventually_mapsTo`.
-/

public section

open Filter Set Topology

variable {κ Z A : Type*} [TopologicalSpace Z] [TopologicalSpace A] {l : Filter κ}

/-- If `g i : Z → A` converges jointly to `a z` at every point `z` of the compact set `K`, along
the filter `l`, and `A` is weakly locally compact, then there is a compact set `B` into which `g i`
maps `K` for all `i` eventually along `l`. -/
theorem IsCompact.exists_isCompact_eventually_mapsTo [WeaklyLocallyCompactSpace A] {K : Set Z}
    (hK : IsCompact K) {g : κ → Z → A} {a : Z → A}
    (hg : ∀ z ∈ K, Tendsto (fun x : κ × Z ↦ g x.1 x.2) (l ×ˢ 𝓝 z) (𝓝 (a z))) :
    ∃ B, IsCompact B ∧ ∀ᶠ i in l, MapsTo (g i) K B := by
  choose B hB hBa using fun z ↦ exists_compact_mem_nhds (a z)
  -- Near each `z ∈ K` and along `l`, the maps have values in a compact neighbourhood of `a z`.
  choose O hO V hV hOV using fun z (hz : z ∈ K) ↦ mem_prod_iff.1 (hg z hz (hBa z))
  obtain ⟨F, hF⟩ := hK.elim_nhds_subcover' V hV
  refine ⟨⋃ z ∈ F, B z, F.isCompact_biUnion fun z _ ↦ hB z, ?_⟩
  filter_upwards [(biInter_finset_mem F).2 fun z _ ↦ hO z z.property] with i hi w hw
  obtain ⟨z, hzF, hwV⟩ := mem_iUnion₂.1 (hF hw)
  exact mem_iUnion₂.2 ⟨z, hzF, hOV z z.property (mk_mem_prod (mem_iInter₂.1 hi z hzF) hwV)⟩
