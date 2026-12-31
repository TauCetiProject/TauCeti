/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Sets.Compacts
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Constructions.SumProd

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

open Filter Set Topology TopologicalSpace

variable {κ Z A : Type*} [TopologicalSpace Z] [TopologicalSpace A] {l : Filter κ}

/-- If `g i : Z → A` converges jointly to `a z` at every point `z` of the compact set `K`, along
the filter `l`, and `A` is weakly locally compact, then there is a compact set `B` into which `g i`
maps `K` for all `i` eventually along `l`. -/
theorem IsCompact.exists_isCompact_eventually_mapsTo [WeaklyLocallyCompactSpace A] {K : Set Z}
    (hK : IsCompact K) {g : κ → Z → A} {a : Z → A}
    (hg : ∀ z ∈ K, Tendsto (fun x : κ × Z ↦ g x.1 x.2) (l ×ˢ 𝓝 z) (𝓝 (a z))) :
    ∃ B, IsCompact B ∧ ∀ᶠ i in l, MapsTo (g i) K B := by
  -- The bound is an upper bound of the compact sets `{g i z}`, ordered by inclusion.
  obtain ⟨B, hB⟩ := hK.exists_eventually_forall_le_of_forall (l := l)
    (g := fun i z ↦ ({g i z} : Compacts A)) fun z hz ↦ by
      obtain ⟨B, hB, hBa⟩ := exists_compact_mem_nhds (a z)
      obtain ⟨O, hO, hzO, h⟩ := (hg z hz).exists_isOpen_eventually_mapsTo hBa
      exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hzO), ⟨B, hB⟩,
        h.mono fun i hi w hw ↦ Compacts.singleton_le_iff.2 (hi hw)⟩
  exact ⟨B, B.isCompact, hB.mono fun i hi z hz ↦ Compacts.singleton_le_iff.1 (hi z hz)⟩
