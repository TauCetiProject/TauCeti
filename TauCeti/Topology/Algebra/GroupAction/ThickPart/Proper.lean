/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.ThickPart
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Proper maps from compact thick parts

A nonidentity element that fixes a point also fixes its image under an
equivariant map. If each target point has a neighborhood that avoids a
thin part, its preimage lies in the corresponding thick part. Compactness
of those thick parts then implies properness.

For the closed orbit step in measure classification, the source is a
subgroup modulo a stabilizer and the map sends each coset to an orbit point.
-/

public section

open Filter Set MulAction
open scoped Topology

/-- A continuous equivariant map to a Hausdorff space is proper if each target
point locally avoids a thin part whose complement in the source is compact. -/
theorem Continuous.isProperMap_of_isCompact_compl_thinPart
    {G X Y : Type*} [One G] [SMul G X] [SMul G Y] [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f)
    (he : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (h : ∀ y : Y, ∃ U : Set G, IsCompact (thinPart X U)ᶜ ∧
      ∀ᶠ z in 𝓝 y, z ∉ thinPart Y U) : IsProperMap f := by
  refine isProperMap_iff_ultrafilter_of_t2.mpr ⟨hf, ?_⟩
  intro l y hy
  obtain ⟨U, hU, havoid⟩ := h y
  have hmem : (thinPart X U)ᶜ ∈ l := by
    filter_upwards [hy.eventually havoid] with x hx
    apply mem_compl_thinPart_iff.mpr
    intro g hg hfix
    exact mem_compl_thinPart_iff.mp hx g hg ((he g x).symm.trans (congrArg f hfix))
  obtain ⟨x, -, hx⟩ := isCompact_iff_ultrafilter_le_nhds'.mp hU l hmem
  exact ⟨x, hx⟩
