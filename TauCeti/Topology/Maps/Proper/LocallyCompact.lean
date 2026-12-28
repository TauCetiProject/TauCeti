/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.Compact

/-!
# Proper maps: behaviour at infinity, locally compact domains and compact sublevel sets

The preimage of a compact neighbourhood under a proper map is a compact neighbourhood, so weak local
compactness passes from the codomain of a proper map to its domain. When the codomain is a preorder
whose closed intervals are compact, such as `ℝ`, a proper map which is bounded below has compact
sublevel sets. A proper map tends to infinity at infinity.

## Main results

* `IsProperMap.weaklyLocallyCompactSpace`: the domain of a proper map to a weakly locally compact
  space is weakly locally compact.
* `IsProperMap.isCompact_preimage_Iic`: the sublevel sets of a proper map which is bounded below are
  compact.
* `IsProperMap.tendsto_cocompact`: a proper map tends to `cocompact` along `cocompact`.
-/

public section

open Filter Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- The domain of a proper map to a weakly locally compact space is weakly locally compact: the
preimage of a compact neighbourhood of `f x` is a compact neighbourhood of `x`. If the domain is
moreover R₁, for instance Hausdorff, it is therefore locally compact. -/
theorem IsProperMap.weaklyLocallyCompactSpace [WeaklyLocallyCompactSpace Y] (hf : IsProperMap f) :
    WeaklyLocallyCompactSpace X := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds (f x)
  exact ⟨f ⁻¹' K, hf.isCompact_preimage hK, hf.continuous.continuousAt.preimage_mem_nhds hKx⟩

/-- The sublevel sets of a proper map which is bounded below, into a preorder whose closed intervals
are compact, are compact: for a lower bound `b` of the map, `{f ≤ c}` is the preimage of the
interval `[b, c]`. -/
theorem IsProperMap.isCompact_preimage_Iic [Preorder Y] [CompactIccSpace Y] (hf : IsProperMap f)
    (hbdd : BddBelow (range f)) (c : Y) : IsCompact (f ⁻¹' Iic c) := by
  obtain ⟨b, hb⟩ := hbdd
  have hIcc : f ⁻¹' Iic c = f ⁻¹' Icc b c :=
    ext fun x ↦ (and_iff_right (hb (mem_range_self x))).symm
  exact hIcc ▸ hf.isCompact_preimage isCompact_Icc

/-- A proper map leaves every compact set outside a compact set. No separation or local compactness
is needed for this half of Mathlib's `isProperMap_iff_tendsto_cocompact`. -/
theorem IsProperMap.tendsto_cocompact (hf : IsProperMap f) :
    Tendsto f (cocompact X) (cocompact Y) :=
  hasBasis_cocompact.tendsto_right_iff.2 fun _ hK ↦ (hf.isCompact_preimage hK).compl_mem_cocompact
