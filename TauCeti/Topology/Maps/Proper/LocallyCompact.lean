/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.Compact

/-!
# Proper maps: local compactness and compact sublevel sets

The preimage of a compact neighbourhood under a proper map is a compact neighbourhood, so weak local
compactness passes from the codomain of a proper map to its domain. It passes from the domain to the
codomain when the map is also surjective, since a compact neighbourhood of a fibre then maps onto a
compact neighbourhood of the point below it. When the codomain is a preorder
whose closed intervals are compact, such as `ℝ`, a proper map which is bounded below has compact
sublevel sets.

## Main results

* `IsProperMap.weaklyLocallyCompactSpace`: the domain of a proper map to a weakly locally compact
  space is weakly locally compact.
* `IsProperMap.weaklyLocallyCompactSpace_of_surjective`: the codomain of a proper surjection from a
  weakly locally compact space is weakly locally compact.
* `IsProperMap.isCompact_preimage_Iic`: the sublevel sets of a proper map which is bounded below are
  compact.
-/

public section

open Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- The domain of a proper map to a weakly locally compact space is weakly locally compact: the
preimage of a compact neighbourhood of `f x` is a compact neighbourhood of `x`. If the domain is
moreover R₁, for instance Hausdorff, it is therefore locally compact. -/
theorem IsProperMap.weaklyLocallyCompactSpace [WeaklyLocallyCompactSpace Y] (hf : IsProperMap f) :
    WeaklyLocallyCompactSpace X := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds (f x)
  exact ⟨f ⁻¹' K, hf.isCompact_preimage hK, hf.continuous.continuousAt.preimage_mem_nhds hKx⟩

/-- The codomain of a proper surjection from a weakly locally compact space is weakly locally
compact: the image of a compact neighbourhood of the fibre over `y` is a compact neighbourhood of
`y`. -/
theorem IsProperMap.weaklyLocallyCompactSpace_of_surjective [WeaklyLocallyCompactSpace X]
    (hf : IsProperMap f) (hsurj : Function.Surjective f) : WeaklyLocallyCompactSpace Y := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨K, hK, hyK⟩ :=
    exists_compact_superset (hf.isCompact_preimage (isCompact_singleton (x := y)))
  refine ⟨f '' K, hK.image hf.continuous, ?_⟩
  filter_upwards [hf.isClosedMap.eventually_nhds_fiber y fun x hx ↦
    mem_interior_iff_mem_nhds.mp (hyK hx)] with z hz
  obtain ⟨x, rfl⟩ := hsurj z
  exact mem_image_of_mem f (hz x rfl)

/-- The sublevel sets of a proper map which is bounded below, into a preorder whose closed intervals
are compact, are compact: for a lower bound `b` of the map, `{f ≤ c}` is the preimage of the
interval `[b, c]`. -/
theorem IsProperMap.isCompact_preimage_Iic [Preorder Y] [CompactIccSpace Y] (hf : IsProperMap f)
    (hbdd : BddBelow (range f)) (c : Y) : IsCompact (f ⁻¹' Iic c) := by
  obtain ⟨b, hb⟩ := hbdd
  have hIcc : f ⁻¹' Iic c = f ⁻¹' Icc b c :=
    ext fun x ↦ (and_iff_right (hb (mem_range_self x))).symm
  exact hIcc ▸ hf.isCompact_preimage isCompact_Icc
