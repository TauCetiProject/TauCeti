/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.UnitInterval
import TauCeti.Topology.UnitInterval.NNReal

/-!
# Restricting paths on the half-line to a compact interval

For a path `ω : C(ℝ≥0, E)` and `c : ℝ≥0`, `ContinuousMap.restrictUnit c ω : C(unitInterval, E)` is
the path `t ↦ ω (c * t)`: the restriction of `ω` to `[0, c]`, with time rescaled to `[0, 1]`.
Every compact subset of `ℝ≥0` lies in some `[0, c]`, so these restrictions determine the
compact-open topology on `C(ℝ≥0, E)`.

## Main definitions

* `ContinuousMap.restrictUnit`: the path `t ↦ ω (c * t)` on `[0, 1]`.

## Main results

* `ContinuousMap.continuous_restrictUnit`: `restrictUnit c` is continuous for the compact-open
  topologies.
* `ContinuousMap.mem_nhds_iff_exists_restrictUnit`: a set of paths is a neighbourhood of `ω` exactly
  when, for some `c ≠ 0`, it contains the preimage under `restrictUnit c` of a neighbourhood of
  `restrictUnit c ω`.
-/

public section

open Filter Set unitInterval
open scoped NNReal Topology

namespace ContinuousMap

variable {E : Type*} [TopologicalSpace E]

/-- The path `t ↦ ω (c * t)` on `[0, 1]`: the restriction of `ω` to `[0, c]`, with time
rescaled. -/
def restrictUnit (c : ℝ≥0) (ω : C(ℝ≥0, E)) : C(I, E) :=
  ω.comp ⟨fun t ↦ c * toNNReal t, by fun_prop⟩

@[simp]
theorem restrictUnit_apply (c : ℝ≥0) (ω : C(ℝ≥0, E)) (t : I) :
    restrictUnit c ω t = ω (c * toNNReal t) := (rfl)

/-- Restricting paths to `[0, c]` is continuous for the compact-open topologies. -/
@[fun_prop]
theorem continuous_restrictUnit (c : ℝ≥0) : Continuous (restrictUnit (E := E) c) :=
  continuous_precomp _

/-- A set of paths is a neighbourhood of `ω` in `C(ℝ≥0, E)` if and only if, for some `c ≠ 0`, it
contains all paths whose restriction to `[0, c]` lies in some neighbourhood of the restriction of
`ω`. -/
theorem mem_nhds_iff_exists_restrictUnit {ω : C(ℝ≥0, E)} {U : Set C(ℝ≥0, E)} :
    U ∈ 𝓝 ω ↔ ∃ c : ℝ≥0, c ≠ 0 ∧ ∃ V ∈ 𝓝 (restrictUnit c ω), restrictUnit c ⁻¹' V ⊆ U := by
  refine ⟨fun hU ↦ ?_, fun ⟨c, _, V, hV, hVU⟩ ↦
    mem_of_superset ((continuous_restrictUnit c).continuousAt hV) hVU⟩
  obtain ⟨S, hS, hK, hSU⟩ := ContinuousMap.mem_nhds_iff.1 hU
  obtain ⟨b, hb⟩ := (hS.isCompact_biUnion fun p hp ↦ (hK p.1 p.2 hp).1).bddAbove
  obtain ⟨c, hbc, hc⟩ : ∃ c, b ≤ c ∧ 0 < c := ⟨b + 1, by simp, by positivity⟩
  have hd : Continuous fun t : I ↦ c * toNNReal t := by fun_prop
  refine ⟨c, hc.ne', {x | ∀ p ∈ S, MapsTo x ((fun t : I ↦ c * toNNReal t) ⁻¹' p.1) p.2},
    (eventually_all_finite hS).2 fun p hp ↦ ?_, fun η hη ↦ hSU fun K O hp t ht ↦ ?_⟩
  · obtain ⟨hK, hO, hω⟩ := hK p.1 p.2 hp
    refine eventually_mapsTo (hK.isClosed.preimage hd).isCompact hO fun t ht ↦ ?_
    rw [restrictUnit_apply]
    exact hω ht
  · have htc : t ≤ c := (hb (mem_biUnion hp ht)).trans hbc
    obtain ⟨s, hs⟩ := mem_range_toNNReal.2 (div_le_one_of_le₀ htc zero_le)
    have hst : c * toNNReal s = t := by rw [hs, mul_div_cancel₀ t hc.ne']
    have hsK : s ∈ (fun t : I ↦ c * toNNReal t) ⁻¹' K := by rwa [mem_preimage, hst]
    have h := hη _ hp hsK
    rwa [restrictUnit_apply, hst] at h

end ContinuousMap
