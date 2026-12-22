/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Maps which are Lipschitz near the points of a compact set

Mathlib's `LocallyLipschitzOn.exists_lipschitzOnWith_of_compact` makes a locally Lipschitz map
Lipschitz on a compact set. In a locally compact space, a map which is Lipschitz near every point
of a compact set is Lipschitz on a neighbourhood of the set, with a single constant.
-/

public section

open Set
open scoped NNReal Topology

/-- In a locally compact space, a map which is Lipschitz on a neighbourhood of each point of a
compact set `s` is Lipschitz on a neighbourhood of `s`. -/
theorem IsCompact.exists_mem_nhdsSet_lipschitzOnWith {X Y : Type*} [PseudoMetricSpace X]
    [LocallyCompactSpace X] [PseudoMetricSpace Y] {f : X → Y} {s : Set X} (hs : IsCompact s)
    (hf : ∀ x ∈ s, ∃ K : ℝ≥0, ∃ V ∈ 𝓝 x, LipschitzOnWith K f V) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝ˢ s, LipschitzOnWith K f U := by
  let W : Set X := {x | ∃ K : ℝ≥0, ∃ V ∈ 𝓝 x, LipschitzOnWith K f V}
  have hW : IsOpen W := isOpen_iff_mem_nhds.2 fun x ⟨K, V, hV, hK⟩ ↦
    (eventually_mem_nhds_iff.2 hV).mono fun _ hy ↦ ⟨K, V, hy, hK⟩
  obtain ⟨L, hL, hsL, hLW⟩ := exists_compact_between hs hW hf
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hL (f := f) fun x hx ↦
    let ⟨K, V, hV, hK⟩ := hLW hx
    ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hK⟩
  exact ⟨K, L, subset_interior_iff_mem_nhdsSet.1 hsL, hK⟩
