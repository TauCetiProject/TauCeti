/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.Equicontinuity

/-!
# Pointwise Cauchy families that are equicontinuous

If a family of maps is equicontinuous at `x` and is Cauchy along a filter at every point of a set
whose closure contains `x`, then it is Cauchy along that filter at `x`
(`EquicontinuousAt.cauchy_map_of_mem_closure`). Mathlib's `EquicontinuousAt.tendsto_of_mem_closure`
is the corresponding statement for convergence to a given limit function.
-/

public section

open Filter Topology Uniformity

/-- A family that is equicontinuous at `x` and is Cauchy along `l` at every point of a set `s` with
`x ∈ closure s` is Cauchy along `l` at `x`. -/
theorem EquicontinuousAt.cauchy_map_of_mem_closure {ι X α : Type*} [TopologicalSpace X]
    [UniformSpace α] {l : Filter ι} {F : ι → X → α} {s : Set X} {x : X}
    (hF : EquicontinuousAt F x) (hs : ∀ y ∈ s, Cauchy (map (F · y) l)) (hx : x ∈ closure s) :
    Cauchy (map (F · x) l) := by
  obtain ⟨y, hy⟩ := closure_nonempty_iff.mp ⟨x, hx⟩
  have : l.NeBot := map_neBot_iff _ |>.mp (hs y hy).1
  refine ⟨inferInstance, fun U hU => ?_⟩
  obtain ⟨V, hV, _, hVU⟩ := comp_comp_symm_mem_uniformity_sets hU
  obtain ⟨z, hz, hzs⟩ := mem_closure_iff_nhds.mp hx _ (hF V hV)
  have h := (hs z hzs).2 hV
  rw [prod_map_map_eq, mem_map] at h ⊢
  filter_upwards [h] with p hp
  exact hVU ⟨_, ⟨_, hz p.1, hp⟩, SetRel.symm V (hz p.2)⟩
