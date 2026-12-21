/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.Equicontinuity
public import TauCeti.Topology.Sets.OuterInnerLimit

/-!
# Graphical convergence of equicontinuous maps

For an equicontinuous family, the fibres of the inner and outer limits of the graphs
record pointwise limits and cluster points respectively. In a Hausdorff uniform space
this identifies graphical convergence with pointwise convergence. In particular this
applies to nonexpansive maps, such as the resolvents in the graphical characterization
of epi-convergence (Rockafellar and Wets, *Variational Analysis*, Theorem 12.35).
-/

public section

open Filter Set Topology

namespace TauCeti

variable {ι X Y : Type*} [TopologicalSpace X] [UniformSpace Y] {l : Filter ι}
  {F : ι → X → Y} {x : X} {y : Y}

/-- A graph meeting a sufficiently small neighbourhood of a pair forces the value at
the first coordinate into a prescribed neighbourhood of the second, uniformly in the family. -/
theorem _root_.EquicontinuousAt.exists_nhds_graphOn_inter (hF : EquicontinuousAt F x) {U : Set Y}
    (hU : U ∈ 𝓝 y) :
    ∃ W ∈ 𝓝 (x, y), ∀ i, (univ.graphOn (F i) ∩ W).Nonempty → F i x ∈ U := by
  obtain ⟨V, hV, t, ht, hsub⟩ := exists_mem_nhds_ball_subset_of_mem_nhds hU
  refine ⟨_, prod_mem_nhds (hF t ht) hV, ?_⟩
  rintro i ⟨⟨a, b⟩, hg, ha, hb⟩
  have he : F i a = b := (mem_graphOn.mp hg).2
  subst b
  exact hsub _ hb (ha i)

/-- At a point of equicontinuity the inner limit of the graphs records pointwise limits. -/
theorem mem_innerLimit_graphOn_iff (hF : EquicontinuousAt F x) :
    (x, y) ∈ innerLimit l (fun i ↦ univ.graphOn (F i)) ↔
      Tendsto (fun i ↦ F i x) l (𝓝 y) := by
  rw [mem_innerLimit_iff, tendsto_iff_forall_eventually_mem]
  constructor
  · intro h U hU
    obtain ⟨W, hW, hw⟩ := hF.exists_nhds_graphOn_inter hU
    exact (h W hW).mono hw
  · intro h W hW
    exact (h _ ((Continuous.prodMk_right x).continuousAt.preimage_mem_nhds (x := y) hW)).mono
      fun i hi ↦ ⟨(x, F i x), by simp, hi⟩

/-- At a point of equicontinuity the outer limit of the graphs records pointwise cluster
points. -/
theorem mem_outerLimit_graphOn_iff (hF : EquicontinuousAt F x) :
    (x, y) ∈ outerLimit l (fun i ↦ univ.graphOn (F i)) ↔
      MapClusterPt y l (fun i ↦ F i x) := by
  rw [mem_outerLimit_iff, mapClusterPt_iff_frequently]
  constructor
  · intro h U hU
    obtain ⟨W, hW, hw⟩ := hF.exists_nhds_graphOn_inter hU
    exact (h W hW).mono hw
  · intro h W hW
    exact (h _ ((Continuous.prodMk_right x).continuousAt.preimage_mem_nhds (x := y) hW)).mono
      fun i hi ↦ ⟨(x, F i x), by simp, hi⟩

/-- Graphical convergence of an equicontinuous family to a function with Hausdorff
codomain is equivalent to pointwise convergence. -/
theorem isKuratowskiLimit_graphOn_iff_tendsto [T2Space Y] (hF : Equicontinuous F) {f : X → Y} :
    IsKuratowskiLimit l (fun i ↦ univ.graphOn (F i)) (univ.graphOn f) ↔
      ∀ x, Tendsto (fun i ↦ F i x) l (𝓝 (f x)) := by
  rw [isKuratowskiLimit_iff_outerLimit_subset_and_subset_innerLimit]
  refine ⟨fun h x ↦ (mem_innerLimit_graphOn_iff (hF x)).mp (h.2 (by simp)), fun h ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨x, y⟩ hy
    have hc := (mem_outerLimit_graphOn_iff (hF x)).mp hy
    exact mem_graphOn.mpr ⟨mem_univ _, (eq_of_nhds_neBot (hc.clusterPt.mono (h x)).neBot).symm⟩
  · rintro ⟨x, y⟩ hy
    have he : f x = y := (mem_graphOn.mp hy).2
    exact (mem_innerLimit_graphOn_iff (hF x)).mpr (he ▸ h x)

end TauCeti
