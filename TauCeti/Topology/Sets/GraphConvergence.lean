/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sets.OuterInnerLimit
public import TauCeti.Topology.UniformSpace.Equicontinuity

/-!
# Graphical convergence of equicontinuous maps

For an equicontinuous family, the fibres of the inner and outer limits of the graphs
record pointwise limits and cluster points respectively. In a Hausdorff uniform space
this identifies graphical convergence with pointwise convergence. In particular this
applies to nonexpansive maps, such as the resolvents in the graphical characterization
of epi-convergence (Rockafellar and Wets, *Variational Analysis*, Theorem 12.35).
-/

public section

open Filter Set Topology TauCeti

variable {ι X Y : Type*} [TopologicalSpace X] [UniformSpace Y] {l : Filter ι}
  {F : ι → X → Y} {x : X} {y : Y}

/-- At a point of equicontinuity the inner limit of the graphs records pointwise limits. -/
theorem EquicontinuousAt.mem_innerLimit_graphOn_iff (hF : EquicontinuousAt F x) :
    (x, y) ∈ innerLimit l (fun i ↦ univ.graphOn (F i)) ↔
      Tendsto (fun i ↦ F i x) l (𝓝 y) := by
  constructor
  · rw [mem_innerLimit_iff, tendsto_iff_forall_eventually_mem]
    intro h U hU
    obtain ⟨W, hW, hw⟩ := hF.exists_nhds_graphOn_inter hU
    exact (h W hW).mono hw
  · exact fun h ↦ mem_innerLimit_of_tendsto (u := fun i ↦ (x, F i x))
      (.of_forall fun i ↦ by simp) (tendsto_const_nhds.prodMk_nhds h)

/-- At a point of equicontinuity the outer limit of the graphs records pointwise cluster
points. -/
theorem EquicontinuousAt.mem_outerLimit_graphOn_iff (hF : EquicontinuousAt F x) :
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
theorem Equicontinuous.isKuratowskiLimit_graphOn_iff_tendsto [T2Space Y]
    (hF : Equicontinuous F) {f : X → Y} :
    IsKuratowskiLimit l (fun i ↦ univ.graphOn (F i)) (univ.graphOn f) ↔
      ∀ x, Tendsto (fun i ↦ F i x) l (𝓝 (f x)) := by
  rw [isKuratowskiLimit_iff_outerLimit_subset_and_subset_innerLimit]
  refine ⟨fun h x ↦ (hF x).mem_innerLimit_graphOn_iff.mp (h.2 (by simp)), fun h ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨x, y⟩ hy
    have hc := (hF x).mem_outerLimit_graphOn_iff.mp hy
    exact mem_graphOn.mpr ⟨mem_univ _, (eq_of_nhds_neBot (hc.clusterPt.mono (h x)).neBot).symm⟩
  · rintro ⟨x, y⟩ hy
    have he : f x = y := (mem_graphOn.mp hy).2
    exact (hF x).mem_innerLimit_graphOn_iff.mpr (he ▸ h x)
