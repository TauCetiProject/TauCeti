/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Bundle
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.EMetricSpace.Paracompact
import TauCeti.Topology.ContinuousOn.Extension
import TauCeti.Topology.Metrizable.WeightedCoordinates

/-!
# Metrizability of Milnor's universal bundle

For a metrizable topological group, both the strong-coordinate join and its orbit space
are metrizable and hence paracompact. Thus results requiring paracompact bases apply to
the universal bundle itself. On the join the coordinates are the labels. On the quotient
they are the normalized local sections, which recover the base point under projection.
-/

public section

open TopologicalSpace

namespace TauCeti

namespace MilnorTotalSpace

variable (G : Type*) [TopologicalSpace G] [MetrizableSpace G]

/-- The strong-coordinate join of a metrizable label space is metrizable. -/
instance instMetrizableSpace : MetrizableSpace (MilnorTotalSpace G) :=
  metrizableSpace_of_weightedCoordinates weight label weight_nonneg continuous_weight
    (fun i ↦ (continuousOn_label i).mono fun _ ↦ mem_coordSet_iff.mpr)
    fun _ hw hl ↦ continuous_iff.mpr ⟨hw, hl⟩

/-- The strong-coordinate join of a metrizable label space is paracompact. -/
instance instParacompactSpace : ParacompactSpace (MilnorTotalSpace G) :=
  letI := metrizableSpaceMetric (MilnorTotalSpace G)
  inferInstance

end MilnorTotalSpace

open MilnorClassifyingSpace

/-- A map into the Milnor classifying space is continuous if its base weights are continuous
and its lifts through extensions of the local sections are continuous wherever the corresponding
weight is positive. -/
theorem MilnorClassifyingSpace.continuous_of_baseWeight_localSection
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Z : Type*} [TopologicalSpace Z] {s : ℕ → MilnorClassifyingSpace G → MilnorTotalSpace G}
    (he : ∀ i (b : baseCoordSet G i), s i b.val = localSection G i b)
    (f : Z → MilnorClassifyingSpace G) (hw : ∀ i, Continuous fun z ↦ baseWeight G i (f z))
    (hl : ∀ i, ContinuousOn (fun z ↦ s i (f z)) {z | 0 < baseWeight G i (f z)}) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  obtain ⟨i, hi⟩ := exists_mem_baseCoordSet (f z)
  have ho : IsOpen {y | 0 < baseWeight G i (f y)} := isOpen_lt continuous_const (hw i)
  refine ContinuousOn.continuousAt ?_ (ho.mem_nhds (mem_baseCoordSet_iff.mp hi))
  refine ((continuous_milnorClassifyingSpaceProj G).comp_continuousOn (hl i)).congr fun y hy ↦ ?_
  let b : baseCoordSet G i := ⟨f y, mem_baseCoordSet_iff.mpr hy⟩
  exact ((congrArg (milnorClassifyingSpaceProj G) (he i b)).trans (proj_localSection i b)).symm

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MetrizableSpace G]

/-- The Milnor classifying space of a metrizable topological group is metrizable. -/
instance instMetrizableSpaceMilnorClassifyingSpace :
    MetrizableSpace (MilnorClassifyingSpace G) := by
  choose s hs he using fun i ↦ (localSection G i).continuous.exists_continuousOn_eq
  exact metrizableSpace_of_weightedCoordinates (fun i ↦ baseWeight G i) s
    baseWeight_nonneg (fun i ↦ (baseWeight G i).continuous)
    (fun i ↦ (hs i).mono fun _ ↦ mem_baseCoordSet_iff.mpr)
    (continuous_of_baseWeight_localSection he)

/-- The universal Milnor bundle has paracompact base for every metrizable topological group. -/
instance instParacompactSpaceMilnorClassifyingSpace : ParacompactSpace (MilnorClassifyingSpace G) :=
  letI := metrizableSpaceMetric (MilnorClassifyingSpace G)
  inferInstance

end TauCeti
