/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Sequences

/-!
# Sequentially compact sets with a coarser metrizable topology

In a general topological space, even a first countable one, a sequentially compact set need not be
compact. It is compact when some continuous map into a metrizable space is injective on it
(`IsSeqCompact.isCompact_of_injOn`). The typical case is a space of functionals or measures on
which countably many continuous real functions separate the points.
-/

public section

open Filter Set Topology TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- On a sequentially compact set `s` on which a continuous map `f` into a first countable Hausdorff
space is injective, the topology is the one induced by `f`: points of `s` whose images are close to
`f a` are close to `a`. -/
theorem IsSeqCompact.comap_nhds_inf_principal_le [T2Space Y] [FirstCountableTopology Y] {f : X → Y}
    {s : Set X} (hs : IsSeqCompact s) (hf : Continuous f) (hinj : InjOn f s) {a : X} (ha : a ∈ s) :
    comap f (𝓝 (f a)) ⊓ 𝓟 s ≤ 𝓝 a := by
  refine tendsto_id'.1 (tendsto_of_seq_tendsto fun u hu ↦ tendsto_of_subseq_tendsto fun n hn ↦ ?_)
  obtain ⟨hu₁, hu₂⟩ := tendsto_inf.1 (hu.comp hn)
  obtain ⟨b, hb, φ, hφ, hlim⟩ := hs.subseq_of_frequently_in (tendsto_principal.1 hu₂).frequently
  have hab : b = a := hinj hb ha <| tendsto_nhds_unique ((hf.tendsto b).comp hlim)
    ((tendsto_comap_iff.1 hu₁).comp hφ.tendsto_atTop)
  exact ⟨φ, hab ▸ hlim⟩

/-- A sequentially compact set is compact if some continuous map into a metrizable space is
injective on it. -/
theorem IsSeqCompact.isCompact_of_injOn [MetrizableSpace Y] {f : X → Y} {s : Set X}
    (hs : IsSeqCompact s) (hf : Continuous f) (hinj : InjOn f s) : IsCompact s := by
  let := pseudoMetrizableSpaceUniformity Y
  have := pseudoMetrizableSpaceUniformity_countably_generated Y
  refine isCompact_iff_ultrafilter_le_nhds.2 fun U hU ↦ ?_
  obtain ⟨_, ⟨a, ha, rfl⟩, hUa⟩ := isCompact_iff_ultrafilter_le_nhds.1
    (hs.image hf.seqContinuous).isCompact (U.map f) (by
      rw [Ultrafilter.coe_map, ← map_principal]
      exact map_mono hU)
  exact ⟨a, ha, (le_inf (map_le_iff_le_comap.1 hUa) hU).trans
    (hs.comap_nhds_inf_principal_le hf hinj ha)⟩
