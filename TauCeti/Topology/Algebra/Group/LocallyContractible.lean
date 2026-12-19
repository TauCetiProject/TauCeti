/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Local contractibility of topological groups is checked at the identity

Left translations of a topological group are homeomorphisms carrying the neighbourhoods of the
identity onto those of any other point. So a topological group is strongly locally contractible
(`StronglyLocallyContractibleSpace`) as soon as every neighbourhood of the identity contains a
contractible neighbourhood of the identity
(`IsTopologicalGroup.stronglyLocallyContractibleSpace_of_nhds_one`), and likewise for additive
groups (`IsTopologicalAddGroup.stronglyLocallyContractibleSpace_of_nhds_zero`).
-/

public section

open Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A topological group in which every neighbourhood of the identity contains a contractible
neighbourhood of the identity is strongly locally contractible. -/
@[to_additive /-- An additive topological group in which every neighbourhood of zero contains a
contractible neighbourhood of zero is strongly locally contractible. -/]
theorem IsTopologicalGroup.stronglyLocallyContractibleSpace_of_nhds_one
    (h : ∀ N ∈ 𝓝 (1 : G), ∃ W ⊆ N, W ∈ 𝓝 1 ∧ ContractibleSpace W) :
    StronglyLocallyContractibleSpace G := by
  have hbasis : (𝓝 (1 : G)).HasBasis (fun W ↦ W ∈ 𝓝 1 ∧ ContractibleSpace W) id :=
    hasBasis_self.2 fun N hN ↦ (h N hN).elim fun W hW ↦ ⟨W, hW.2.1, hW.2.2, hW.1⟩
  refine .of_bases (p := fun _ W ↦ W ∈ 𝓝 (1 : G) ∧ ContractibleSpace W)
    (s := fun x W ↦ (x * ·) '' W) (fun x ↦ ?_) fun x W hW ↦ ?_
  · exact map_mul_left_nhds_one x ▸ hbasis.map (x * ·)
  · have := hW.2
    exact ((Homeomorph.mulLeft x).image W).contractibleSpace_iff.1 this
