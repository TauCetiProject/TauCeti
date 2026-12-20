/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.SplitCoordinates.Contracting
import TauCeti.Dynamics.FixedPoints.FirstExit

/-!
# Contraction under the inverse automorphism at a limit of forward iterates

If the initial points tend to the identity, every limit of forward iterates has
zero coordinates at all scales of absolute value at most one. The inverse
automorphism therefore contracts that limit. In a locally compact group, if infinitely
many orbits leave each compact set, first exits give a nonidentity limit in any
prescribed neighborhood of one.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10.
-/

public section

open ContinuousMulEquiv (contractingSubgroup)
open Filter Set
open scoped Topology

namespace TauCeti.SplitCoordinates

variable {G E ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing E] [NormedAlgebra ℝ E] [Fintype ι] {D : G ≃ₜ* G} (C : SplitCoordinates D E ι)

include C in
/-- Suppose the group is locally compact and `g n` tends to one.
If infinitely many orbits leave each compact set, every neighborhood of one
contains a nonidentity limit of late iterates that the inverse contracts. -/
theorem exists_tendsto_iterate_mem_contractingSubgroup_symm [LocallyCompactSpace G]
    {g : ℕ → G} (hg : Tendsto g atTop (𝓝 1)) {U : Set G} (hu : U ∈ 𝓝 1)
    (h : ∀ K : Set G, IsCompact K → ∃ᶠ i in atTop, ∃ n : ℕ, D^[n] (g i) ∉ K) :
    ∃ (φ j : ℕ → ℕ) (w : G), StrictMono φ ∧ Tendsto j atTop atTop ∧
      w ∈ U ∧ w ≠ 1 ∧ w ∈ contractingSubgroup D.symm ∧
      Tendsto (fun n ↦ D^[j n] (g (φ n))) atTop (𝓝 w) := by
  have := C.isEmbedding_coord.firstCountableTopology
  obtain ⟨K, hk, h1, hku⟩ :=
    exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hu)
  have hfix : Function.IsFixedPt D 1 := map_one D
  obtain ⟨φ, j, w, hφ, hj, hw, hne, ht⟩ :=
    hfix.exists_subseq_tendsto_iterate_of_frequently_notMem D.continuous.continuousAt hg
      hk.isSeqCompact (mem_interior_iff_mem_nhds.mp h1) (h K hk)
  exact ⟨φ, j, w, hφ, hj, interior_subset (hku hw), hne,
    C.mem_contractingSubgroup_symm_of_tendsto_iterate (hg.comp hφ.tendsto_atTop) ht, ht⟩

end TauCeti.SplitCoordinates
