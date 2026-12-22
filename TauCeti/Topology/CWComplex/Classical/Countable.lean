/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# CW complexes with countably many cells are `k_ω`-spaces

The topology of a Hausdorff CW complex is coherent with its closed cells, which are compact. When
there are countably many cells, number them; the unions of the closed cells with number at most
`k` are compact, increase with `k`, cover the complex, and each closed cell lies in one of them. So
the complex carries the topology coherent with this increasing sequence of compact sets: it is a
`k_ω`-space (`TauCeti.exists_isCoherentWith_monotone_isCompact`). This is how Hatcher proves that
the product topology of two CW complexes with countably many cells is the CW topology of the
product cells.

## Main results

* `TauCeti.exists_isCoherentWith_monotone_isCompact`: a Hausdorff CW complex with countably many
  cells is the union of an increasing sequence of compact subsets and carries the topology
  coherent with them.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Appendix, Theorem A.6.
-/

public section

open Set Topology Topology.RelCWComplex

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

/-- **CW complexes with countably many cells are `k_ω`-spaces.** A Hausdorff CW complex with
countably many cells is the union of an increasing sequence of compact subsets, finite unions of
closed cells, and carries the topology coherent with them. -/
theorem exists_isCoherentWith_monotone_isCompact [Countable (Σ n, cell (univ : Set X) n)] :
    ∃ A : ℕ → Set X, Monotone A ∧ IsCoherentWith (range A) ∧ ⋃ n, A n = univ ∧
      ∀ n, IsCompact (A n) := by
  -- The topology is coherent with the closed cells.
  have hcell : IsCoherentWith (range fun c : Σ n, cell (univ : Set X) n ↦ closedCell c.1 c.2) :=
    .of_isClosed fun t ht ↦ (CWComplex.closed univ t (subset_univ t)).2 fun n j ↦ by
      have := ht _ (mem_range_self ⟨n, j⟩)
      rwa [isClosed_closedCell.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
        Subtype.image_preimage_coe, inter_comm] at this
  have := Encodable.ofCountable (Σ n, cell (univ : Set X) n)
  -- The union of the closed cells with code at most `k`.
  let A (k : ℕ) : Set X :=
    ⋃ c ∈ (Encodable.encode ⁻¹' Iic k : Set (Σ n, cell (univ : Set X) n)), closedCell c.1 c.2
  have hA (c : Σ n, cell (univ : Set X) n) : closedCell c.1 c.2 ⊆ A (Encodable.encode c) :=
    subset_biUnion_of_mem (u := fun c : Σ n, cell (univ : Set X) n ↦ closedCell c.1 c.2)
      (mem_preimage.2 self_mem_Iic)
  refine ⟨A, fun k l hkl ↦ biUnion_subset_biUnion_left (preimage_mono (Iic_subset_Iic.2 hkl)),
    hcell.enlarge (forall_mem_range.2 fun c ↦ ⟨_, mem_range_self _, hA c⟩),
    eq_univ_of_forall fun x ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨n, j, hx⟩ := mem_iUnion₂.1 ((CWComplex.union (C := (univ : Set X))).symm ▸ mem_univ x)
    exact mem_iUnion.2 ⟨_, hA ⟨n, j⟩ hx⟩
  · exact ((finite_Iic k).preimage Encodable.encode_injective.injOn).isCompact_biUnion
      fun _ _ ↦ isCompact_closedCell

end TauCeti
