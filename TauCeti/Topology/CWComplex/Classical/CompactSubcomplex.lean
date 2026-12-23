/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Subcomplex
import TauCeti.Topology.CWComplex.Classical.CompactSupport
import TauCeti.Topology.CWComplex.Classical.Subcomplex

/-!
# Compact subsets of a union of subcomplexes

A compact subset of a relative CW complex meets only finitely many open cells outside the base.
Consequently a compact subset of a union `⋃ᵢ Aᵢ` of subcomplexes, for an arbitrary family `A`,
already lies in the union of finitely many of them
(`TauCeti.exists_finset_subset_iUnion_of_isCompact`), although the subcomplexes are in general not
open in their union. For a CW complex and the family of its finite subcomplexes, this is the
statement that a compact subset lies in a finite subcomplex.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Appendix, Proposition A.1.
-/

public section

open Set Topology Topology.RelCWComplex

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- **Compact subsets of a union of subcomplexes.** A compact subset of the union of a family of
subcomplexes of a relative CW complex lies in the union of finitely many members. -/
theorem exists_finset_subset_iUnion_of_isCompact {ι : Type*} (A : ι → Subcomplex C) {K : Set X}
    (hK : IsCompact K) (hKA : K ⊆ ⋃ i, (A i : Set X)) :
    ∃ s : Finset ι, K ⊆ ⋃ i ∈ s, (A i : Set X) := by
  classical
  obtain rfl | ⟨x₀, hx₀⟩ := K.eq_empty_or_nonempty
  · exact ⟨∅, empty_subset _⟩
  -- One member takes care of the base, and one of each of the finitely many cells met by `K`.
  obtain ⟨i₀, -⟩ := mem_iUnion.1 (hKA hx₀)
  have hfin := finite_setOf_nonempty_inter_openCell_of_isCompact (C := C) hK
  have (a : Σ n, cell C n) : ∃ i, ∀ j, a.2 ∈ (A j).I a.1 → a.2 ∈ (A i).I a.1 :=
    (em (∃ j, a.2 ∈ (A j).I a.1)).elim (fun ⟨j, hj⟩ ↦ ⟨j, fun _ _ ↦ hj⟩)
      fun h ↦ ⟨i₀, fun j hj ↦ (h ⟨j, hj⟩).elim⟩
  choose i hi using this
  refine ⟨insert i₀ (hfin.toFinset.image i), fun x hx ↦ ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hKA hx)
  obtain hD | ⟨n, c, hc, hxc⟩ := (A j).mem_iff_mem_base_or_exists_mem_openCell.1 hj
  · exact mem_iUnion₂.2 ⟨i₀, Finset.mem_insert_self _ _, (A i₀).base_subset hD⟩
  · exact mem_iUnion₂.2 ⟨i ⟨n, c⟩, Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem i (hfin.mem_toFinset.2 ⟨x, hx, hxc⟩)),
        (A _).openCell_subset_of_mem (hi ⟨n, c⟩ j hc) hxc⟩

end TauCeti
