/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Trivialization
public import TauCeti.Topology.PartitionOfUnity.Gap

/-!
# Countably many trivializations from partition-of-unity gaps

The positive gap strata of a partition of unity are disjoint for each fixed cardinality.
For every nonempty finite set of indices, restrict the chart of a chosen index to the
corresponding stratum. Gluing these restrictions by cardinality gives a locally finite family
of charts `PartitionOfUnity.gapTrivialization`.

Suppose each chart is defined wherever its weight is positive. The domain of the `n`-th
glued chart is then exactly the positive set of `PartitionOfUnity.gapPartition` at `n`.
These domains cover the set on which the partition sums to one. The hypothesis holds
for subordinate partitions and also allows charts that exclude zero-weight boundary points.

This is the countabilization argument of Milnor and Stasheff, *Characteristic Classes*,
Lemma 5.9. It needs no metric, rank or countability assumption on the original family.
-/

public noncomputable section

open Bundle Set

namespace PartitionOfUnity

variable {ι B F : Type*} {E : B → Type*} {s : Set B}
  [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace (TotalSpace F E)]
  (ρ : PartitionOfUnity ι B s) (e : ι → Trivialization F (π F E))

private def gapChart (n : ℕ) (S : {S : Finset ι // S.Nonempty ∧ S.card = n}) :
    Trivialization F (π F E) :=
  (e S.property.1.choose).restrOpen {b | 0 < ρ.gap S.val b}
    (isOpen_lt continuous_const (ρ.continuous_gap S.val))

private theorem mem_gapChart_baseSet {n : ℕ} {S : {S : Finset ι // S.Nonempty ∧ S.card = n}}
    {b : B} : b ∈ (gapChart ρ e n S).baseSet ↔
      b ∈ (e S.property.1.choose).baseSet ∧ 0 < ρ.gap S.val b := by
  simp only [gapChart, Trivialization.restrOpen_baseSet, mem_inter_iff, mem_ofPred_eq]

private theorem pairwise_disjoint_gapChart (n : ℕ) :
    Pairwise fun S T : {S : Finset ι // S.Nonempty ∧ S.card = n} ↦
      Disjoint (gapChart ρ e n S).baseSet (gapChart ρ e n T).baseSet := by
  intro S T hST
  refine disjoint_left.mpr fun b hS hT ↦ hST (Subtype.ext ?_)
  exact ρ.eq_of_gap_pos_of_card_eq ((mem_gapChart_baseSet ρ e).mp hS).2
    ((mem_gapChart_baseSet ρ e).mp hT).2 (S.property.2.trans T.property.2.symm)

-- Only gluing needs arbitrary values outside the source and target.
variable [Nonempty F] [∀ b, Nonempty (E b)]

/-- Glue charts on the positive gap strata of cardinality `n`. Over each such stratum we use
the chart of a chosen index wherever that chart is defined. -/
def gapTrivialization (n : ℕ) : Trivialization F (π F E) :=
  Trivialization.iUnion (gapChart ρ e n) (pairwise_disjoint_gapChart ρ e n)

/-- A glued chart is defined at `b` exactly when a stratum of the right size has positive gap
there and its chosen chart is defined at `b`. -/
theorem mem_gapTrivialization_baseSet {n : ℕ} {b : B} :
    b ∈ (ρ.gapTrivialization e n).baseSet ↔
      ∃ S : Finset ι, S.card = n ∧
        ∃ hb : 0 < ρ.gap S b, b ∈ (e (ρ.gap_pos_iff.mp hb).1.choose).baseSet := by
  rw [gapTrivialization, Trivialization.iUnion_baseSet, mem_iUnion]
  simp only [mem_gapChart_baseSet]
  constructor
  · rintro ⟨⟨S, _, hcard⟩, he, hb⟩
    exact ⟨S, hcard, hb, he⟩
  · rintro ⟨S, hcard, hb, he⟩
    exact ⟨⟨S, (ρ.gap_pos_iff.mp hb).1, hcard⟩, he, hb⟩

section Evaluation

variable {S : Finset ι} {b : B} (hb : 0 < ρ.gap S b)
  (hmem : b ∈ (e (ρ.gap_pos_iff.mp hb).1.choose).baseSet)

include hmem

/-- On a positive gap stratum the glued chart agrees with the chosen chart on its domain. -/
theorem gapTrivialization_apply (v : E b) :
    ρ.gapTrivialization e S.card ⟨b, v⟩ = e (ρ.gap_pos_iff.mp hb).1.choose ⟨b, v⟩ := by
  rw [gapTrivialization, Trivialization.iUnion_apply (i := ⟨S, (ρ.gap_pos_iff.mp hb).1, rfl⟩),
    gapChart, Trivialization.coe_restrOpen]
  exact (mem_gapChart_baseSet ρ e).mpr ⟨hmem, hb⟩

/-- On a positive gap stratum the inverse glued chart agrees with the chosen inverse
wherever the chosen chart is defined. -/
theorem gapTrivialization_symm_apply (v : F) :
    (ρ.gapTrivialization e S.card).toOpenPartialHomeomorph.symm (b, v) =
      (e (ρ.gap_pos_iff.mp hb).1.choose).toOpenPartialHomeomorph.symm (b, v) := by
  rw [gapTrivialization, Trivialization.iUnion_symm_apply (i := ⟨S, (ρ.gap_pos_iff.mp hb).1, rfl⟩),
    gapChart, Trivialization.coe_restrOpen_symm]
  exact (mem_gapChart_baseSet ρ e).mpr ⟨hmem, hb⟩

end Evaluation

/-- Every glued chart lies over the positive set of its weight. -/
theorem gapTrivialization_baseSet_subset (n : ℕ) :
    (ρ.gapTrivialization e n).baseSet ⊆ {b | 0 < ρ.gapPartition n b} := by
  intro b hb
  obtain ⟨S, rfl, hpos, _⟩ := (ρ.mem_gapTrivialization_baseSet e).mp hb
  rw [mem_ofPred_eq, ρ.gapPartition_card_eq hpos]
  exact mul_pos (Nat.cast_pos.mpr (ρ.gap_pos_iff.mp hpos).1.card_pos) hpos

/-- The countable family of glued chart domains is locally finite. -/
theorem locallyFinite_gapTrivialization_baseSet :
    LocallyFinite fun n ↦ (ρ.gapTrivialization e n).baseSet :=
  ρ.gapPartition.locallyFinite.subset fun n _ hb ↦
    (ρ.gapTrivialization_baseSet_subset e n hb).ne'

section Cover

variable (he : ∀ i, {b | 0 < ρ i b} ⊆ (e i).baseSet)

include he

/-- If each chart contains the positive set of its weight, the `n`-th glued chart has domain
exactly the positive set of the `n`-th gap weight. -/
@[simp]
theorem gapTrivialization_baseSet (n : ℕ) :
    (ρ.gapTrivialization e n).baseSet = {b | 0 < ρ.gapPartition n b} := by
  refine (ρ.gapTrivialization_baseSet_subset e n).antisymm fun b hb ↦ ?_
  obtain ⟨S, hcard, hpos⟩ := ρ.exists_gap_pos_of_gapPartition_pos hb
  exact (ρ.mem_gapTrivialization_baseSet e).mpr
    ⟨S, hcard, hpos, he _ (ρ.pos_of_gap_pos hpos (ρ.gap_pos_iff.mp hpos).1.choose_spec)⟩

/-- If each chart contains the positive set of its weight, the glued charts cover the set
on which the partition sums to one. -/
theorem subset_iUnion_gapTrivialization_baseSet :
    s ⊆ ⋃ n, (ρ.gapTrivialization e n).baseSet := by
  intro b hb
  obtain ⟨n, hn⟩ := ρ.gapPartition.exists_pos hb
  refine mem_iUnion.mpr ⟨n, ?_⟩
  rw [ρ.gapTrivialization_baseSet e he]
  exact hn

end Cover

end PartitionOfUnity
