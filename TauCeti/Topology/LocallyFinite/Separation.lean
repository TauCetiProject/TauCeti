/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Separating a locally finite family of disjoint closed sets

In a metrizable space, a locally finite family of pairwise disjoint closed sets can be thickened
to a family of open sets whose closures are still pairwise disjoint. This is the form in which
collectionwise normality of metrizable spaces is used to thicken infinitely many disjoint closed
sets at once, for example disjoint submanifolds to disjoint tubes around them.

## Main results

* `LocallyFinite.exists_isOpen_superset_pairwise_disjoint_closure`: the simultaneous thickening.

## References

* R. Engelking, *General Topology*, Heldermann (1989), Section 5.1 (collectionwise normal spaces).
-/

public section

open Function Set Metric
open scoped ENNReal

variable {ι X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
  {K : ι → Set X}

/-- **Locally finite disjoint closed sets have neighbourhoods with disjoint closures.** In a
pseudometrizable space, a locally finite family of pairwise disjoint closed sets `K i` has open
neighbourhoods `U i ⊇ K i` whose closures are pairwise disjoint. -/
theorem LocallyFinite.exists_isOpen_superset_pairwise_disjoint_closure (hf : LocallyFinite K)
    (hc : ∀ i, IsClosed (K i)) (hd : Pairwise (Disjoint on K)) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, K i ⊆ U i) ∧
      Pairwise (Disjoint on fun i ↦ closure (U i)) := by
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  -- `U i` consists of the points twice as close to `K i` as to the union of the other sets.
  let R (i : ι) : Set X := ⋃ j : {j // j ≠ i}, K j
  have hR (i) : IsClosed (R i) :=
    (hf.comp_injective Subtype.val_injective).isClosed_iUnion fun j ↦ hc j
  let U (i : ι) : Set X := {x | 2 * infEDist x (K i) < infEDist x (R i)}
  have hcont (i) : Continuous fun x ↦ 2 * infEDist x (K i) :=
    ENNReal.continuous_const_mul (by simp) |>.comp continuous_infEDist
  have hcl (i) : closure (U i) ⊆ {x | 2 * infEDist x (K i) ≤ infEDist x (R i)} :=
    closure_lt_subset_le (hcont i) continuous_infEDist
  have hne {i : ι} {x : X} (hx : x ∈ closure (U i)) : infEDist x (K i) ≠ ⊤ := by
    obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨x, hx⟩
    refine infEDist_ne_top (ne_empty_iff_nonempty.1 fun h ↦ ?_)
    simp [U, h] at hy
  refine ⟨U, fun i ↦ isOpen_lt (hcont i) continuous_infEDist, fun i x hx ↦ ?_,
    fun i j hij ↦ disjoint_left.2 fun x hxi hxj ↦ ?_⟩
  · have hxR : x ∉ R i := by
      simp only [R, mem_iUnion, not_exists]
      exact fun j ↦ (hd j.property.symm).notMem_of_mem_left hx
    simpa [U, infEDist_zero_of_mem hx] using
      infEDist_pos_iff_notMem_closure.2 ((hR i).closure_eq.symm ▸ hxR)
  · -- The two distances are each at most half the other, so both vanish.
    have hi := (hcl i hxi).trans (infEDist_anti (subset_iUnion_of_subset ⟨j, hij.symm⟩ subset_rfl))
    have hj := (hcl j hxj).trans (infEDist_anti (subset_iUnion_of_subset ⟨i, hij⟩ subset_rfl))
    have h0 : infEDist x (K i) = 0 := by
      have h : infEDist x (K i) + infEDist x (K i) ≤ infEDist x (K i) + 0 := by
        rw [← two_mul, add_zero]
        exact hi.trans ((le_mul_of_one_le_left' one_le_two).trans hj)
      exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left (hne hxi)).1 h)
    have h1 : infEDist x (K j) = 0 := by simpa [h0] using hj
    exact (hd hij).notMem_of_mem_left ((mem_iff_infEDist_zero_of_closed (hc i)).2 h0)
      ((mem_iff_infEDist_zero_of_closed (hc j)).2 h1)
