/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Glue.ClosedEmbeddings

/-!
# Extending a homeomorphism along a closed embedding

A self-homeomorphism of the source of a closed embedding extends by the identity if it fixes
the preimage of the frontier of the range. The construction glues the range and the closure
of its complement.

## Main declarations

* `Homeomorph.extendOfIsClosedEmbedding` extends a homeomorphism by the identity.
* `Homeomorph.extendOfIsClosedEmbedding_apply` computes the extension along the embedding.
* `Homeomorph.extendOfIsClosedEmbedding_apply_of_notMem_range` computes it outside the range.

## References

The PaperLib contributors use related extensions of ambient isotopies in
[BigonPush.lean](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Topology/SurfaceMappingClass/BigonPush.lean)
and
[AnnulusStripCover.lean](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Topology/SurfaceMappingClass/AnnulusStripCover.lean).
Both arguments appear in the
[public low-dimensional topology reference](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/tree/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Topology/SurfaceMappingClass).
-/

public section

noncomputable section

open Set Topology

namespace Homeomorph

variable {D X : Type*} [TopologicalSpace D] [TopologicalSpace X] {j : D → X}

/-- Extend a self-homeomorphism along a closed embedding by the identity outside its range,
assuming it fixes every point mapping to the frontier of the range. -/
def extendOfIsClosedEmbedding (e : D ≃ₜ D) (hj : IsClosedEmbedding j)
    (hfix : ∀ x, j x ∈ frontier (range j) → e x = x) : X ≃ₜ X := by
  let i : closure (range j)ᶜ → X := Subtype.val
  have hi : IsClosedEmbedding i := isClosed_closure.isClosedEmbedding_subtypeVal
  have hcover : range j ∪ range i = univ := by
    simpa only [i, Subtype.range_val] using
      compl_subset_iff_union.mp (subset_closure : (range j)ᶜ ⊆ closure (range j)ᶜ)
  refine ofIsClosedEmbeddings hj hi hcover (hj.comp e.isClosedEmbedding) hi ?_ ?_
  · rwa [e.surjective.range_comp]
  · intro x y
    change j x = (y : X) ↔ j (e x) = (y : X)
    have hfixed (z : D) (hz : j z = (y : X)) : e z = z := by
      apply hfix
      rw [frontier_eq_closure_inter_closure, hj.isClosed_range.closure_eq]
      exact ⟨mem_range_self z, hz.symm ▸ y.property⟩
    constructor
    · intro hx
      rwa [hfixed x hx]
    · intro hx
      have he : e x = x := e.injective (hfixed (e x) hx)
      rwa [he] at hx

variable (e : D ≃ₜ D) (hj : IsClosedEmbedding j)
  (hfix : ∀ x, j x ∈ frontier (range j) → e x = x)

/-- On the embedded space the extension agrees with the given homeomorphism. -/
@[simp]
theorem extendOfIsClosedEmbedding_apply (x : D) :
    e.extendOfIsClosedEmbedding hj hfix (j x) = j (e x) := by
  simp only [extendOfIsClosedEmbedding, ofIsClosedEmbeddings_apply_left, Function.comp_apply]

/-- The extension fixes every point outside the range of the embedding. -/
@[simp]
theorem extendOfIsClosedEmbedding_apply_of_notMem_range {x : X} (hx : x ∉ range j) :
    e.extendOfIsClosedEmbedding hj hfix x = x := by
  let y : closure (range j)ᶜ := ⟨x, subset_closure hx⟩
  change e.extendOfIsClosedEmbedding hj hfix (y : X) = (y : X)
  simp only [extendOfIsClosedEmbedding, ofIsClosedEmbeddings_apply_right]

end Homeomorph
