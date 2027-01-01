/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Clopen

/-!
# Clopen sets from finite closed covers and quotient maps, and extension from clopen sets

Every member of a finite pairwise disjoint closed cover is clopen
(`TauCeti.isClopen_of_finite_pairwiseDisjoint_closed_cover`). A clopen subset of the source of a
quotient map which is a union of fibres is the preimage of a clopen subset of the target
(`Topology.IsQuotientMap.exists_isClopen_preimage_eq`). A continuous function on a clopen subset
can be extended by any continuous function (`Topology.IsOpenEmbedding.continuous_extend`).

## Applications

* If a set meets only finitely many orbits and each is relatively closed, every orbit is clopen
  in that set (`Set.Finite.isClopen_preimage_val_orbit`).
* If the members of a finite pairwise disjoint closed cover are connected, their number equals
  the number of connected components (`TauCeti.natCard_connectedComponents_eq_of_iUnion_eq_univ`).
* Pairwise disjoint irreducible components of a Noetherian space are clopen
  (`TauCeti.isClopen_of_mem_irreducibleComponents_of_pairwiseDisjoint`).
-/

public section

open Function Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- Every member of a finite pairwise disjoint closed cover is clopen. -/
theorem isClopen_of_finite_pairwiseDisjoint_closed_cover {ι : Type*} [Finite ι] {U : ι → Set X}
    (hclosed : ∀ i, IsClosed (U i)) (hdisj : Pairwise (Disjoint on U))
    (hunion : ⋃ i, U i = univ) (i : ι) : IsClopen (U i) := by
  refine ⟨hclosed i, ?_⟩
  rw [← isClosed_compl_iff, compl_eq_univ_sdiff, ← hunion, iUnion_sdiff]
  refine isClosed_iUnion_of_finite fun j ↦ ?_
  rcases eq_or_ne j i with rfl | hne
  · simp
  · simpa only [(hdisj hne).sdiff_eq_left] using hclosed j

end TauCeti

/-- A clopen subset of the source of a quotient map which is a union of fibres is the preimage of a
clopen subset of the target. -/
theorem Topology.IsQuotientMap.exists_isClopen_preimage_eq {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {q : X → Y} (hq : IsQuotientMap q) {W : Set X} (hW : IsClopen W)
    (hWq : ∀ x y, q x = q y → (x ∈ W ↔ y ∈ W)) : ∃ W₀, IsClopen W₀ ∧ q ⁻¹' W₀ = W := by
  have h : q ⁻¹' (q '' W) = W :=
    (subset_preimage_image q W).antisymm' fun x ⟨y, hy, hyx⟩ ↦ (hWq y x hyx).mp hy
  exact ⟨q '' W, hq.isClopen_preimage.mp (h.symm ▸ hW), h⟩

/-- Let `e : X → Y` be an open embedding with closed range, for instance the inclusion of a clopen
subset. Then the function that is `f` on `X` and `g` outside `X` is continuous if `f` and `g`
are. -/
theorem Topology.IsOpenEmbedding.continuous_extend {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {e : X → Y} (he : IsOpenEmbedding e)
    (hr : IsClosed (range e)) {f : X → Z} {g : Y → Z} (hf : Continuous f) (hg : Continuous g) :
    Continuous (extend e f g) := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  by_cases hy : y ∈ range e
  · obtain ⟨x, rfl⟩ := hy
    rw [← he.continuousAt_iff, funext fun x ↦ show (extend e f g ∘ e) x = f x from
      he.injective.extend_apply f g x]
    exact hf.continuousAt
  · refine hg.continuousAt.congr ?_
    filter_upwards [hr.isOpen_compl.mem_nhds hy] with x hx
    exact (extend_apply' f g x hx).symm
