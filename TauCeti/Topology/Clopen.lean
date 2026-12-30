/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Clopen

/-!
# Clopen sets from finite closed covers and quotient maps

Every member of a finite pairwise disjoint closed cover is clopen
(`TauCeti.isClopen_of_finite_pairwiseDisjoint_closed_cover`). A clopen subset of the source of a
quotient map which is a union of fibres is the preimage of a clopen subset of the target
(`Topology.IsQuotientMap.exists_isClopen_preimage_eq`).

Along a convergent map, membership in a clopen set eventually agrees with membership of the limit
(`IsClopen.eventually_mem_iff_of_tendsto`).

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

/-- Along a convergent map, membership in a clopen set eventually agrees with membership of the
limit. -/
theorem IsClopen.eventually_mem_iff_of_tendsto {α X : Type*} [TopologicalSpace X]
    {l : Filter α} {f : α → X} {x : X} {s : Set X} (hs : IsClopen s)
    (h : Filter.Tendsto f l (nhds x)) : ∀ᶠ i in l, f i ∈ s ↔ x ∈ s := by
  have ht := ((continuous_boolIndicator_iff_isClopen s).2 hs).tendsto x |>.comp h
  rw [nhds_discrete, Filter.tendsto_pure] at ht
  exact ht.mono fun i hi ↦ by
    simpa only [s.mem_iff_boolIndicator, Function.comp_apply] using Bool.eq_iff_iff.mp hi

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
