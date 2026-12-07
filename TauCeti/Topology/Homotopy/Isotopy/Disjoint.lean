/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.Basic

/-!
# Combining ambient isotopies with disjoint supports

Finitely many compactly supported ambient isotopies in pairwise disjoint regions combine
into one ambient isotopy matching all prescribed maps on their marked source subsets.
-/

public section

open Set Function unitInterval

namespace TauCeti

variable {Y : Type*} [TopologicalSpace Y] {ι X : Type*}

/-- Independent local motions in finitely many pairwise disjoint regions combine into one
compactly supported ambient isotopy matching every prescribed map at the final time. -/
theorem exists_ambientIsotopy_final_comp_eqOn_of_pairwise_disjoint (s : Finset ι) {W : ι → Set Y}
    (hW : (s : Set ι).PairwiseDisjoint W) {a b : ι → X → Y} {A : Set X}
    (ha : ∀ i ∈ s, MapsTo (a i) A (W i))
    (h : ∀ i ∈ s, ∃ Φ : AmbientIsotopy Y, ∃ K : Set Y, IsCompact K ∧ K ⊆ W i ∧
      (∀ t, ∀ y ∉ K, Φ.toContinuousMap (t, y) = y) ∧ EqOn (Φ.final ∘ a i) (b i) A) :
    ∃ Φ : AmbientIsotopy Y, ∃ K : Set Y, IsCompact K ∧ K ⊆ ⋃ i ∈ s, W i ∧
      (∀ t, ∀ y ∉ K, Φ.toContinuousMap (t, y) = y) ∧ ∀ i ∈ s, EqOn (Φ.final ∘ a i) (b i) A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨AmbientIsotopy.refl Y, ∅, isCompact_empty, empty_subset _,
      fun t y _ ↦ AmbientIsotopy.refl_apply _, by simp⟩
  | @insert j s hjs ih =>
    have hs : ∀ i ∈ s, i ∈ insert j s := fun i ↦ Finset.mem_insert_of_mem
    obtain ⟨Φ, K, hK, hKW, hΦK, hΦ⟩ := ih (hW.subset (by simp))
      (fun i hi ↦ ha i (hs i hi)) fun i hi ↦ h i (hs i hi)
    obtain ⟨Ψ, L, hL, hLW, hΨL, hΨ⟩ := h j (Finset.mem_insert_self j s)
    have hWj (i) (hi : i ∈ s) : Disjoint (W i) (W j) :=
      hW (by simp [hi]) (by simp) (ne_of_mem_of_not_mem hi hjs)
    -- Points of `W i` for `i ∈ s` lie outside `L ⊆ W j`, and points of `W j` lie outside `K`.
    have hL' (i) (hi : i ∈ s) (y) (hy : y ∈ W i) : y ∉ L := fun hyL ↦
      (hWj i hi).ne_of_mem hy (hLW hyL) rfl
    have hK' (y) (hy : y ∈ W j) : y ∉ K := fun hyK ↦ by
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hKW hyK)
      exact (hWj i hi).ne_of_mem hyi hy rfl
    refine ⟨Φ.trans Ψ, K ∪ L, hK.union hL, union_subset ?_ ?_, fun t y hy ↦ ?_,
      fun i hi x hx ↦ ?_⟩
    · exact hKW.trans <| iUnion₂_mono' fun i hi ↦ ⟨i, Finset.mem_insert_of_mem hi, subset_rfl⟩
    · exact hLW.trans <| subset_biUnion_of_mem (u := W) (Finset.mem_insert_self j s)
    · rw [mem_union, not_or] at hy
      rw [AmbientIsotopy.trans_apply, hΦK t y hy.1, hΨL t y hy.2]
    · rw [comp_apply, AmbientIsotopy.final_trans]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [AmbientIsotopy.final_apply Φ, hΦK 1 _ (hK' _ (ha i (Finset.mem_insert_self i s) hx))]
        exact hΨ hx
      · -- a motion supported in `W i` keeps `a i x ∈ W i` inside `W i`
        obtain ⟨Φ', K', -, hK'W, hΦ'K, hΦ'⟩ := h i (hs i hi)
        have hb : b i x ∈ W i := by
          rw [← hΦ' hx]
          exact AmbientIsotopy.mapsTo_final_of_forall_notMem hK'W hΦ'K (ha i (hs i hi) hx)
        rw [← comp_apply (f := Φ.final), hΦ i hi hx, AmbientIsotopy.final_apply]
        exact hΨL 1 _ (hL' i hi _ hb)

end TauCeti
