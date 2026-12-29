/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Iterate
import TauCeti.Dynamics.Flow.Basic

/-!
# Compact sets under iteration

Let `g` be a continuous self-map. Suppose each point of a compact set returns to its
interior at a positive time. A finite union of successive images of the set is stable
under `g`.
This construction generalizes the trapping region argument in
`Homeomorph.IsContractingToFixedPoints.exists_isOpen_isCompact_mapsTo`.

Suppose `g` preserves a set `B`. Suppose each point of a compact set `K`
enters the interior of `B`. Then some iterate of `g` maps a neighborhood of `K` into `B`.
This applies to the trapping regions in
`Homeomorph.IsContractingToFixedPoints.exists_mapsTo_iterate`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Lemma II.2.17. The trapping region is used for contracting
  homeomorphisms in `TauCeti.Dynamics.ContractingHomeomorph`.
-/

public section

open Set

/-- Let `g` be continuous and `A` compact. Suppose each point of `A` returns to its interior
under `g` after a positive number of steps. For some `N`, the union of the images of `A`
at times zero through `N` is stable under `g`. -/
theorem IsCompact.exists_mapsTo_accumulate_image_iterate_of_iterate_mem_interior
    {X : Type*} [TopologicalSpace X] {g : X → X} {A : Set X}
    (hA : IsCompact A) (hg : Continuous g)
    (hret : ∀ x ∈ A, ∃ n : ℕ, g^[n + 1] x ∈ interior A) :
    ∃ N : ℕ, MapsTo g (accumulate (fun n ↦ g^[n] '' A) N)
      (accumulate (fun n ↦ g^[n] '' A) N) := by
  obtain ⟨N, hN⟩ := (Flow.fromIter hg).exists_forall_exists_mem_Ioo_apply_mem
    (W := interior A) hA isOpen_interior fun x hx ↦ by
      obtain ⟨n, hn⟩ := hret x hx
      refine ⟨n + 1, Nat.succ_pos _, ?_⟩
      rw [Flow.fromIter_apply]
      exact hn
  refine ⟨N, ?_⟩
  intro y hy
  obtain ⟨k, hk, x, hx, rfl⟩ := mem_accumulate.mp hy
  rw [← Function.iterate_succ_apply' g k x]
  rcases lt_or_eq_of_le hk with hlt | heq
  · exact mem_accumulate.mpr ⟨k + 1, hlt, x, hx, rfl⟩
  subst k
  obtain ⟨t, ⟨ht, htN⟩, htx⟩ := hN x hx
  rw [Flow.fromIter_apply] at htx
  refine mem_accumulate.mpr ⟨N + 1 - t, by omega, g^[t] x, interior_subset htx, ?_⟩
  rw [← Function.iterate_add_apply g, Nat.sub_add_cancel (Nat.le_succ_of_le htN.le)]

/-- Let `g` be continuous. If every point of a compact set `A` returns to its interior
under `g` at some positive time, a compact superset of `A` is stable under `g`. -/
theorem IsCompact.exists_isCompact_superset_mapsTo_of_iterate_mem_interior
    {X : Type*} [TopologicalSpace X] {g : X → X} {A : Set X}
    (hA : IsCompact A) (hg : Continuous g)
    (hret : ∀ x ∈ A, ∃ n : ℕ, g^[n + 1] x ∈ interior A) :
    ∃ B : Set X, IsCompact B ∧ A ⊆ B ∧ MapsTo g B B := by
  obtain ⟨N, hN⟩ := hA.exists_mapsTo_accumulate_image_iterate_of_iterate_mem_interior hg hret
  refine ⟨_, isCompact_accumulate (fun n ↦ hA.image (hg.iterate n)) N, ?_, hN⟩
  exact fun x hx ↦ mem_accumulate.mpr ⟨0, Nat.zero_le _, x, hx, rfl⟩

/-- Suppose a continuous map `g` sends `B` into itself. If each point of a compact set `K`
enters the interior of `B` under `g`, some iterate of `g` maps a neighborhood of `K` into `B`. -/
theorem IsCompact.exists_subset_interior_preimage_iterate
    {X : Type*} [TopologicalSpace X] {g : X → X} {B K : Set X}
    (hk : IsCompact K) (hg : Continuous g) (hB : MapsTo g B B)
    (hentry : ∀ x ∈ K, ∃ n : ℕ, g^[n] x ∈ interior B) :
    ∃ n : ℕ, K ⊆ interior (g^[n] ⁻¹' B) := by
  have hall : K ⊆ ⋃ n, interior (g^[n] ⁻¹' B) := by
    intro x hx
    obtain ⟨n, hn⟩ := hentry x hx
    exact mem_iUnion.mpr ⟨n, preimage_interior_subset_interior_preimage (hg.iterate n) hn⟩
  have hm : Monotone (fun n ↦ g^[n] ⁻¹' B) := by
    simpa only [Set.preimage_iterate_eq] using
      (Set.monotone_preimage (f := g)).monotone_iterate_of_le_map (x := B) hB.subset_preimage
  have hmono : Monotone (fun n ↦ interior (g^[n] ⁻¹' B)) :=
    fun _ _ hn ↦ interior_mono (hm hn)
  exact hk.elim_directed_cover _ (fun _ ↦ isOpen_interior) hall hmono.directed_le

/-- Suppose a continuous right inverse `g` of `f` maps `B` into itself. If each point of
a compact set `K` enters the interior of `B` under iteration of `g`, some iterate of `f`
maps `B` onto a set whose interior contains `K`. -/
theorem Function.LeftInverse.exists_subset_interior_image_iterate
    {X : Type*} [TopologicalSpace X] {f g : X → X} (h : Function.LeftInverse f g)
    (hg : Continuous g) {B K : Set X} (hB : MapsTo g B B) (hk : IsCompact K)
    (hentry : ∀ x ∈ K, ∃ n : ℕ, g^[n] x ∈ interior B) :
    ∃ n : ℕ, K ⊆ interior (f^[n] '' B) := by
  obtain ⟨n, hn⟩ := hk.exists_subset_interior_preimage_iterate hg hB hentry
  exact ⟨n, hn.trans (interior_mono (preimage_subset_image_of_inverse (h.iterate n) B))⟩
