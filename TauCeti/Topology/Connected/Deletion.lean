/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Clopen

/-!
# Deleting closed sets with connected surrounding regions

A closed subset can be removed from a preconnected set without disconnecting it if it lies
in an open neighborhood whose remainder is preconnected. This applies to embedded closed
discs with collars: their surrounding regions are connected annuli or exteriors.
The finite-family theorem permits successive deletions in disjoint open neighborhoods.
-/

public section

open Set

namespace IsPreconnected

variable {X : Type*} [TopologicalSpace X] {S K V : Set X}

/-- Deleting a closed set preserves preconnectedness when it has an open neighborhood inside
the original set whose remainder is preconnected. -/
theorem sdiff_of_isPreconnected_sdiff (hS : IsPreconnected S) (hK : IsClosed K)
    (hV : IsOpen V) (hKV : K ⊆ V) (hVS : V ⊆ S)
    (hc : IsPreconnected (V \ K)) : IsPreconnected (S \ K) := by
  rw [isPreconnected_iff_subset_of_disjoint]
  have haux : ∀ u v : Set X, IsOpen u → IsOpen v → S \ K ⊆ u ∪ v →
      S \ K ∩ (u ∩ v) = ∅ → V \ K ⊆ u → S \ K ⊆ u ∨ S \ K ⊆ v := by
    intro u v hu hv hcov hdis hside
    obtain h | h := isPreconnected_iff_subset_of_disjoint.mp hS
      ((u \ K) ∪ V) (v \ K) ((hu.sdiff hK).union hV) (hv.sdiff hK)
      (by
        intro x hx
        by_cases hxK : x ∈ K
        · exact Or.inl (Or.inr (hKV hxK))
        · exact (hcov ⟨hx, hxK⟩).imp (fun h ↦ Or.inl ⟨h, hxK⟩) (fun h ↦ ⟨h, hxK⟩))
      (by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hxS, hxu | hxV, hxv, hxK⟩
        · exact (eq_empty_iff_forall_notMem.mp hdis) x ⟨⟨hxS, hxK⟩, hxu.1, hxv⟩
        · exact (eq_empty_iff_forall_notMem.mp hdis) x
            ⟨⟨hxS, hxK⟩, hside ⟨hxV, hxK⟩, hxv⟩)
    · exact Or.inl fun x hx ↦ (h hx.1).elim And.left (fun hxV ↦ hside ⟨hxV, hx.2⟩)
    · exact Or.inr fun x hx ↦ (h hx.1).1
  intro u v hu hv hcov hdis
  obtain h | h := isPreconnected_iff_subset_of_disjoint.mp hc u v hu hv
    (fun x hx ↦ hcov ⟨hVS hx.1, hx.2⟩)
    (eq_empty_iff_forall_notMem.mpr fun x hx ↦
      (eq_empty_iff_forall_notMem.mp hdis) x ⟨⟨hVS hx.1.1, hx.1.2⟩, hx.2⟩)
  · exact haux u v hu hv hcov hdis h
  · exact (haux v u hv hu (by simpa only [union_comm] using hcov)
      (by simpa only [inter_comm u v] using hdis) h).symm

/-- Finitely many closed sets with disjoint open neighborhoods may be deleted from a
preconnected set if each neighborhood remains preconnected after its own deletion. -/
theorem sdiff_biUnion_of_pairwise_disjoint {ι : Type*} (hS : IsPreconnected S)
    (s : Finset ι) {K V : ι → Set X} (hK : ∀ i ∈ s, IsClosed (K i))
    (hV : ∀ i ∈ s, IsOpen (V i)) (hKV : ∀ i ∈ s, K i ⊆ V i)
    (hVS : ∀ i ∈ s, V i ⊆ S) (hdis : (s : Set ι).PairwiseDisjoint V)
    (hc : ∀ i ∈ s, IsPreconnected (V i \ K i)) :
    IsPreconnected (S \ ⋃ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hS
  | @insert a s has ih =>
    have hsub : (s : Set ι) ⊆ (↑(insert a s) : Set ι) := by simp
    have hs := ih (fun i hi ↦ hK i (hsub hi)) (fun i hi ↦ hV i (hsub hi))
      (fun i hi ↦ hKV i (hsub hi)) (fun i hi ↦ hVS i (hsub hi))
      (hdis.subset hsub) (fun i hi ↦ hc i (hsub hi))
    have hVa : V a ⊆ S \ ⋃ i ∈ s, K i := by
      intro x hx
      refine ⟨hVS a (by simp) hx, ?_⟩
      rintro ⟨_, ⟨i, rfl⟩, hi⟩
      rcases mem_iUnion.mp hi with ⟨his, hxi⟩
      exact Set.disjoint_left.mp (hdis (by simp) (hsub his) (by grind)) hx
        (hKV i (hsub his) hxi)
    simpa only [Finset.set_biUnion_insert, sdiff_sdiff, union_comm] using
      hs.sdiff_of_isPreconnected_sdiff (hK a (by simp)) (hV a (by simp))
        (hKV a (by simp)) hVa (hc a (by simp))

end IsPreconnected
