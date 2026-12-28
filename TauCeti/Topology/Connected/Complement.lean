/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

public import Mathlib.Topology.Connected.Clopen

/-!
# Complements of components of a complement

Let `s` be a preconnected subset of a preconnected set `D`. Removing from `D` a connected component
of `D \ s` leaves a preconnected set (`IsPreconnected.sdiff_connectedComponentIn_sdiff`). In a
preconnected space, the complement of a component of `sᶜ` is thus preconnected
(`IsPreconnected.compl_connectedComponentIn_compl`): filling in all but one of the holes of a
connected set leaves it connected. No separation axiom or local connectedness is assumed.

This rests on a fact about separated sets, that is, sets neither of which meets the closure of the
other. If a preconnected subset `c` of `D` cuts `D` into two separated sets `a` and `b`, then
`c ∪ b` is preconnected (`IsPreconnected.union_of_sdiff_eq_union`, and
`IsPreconnected.union_of_compl_eq_union` for a preconnected space).

## References

* K. Kuratowski, _Topology_, Volume II, Academic Press, 1968: §46, II, Theorem 4 and §46, III,
  Theorem 5

## Tags

preconnected, connected component, complement, separated sets
-/

public section

open Set

variable {X : Type*} [TopologicalSpace X] {a b c s D : Set X}

namespace IsPreconnected

/-- To show that a set `T` with a preconnected subset `k` is preconnected, it is enough to rule out
that `T` is the union of two nonempty sets `A` and `B`, neither of which meets the closure of the
other, with `k ⊆ A`. -/
private theorem of_forall_not_separated {k T : Set X} (hk : IsPreconnected k) (hkT : k ⊆ T)
    (H : ∀ A B : Set X, T = A ∪ B → Disjoint (closure A) B → Disjoint A (closure B) → k ⊆ A →
      A.Nonempty → B.Nonempty → False) : IsPreconnected T := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hsub huv
  -- By symmetry, `k` lies in `u`.
  wlog hku : k ⊆ u generalizing u v
  · have hkv : k ⊆ v := (isPreconnected_iff_subset_of_disjoint.1 hk u v hu hv (hkT.trans hsub)
      (subset_empty_iff.1 (huv ▸ inter_subset_inter_left _ hkT))).resolve_left hku
    exact (this v u hv hu (union_comm u v ▸ hsub) (inter_comm u v ▸ huv) hkv).symm
  by_contra! hne
  obtain ⟨⟨x, hx, hxu⟩, ⟨y, hy, hyv⟩⟩ := hne.imp not_subset.1 not_subset.1
  have hdisj : ∀ z ∈ T, z ∈ u → z ∉ v := fun z hz hzu hzv ↦ huv.subset ⟨hz, hzu, hzv⟩
  have huv' : Disjoint (T ∩ u) v := disjoint_left.2 fun z hz ↦ hdisj z hz.1 hz.2
  have hvu : Disjoint u (T ∩ v) := disjoint_left.2 fun z hzu hz ↦ hdisj z hz.1 hzu hz.2
  exact H (T ∩ u) (T ∩ v) (by rw [← inter_union_distrib_left, inter_eq_left.2 hsub])
    ((huv'.closure_left hv).mono_right inter_subset_right)
    ((hvu.closure_right hu).mono_left inter_subset_right) (subset_inter hkT hku)
    ⟨y, hy, (hsub hy).resolve_right hyv⟩ ⟨x, hx, (hsub hx).resolve_left hxu⟩

/-- Let `c` be a preconnected subset of a preconnected set `D`, and let `D \ c` be the union of two
sets `a` and `b`, neither of which meets the closure of the other. Then `c ∪ b` is preconnected. -/
theorem union_of_sdiff_eq_union (hD : IsPreconnected D) (hc : IsPreconnected c) (hcD : c ⊆ D)
    (h : D \ c = a ∪ b) (ha : Disjoint (closure a) b) (hb : Disjoint a (closure b)) :
    IsPreconnected (c ∪ b) := by
  refine hc.of_forall_not_separated subset_union_left fun A B hAB hA hB hcA ⟨y, hy⟩ ⟨x, hx⟩ ↦ ?_
  -- Then `B ⊆ b`, so `a ∪ A` and `B` are separated; they are nonempty and cover `D`.
  have hBb : B ⊆ b := fun z hz ↦ (hAB.ge (Or.inr hz)).resolve_left fun hzc ↦
    disjoint_left.1 hA (subset_closure (hcA hzc)) hz
  have h₁ : Disjoint (closure (a ∪ A)) B := by
    rw [closure_union]
    exact disjoint_union_left.2 ⟨ha.mono_right hBb, hA⟩
  have h₂ : Disjoint (a ∪ A) (closure B) :=
    disjoint_union_left.2 ⟨hb.mono_right (closure_mono hBb), hB⟩
  have hcover : D ⊆ a ∪ A ∪ B := by
    rw [union_assoc, ← hAB, union_left_comm, ← h]
    exact fun z hz ↦ (em (z ∈ c)).imp_right fun hzc ↦ ⟨hz, hzc⟩
  have hD' : A ∪ B ⊆ D := hAB ▸ union_subset hcD (subset_union_right.trans (h ▸ sdiff_subset))
  obtain ⟨z, hzD, hz₁, hz₂⟩ := isPreconnected_closed_iff.1 hD _ _ isClosed_closure isClosed_closure
    (hcover.trans (union_subset_union subset_closure subset_closure))
    ⟨y, hD' (Or.inl hy), subset_closure (Or.inr hy)⟩ ⟨x, hD' (Or.inr hx), subset_closure hx⟩
  exact (hcover hzD).elim (disjoint_left.1 h₂ · hz₂) (disjoint_left.1 h₁ hz₁)

/-- Let `c` be a preconnected subset of a preconnected space, and let `cᶜ` be the union of two sets
`a` and `b`, neither of which meets the closure of the other. Then `c ∪ b` is preconnected. -/
theorem union_of_compl_eq_union [PreconnectedSpace X] (hc : IsPreconnected c) (h : cᶜ = a ∪ b)
    (ha : Disjoint (closure a) b) (hb : Disjoint a (closure b)) : IsPreconnected (c ∪ b) :=
  isPreconnected_univ.union_of_sdiff_eq_union hc (subset_univ c) (compl_eq_univ_sdiff c ▸ h) ha hb

/-- If `s` is a preconnected subset of a preconnected set `D`, then removing from `D` a connected
component of `D \ s` leaves a preconnected set. -/
theorem sdiff_connectedComponentIn_sdiff (hD : IsPreconnected D) (hs : IsPreconnected s)
    (hsD : s ⊆ D) (x : X) : IsPreconnected (D \ _root_.connectedComponentIn (D \ s) x) := by
  by_cases hx : x ∈ D \ s
  swap
  · rwa [connectedComponentIn_eq_empty hx, sdiff_empty]
  set c := _root_.connectedComponentIn (D \ s) x
  have hcs : c ⊆ D \ s := connectedComponentIn_subset _ _
  have hsc : s ⊆ D \ c := fun z hz ↦ ⟨hsD hz, fun hzc ↦ (hcs hzc).2 hz⟩
  refine hs.of_forall_not_separated hsc fun A B hAB hA hB hsA _ ⟨y, hy⟩ ↦ ?_
  -- Then `c ∪ B` is a preconnected subset of `D \ s`, so it lies in the component `c`.
  have hBc : B ⊆ D \ c := hAB ▸ subset_union_right
  have hunion : IsPreconnected (c ∪ B) :=
    hD.union_of_sdiff_eq_union isPreconnected_connectedComponentIn (hcs.trans sdiff_subset) hAB hA
      hB
  have hle : c ∪ B ⊆ c := hunion.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn hx))
    (union_subset hcs fun z hz ↦ ⟨(hBc hz).1, fun hzs ↦
      disjoint_left.1 hA (subset_closure (hsA hzs)) hz⟩)
  exact (hBc hy).2 (hle (Or.inr hy))

/-- In a preconnected space, the complement of a connected component of the complement of a
preconnected set is preconnected. -/
theorem compl_connectedComponentIn_compl [PreconnectedSpace X] (hs : IsPreconnected s) (x : X) :
    IsPreconnected (_root_.connectedComponentIn sᶜ x)ᶜ := by
  simpa only [compl_eq_univ_sdiff] using
    isPreconnected_univ.sdiff_connectedComponentIn_sdiff hs (subset_univ s) x

end IsPreconnected
