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

/-- Let `c` be a preconnected subset of a preconnected set `D`, and let `D \ c` be the union of two
sets `a` and `b`, neither of which meets the closure of the other. Then `c ∪ b` is preconnected. -/
theorem union_of_sdiff_eq_union (hD : IsPreconnected D) (hc : IsPreconnected c) (hcD : c ⊆ D)
    (h : D \ c = a ∪ b) (ha : Disjoint (closure a) b) (hb : Disjoint a (closure b)) :
    IsPreconnected (c ∪ b) := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hsub huv
  -- By symmetry, `c` lies in `u`.
  wlog hcu : c ⊆ u generalizing u v
  · have hcv : c ⊆ v := (isPreconnected_iff_subset_of_disjoint.1 hc u v hu hv
      (subset_union_left.trans hsub)
      (subset_empty_iff.1 (huv ▸ inter_subset_inter_left _ subset_union_left))).resolve_left hcu
    exact (this v u hv hu (union_comm u v ▸ hsub) (inter_comm u v ▸ huv) hcv).symm
  by_contra! hne
  obtain ⟨⟨x, hx, hxu⟩, ⟨y, hy, hyv⟩⟩ := hne.imp not_subset.1 not_subset.1
  -- Then `(c ∪ b) ∩ v ⊆ b` and `a ∪ (c ∪ b) ∩ u` are separated, nonempty and cover `D`.
  have hdisj : ∀ z ∈ c ∪ b, z ∈ u → z ∉ v := fun z hz hzu hzv ↦ huv.subset ⟨hz, hzu, hzv⟩
  have hvb : (c ∪ b) ∩ v ⊆ b := fun z hz ↦ hz.1.resolve_left fun hzc ↦ hdisj z hz.1 (hcu hzc) hz.2
  have hvu : Disjoint ((c ∪ b) ∩ v) u := disjoint_left.2 fun z hz hzu ↦ hdisj z hz.1 hzu hz.2
  have huv' : Disjoint v ((c ∪ b) ∩ u) := disjoint_left.2 fun z hzv hz ↦ hdisj z hz.1 hz.2 hzv
  have h₁ : Disjoint (closure ((c ∪ b) ∩ v)) (a ∪ (c ∪ b) ∩ u) :=
    disjoint_union_right.2 ⟨hb.symm.mono_left (closure_mono hvb),
      (hvu.closure_left hu).mono_right inter_subset_right⟩
  have h₂ : Disjoint ((c ∪ b) ∩ v) (closure (a ∪ (c ∪ b) ∩ u)) := by
    rw [closure_union]
    exact disjoint_union_right.2 ⟨ha.symm.mono_left hvb,
      (huv'.closure_right hv).mono_left inter_subset_right⟩
  have hcover : D ⊆ (c ∪ b) ∩ v ∪ (a ∪ (c ∪ b) ∩ u) := fun z hz ↦ by
    have : z ∈ c ∨ z ∈ a ∪ b := (em (z ∈ c)).imp_right fun hzc ↦ h ▸ ⟨hz, hzc⟩
    have := @hsub z
    grind
  have hbD : c ∪ b ⊆ D := union_subset hcD (subset_union_right.trans (h ▸ sdiff_subset))
  obtain ⟨z, hzD, hz₁, hz₂⟩ := isPreconnected_closed_iff.1 hD _ _ isClosed_closure isClosed_closure
    (hcover.trans (union_subset_union subset_closure subset_closure))
    ⟨x, hbD hx, subset_closure ⟨hx, (hsub hx).resolve_left hxu⟩⟩
    ⟨y, hbD hy, subset_closure (Or.inr ⟨hy, (hsub hy).resolve_right hyv⟩)⟩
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
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hsub huv
  -- By symmetry, `s` lies in `u`.
  wlog hsu : s ⊆ u generalizing u v
  · have hsv : s ⊆ v := (isPreconnected_iff_subset_of_disjoint.1 hs u v hu hv (hsc.trans hsub)
      (subset_empty_iff.1 (huv ▸ inter_subset_inter_left _ hsc))).resolve_left hsu
    exact (this v u hv hu (union_comm u v ▸ hsub) (inter_comm u v ▸ huv) hsv).symm
  -- Then `c ∪ (D \ c) ∩ v` is a preconnected subset of `D \ s`, so it lies in the component `c`.
  have hdisj : ∀ z ∈ D \ c, z ∈ u → z ∉ v := fun z hz hzu hzv ↦ huv.subset ⟨hz, hzu, hzv⟩
  have huv' : Disjoint ((D \ c) ∩ u) v := disjoint_left.2 fun z hz hzv ↦ hdisj z hz.1 hz.2 hzv
  have hvu : Disjoint u ((D \ c) ∩ v) := disjoint_left.2 fun z hzu hz ↦ hdisj z hz.1 hzu hz.2
  have hunion : IsPreconnected (c ∪ (D \ c) ∩ v) :=
    hD.union_of_sdiff_eq_union isPreconnected_connectedComponentIn (hcs.trans sdiff_subset)
      (a := (D \ c) ∩ u) (by rw [← inter_union_distrib_left, inter_eq_left.2 hsub])
      ((huv'.closure_left hv).mono_right inter_subset_right)
      ((hvu.closure_right hu).mono_left inter_subset_right)
  have hle : c ∪ (D \ c) ∩ v ⊆ c := hunion.subset_connectedComponentIn
    (Or.inl (mem_connectedComponentIn hx))
    (union_subset hcs fun z hz ↦ ⟨hz.1.1, fun hzs ↦ hdisj z hz.1 (hsu hzs) hz.2⟩)
  exact Or.inl fun z hz ↦ (hsub hz).resolve_right fun hzv ↦ hz.2 (hle (Or.inr ⟨hz, hzv⟩))

/-- In a preconnected space, the complement of a connected component of the complement of a
preconnected set is preconnected. -/
theorem compl_connectedComponentIn_compl [PreconnectedSpace X] (hs : IsPreconnected s) (x : X) :
    IsPreconnected (_root_.connectedComponentIn sᶜ x)ᶜ := by
  simpa only [compl_eq_univ_sdiff] using
    isPreconnected_univ.sdiff_connectedComponentIn_sdiff hs (subset_univ s) x

end IsPreconnected
