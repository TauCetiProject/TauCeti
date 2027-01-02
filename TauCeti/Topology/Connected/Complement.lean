/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

public import Mathlib.Topology.Connected.Clopen
import TauCeti.Topology.Connected.Clopen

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
`IsPreconnected.union_of_compl_eq_union` for a preconnected space). The set that cuts need not be
preconnected if it is the union of two disjoint preconnected sets with preconnected complements:
together with one of the two sides, provided that this side is nonempty, it is again preconnected
(`IsPreconnected.compl_of_compl_union_eq_union`). If a preconnected set cuts a space into two
separated sets, and a subset of each of them has a preconnected complement, then the union of the
two subsets has a preconnected complement (`IsPreconnected.compl_union_of_compl_eq_union`).

It also follows that, in a preconnected space, the complement of an open set `u` is preconnected as
soon as some preconnected subset of it has a closure containing the frontier of `u`
(`IsPreconnected.compl_of_frontier_subset_closure`). In particular, an open set with preconnected
frontier has a preconnected complement (`IsOpen.isPreconnected_compl_of_isPreconnected_frontier`).

## References

* K. Kuratowski, _Topology_, Volume II, Academic Press, 1968: §46, II, Theorem 4 and §46, III,
  Theorem 5
* R. Khanfir and B. Seguin, _Flimsy Spaces_, arXiv:2511.17745v1, 2025: Lemma 3.7, for the case of
  two points in `IsPreconnected.compl_of_compl_union_eq_union`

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

/-- Let `s` and `t` be disjoint preconnected sets whose complements are preconnected, and let
`(s ∪ t)ᶜ` be the union of two sets `a` and `b`, neither of which meets the closure of the other. If
`a` is nonempty, then `bᶜ`, which is the union of `a`, `s` and `t`, is preconnected. -/
theorem compl_of_compl_union_eq_union {t : Set X} (hs : IsPreconnected s) (ht : IsPreconnected t)
    (hst : Disjoint s t) (hs' : IsPreconnected sᶜ) (ht' : IsPreconnected tᶜ)
    (h : (s ∪ t)ᶜ = a ∪ b) (hab : Disjoint (closure a) b) (hba : Disjoint a (closure b))
    (ha : a.Nonempty) : IsPreconnected bᶜ := by
  have hsa : IsPreconnected (s ∪ a) := ht'.union_of_sdiff_eq_union hs hst.subset_compl_right
    (by ext z; have := Set.ext_iff.1 h z; grind) hba.symm hab.symm
  have hta : IsPreconnected (t ∪ a) := hs'.union_of_sdiff_eq_union ht hst.subset_compl_left
    (by ext z; have := Set.ext_iff.1 h z; grind) hba.symm hab.symm
  have hb : bᶜ = (s ∪ a) ∪ (t ∪ a) := by
    have hd := disjoint_left.1 (hab.mono_left subset_closure)
    ext z
    have := Set.ext_iff.1 h z
    grind
  rw [hb]
  exact hsa.union' (ha.mono (subset_inter subset_union_right subset_union_right)) hta

/-- Let the complement of a preconnected set `c` be the union of two sets `u` and `v`, neither of
which meets the closure of the other. If two sets `s ⊆ u` and `t ⊆ v` have preconnected complements,
then so does their union. -/
theorem compl_union_of_compl_eq_union {t u v : Set X} (hc : IsPreconnected c)
    (h : cᶜ = u ∪ v) (huv : Disjoint (closure u) v) (hvu : Disjoint u (closure v)) (hsu : s ⊆ u)
    (htv : t ⊆ v) (hs : IsPreconnected sᶜ) (ht : IsPreconnected tᶜ) : IsPreconnected (s ∪ t)ᶜ := by
  have key {a b r : Set X} (h : cᶜ = a ∪ b) (hab : Disjoint (closure a) b)
      (hba : Disjoint a (closure b)) (hra : r ⊆ a) (hr : IsPreconnected rᶜ) :
      IsPreconnected (c ∪ a \ r) := by
    have hd := disjoint_left.1 (hab.mono_left subset_closure)
    refine hr.union_of_sdiff_eq_union (a := b) hc ?_ ?_ (hba.symm.mono_right sdiff_subset)
      (hab.symm.mono_right (closure_mono sdiff_subset))
    · exact subset_compl_comm.1 (hra.trans (subset_union_left.trans h.ge))
    · ext z
      have := Set.ext_iff.1 h z
      grind
  have hst : (s ∪ t)ᶜ = (c ∪ u \ s) ∪ (c ∪ v \ t) := by
    have hd := disjoint_left.1 (huv.mono_left subset_closure)
    ext z
    have := Set.ext_iff.1 h z
    grind
  obtain rfl | hcn := c.eq_empty_or_nonempty
  · -- The preconnected set `sᶜ` lies in the union of the closures of `u \ s` and `v`, which do not
    -- meet on it, so it lies in one of them.
    have huv' := disjoint_right.1 (huv.mono_left (closure_mono (sdiff_subset (t := s))))
    have hvu' := disjoint_left.1 hvu
    have hcov (z : X) (hz : z ∉ s) : z ∈ u \ s ∨ z ∈ v := by
      have := Set.ext_iff.1 h z
      grind
    obtain hsub | hsub := isPreconnected_iff_subset_of_disjoint_closed.1 hs (closure (u \ s))
      (closure v) isClosed_closure isClosed_closure
      (fun z hz ↦ (hcov z hz).imp (subset_closure ·) (subset_closure ·))
      (eq_empty_of_forall_notMem fun z ⟨hz, hzu, hzv⟩ ↦
        (hcov z hz).elim (fun hz ↦ hvu' hz.1 hzv) fun hz ↦ huv' hz hzu)
    · have hts : t ⊆ s := fun z hz ↦ by_contra fun hzs ↦ huv' (htv hz) (hsub hzs)
      rwa [union_eq_self_of_subset_right hts]
    · have hus : u \ s = ∅ := eq_empty_of_forall_notMem fun z hz ↦ hvu' hz.1 (hsub hz.2)
      simpa [hst, hus] using key (union_comm u v ▸ h) hvu.symm huv.symm htv ht
  · exact hst ▸ (key h huv hvu hsu hs).union' (hcn.mono (subset_inter subset_union_left
      subset_union_left)) (key (union_comm u v ▸ h) hvu.symm huv.symm htv ht)

/-- In a preconnected space, let `u` be an open set and `t` a preconnected set disjoint from `u`
whose closure contains the frontier of `u`. Then the complement of `u` is preconnected. -/
theorem compl_of_frontier_subset_closure [PreconnectedSpace X] {u t : Set X}
    (ht : IsPreconnected t) (hu : IsOpen u) (hut : Disjoint u t) (h : frontier u ⊆ closure t) :
    IsPreconnected uᶜ := by
  -- The complement of `closure t` consists of the separated sets `u` and `(u ∪ closure t)ᶜ`.
  have hd : Disjoint u (closure t) := hut.closure_right hu
  have hu' : closure u ⊆ u ∪ closure t :=
    closure_eq_self_union_frontier u ▸ union_subset_union_right u h
  have key := ht.closure.union_of_compl_eq_union (a := u) (b := (u ∪ closure t)ᶜ) (by grind)
    (disjoint_compl_right.mono_left hu')
    ((disjoint_compl_right.mono_left subset_union_left).closure_right hu)
  convert key using 1
  grind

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

/-- **An open set with preconnected frontier has preconnected complement**, in a preconnected
space.

Openness is needed: in `ℝ` the frontier of `{0}` is `{0}`, while `{0}ᶜ` is disconnected. -/
theorem IsOpen.isPreconnected_compl_of_isPreconnected_frontier [PreconnectedSpace X] {U : Set X}
    (hU : IsOpen U) (hf : IsPreconnected (frontier U)) : IsPreconnected Uᶜ :=
  hf.compl_of_frontier_subset_closure hU (disjoint_frontier_iff_isOpen.2 hU).symm subset_closure
