/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.LocallyPathConnected
import TauCeti.Topology.Connected.Complement

/-!
# Sets that separate two points

A set `s` separates two points `p` and `q` of a topological space if its complement splits into two
parts, one containing `p` and the other containing `q`, such that neither part meets the closure of
the other. Equivalently, `p` and `q` lie outside `s` and some clopen subset of the subspace `sᶜ`
contains `p` and not `q`.

Separated points lie in different connected components of `sᶜ`. The converse holds if the space of
components of the subspace `sᶜ` is totally separated, for instance if the components are open in
`sᶜ`, as they are if `s` is a closed set in a locally connected space. It fails in general: a
component is contained in the intersection of the clopen sets containing it, and can be smaller.

## Main definitions

* `Set.Separates s p q`: the set `s` separates the points `p` and `q`.

## Main results

* `Set.separates_iff_exists_isClopen`: separation in terms of clopen subsets of the complement.
* `IsClosed.separates_iff_exists_isOpen`: a closed set separates two points if and only if its
  complement is the union of two disjoint open sets, each containing one of the points.
* `IsClosed.isOpen_setOf_separates`: the points that a closed set separates from a given point form
  an open set.
* `Set.Separates.separates_or_separates`: if a set separates `p` from `q`, it separates every point
  outside it from `p` or from `q`.
* `Set.Separates.preimage`: separation pulls back along continuous maps.
* `IsClosedMap.separates_of_preimage`: separation descends along surjective closed maps with
  preconnected fibres; only the fibres over the points outside the separating set matter.
* `Set.Separates.inter_nonempty`: a preconnected set containing two points meets every set that
  separates them.
* `Set.Separates.not_specializes`: a point that a set separates from `p` does not lie in the closure
  of `{p}`.
* `IsPreconnected.setOf_separates_subset`: a preconnected set containing two points contains every
  point that separates them.
* `IsPreconnected.subset_left_of_subset_union_of_disjoint_closure`: a preconnected subset of the
  union of two separated sets lies in the one that it meets.
* `IsPreconnected.union_subset_of_compl_eq_union`: comparison of the sides of two sets that cut a
  preconnected space.
* `IsPreconnected.compl_union_of_compl_eq_union`: if a preconnected set cuts the space into two
  separated sets, and a subset of each of them has a preconnected complement, then the union of the
  two subsets has a preconnected complement.
* `TauCeti.not_isPreconnected_compl_iff_exists_separates`: the complement of a set is not
  preconnected if and only if the set separates some two points.
* `Set.separates_iff_notMem_connectedComponentIn`: if the space of components of the complement of a
  set is totally separated, the set separates two points outside it if and only if they lie in
  different components of its complement;
  `IsClosed.separates_iff_notMem_connectedComponentIn` is the case of a closed set in a locally
  connected space.
* `Set.Separates.not_joinedIn`: no path in the complement of a set joins two points that the set
  separates.
* `Set.separates_iff_not_joinedIn`: if the complement of a set is locally path-connected, the set
  separates two points outside it if and only if no path in its complement joins them;
  `IsClosed.separates_iff_not_joinedIn` is the case of a closed set in a locally path-connected
  space.
-/

public section

open Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s t c : Set X} {p q x : X}

namespace Set

/-- The set `s` separates the points `p` and `q` if `sᶜ` is the union of a set containing `p` and a
set containing `q`, neither of which meets the closure of the other. -/
def Separates (s : Set X) (p q : X) : Prop :=
  ∃ u v : Set X, p ∈ u ∧ q ∈ v ∧ u ∪ v = sᶜ ∧ Disjoint (closure u) v ∧ Disjoint u (closure v)

/-- The defining characterization of separation. -/
theorem separates_def : s.Separates p q ↔
    ∃ u v : Set X, p ∈ u ∧ q ∈ v ∧ u ∪ v = sᶜ ∧ Disjoint (closure u) v ∧ Disjoint u (closure v) :=
  Iff.rfl

/-- A set separates two points if and only if they lie outside it and some clopen subset of its
complement contains the first point and not the second. -/
theorem separates_iff_exists_isClopen : s.Separates p q ↔
    ∃ (hp : p ∈ sᶜ) (hq : q ∈ sᶜ) (a : Set ↥sᶜ), IsClopen a ∧ ⟨p, hp⟩ ∈ a ∧ ⟨q, hq⟩ ∉ a := by
  constructor
  · rintro ⟨u, v, hp, hq, huv, hu, hv⟩
    have key {a b : Set X} (hab : a ∪ b = sᶜ) (h : Disjoint (closure a) b) :
        IsClosed ((↑) ⁻¹' a : Set ↥sᶜ) :=
      isClosed_preimage_val.2 fun x ⟨hx, hxa⟩ ↦ (hab.ge hx).resolve_right <|
        h.notMem_of_mem_left (closure_mono inter_subset_right hxa)
    have huv' : ((↑) ⁻¹' v : Set ↥sᶜ) = ((↑) ⁻¹' u)ᶜ :=
      preimage_subtypeVal_eq_compl (union_comm u v ▸ huv.ge)
        (by rw [(hu.mono_left subset_closure).symm.inter_eq, inter_empty])
    exact ⟨huv.le (.inl hp), huv.le (.inr hq), Subtype.val ⁻¹' u,
      ⟨key huv hu, isClosed_compl_iff.1 <| huv' ▸ key (union_comm u v ▸ huv) hv.symm⟩, hp,
      fun h ↦ hu.notMem_of_mem_right hq (subset_closure h)⟩
  · rintro ⟨hp, hq, a, ha, hpa, hqa⟩
    have key {b : Set ↥sᶜ} (hb : IsClosed b) :
        Disjoint (closure ((↑) '' b : Set X)) ((↑) '' bᶜ) := by
      rw [disjoint_right]
      rintro _ ⟨x, hx, rfl⟩ h
      exact hx (hb.closure_subset (closure_subtype.2 h))
    refine ⟨(↑) '' a, (↑) '' aᶜ, mem_image_of_mem _ hpa, mem_image_of_mem _ (mem_compl hqa), ?_,
      key ha.isClosed, ?_⟩
    · rw [image_union_image_compl_eq_range, Subtype.range_coe]
    · simpa only [compl_compl] using (key ha.compl.isClosed).symm

namespace Separates

/-- A set separating two points does not contain the first one. -/
@[grind →]
theorem notMem_left (h : s.Separates p q) : p ∉ s :=
  (separates_iff_exists_isClopen.1 h).1

/-- Separation is symmetric in the two points. -/
@[symm]
protected theorem symm (h : s.Separates p q) : s.Separates q p := by
  obtain ⟨u, v, hp, hq, huv, hu, hv⟩ := h
  exact ⟨v, u, hq, hp, union_comm u v ▸ huv, hv.symm, hu.symm⟩

/-- A set separating two points does not contain the second one. -/
@[grind →]
theorem notMem_right (h : s.Separates p q) : q ∉ s :=
  h.symm.notMem_left

/-- Separated points are distinct. -/
@[grind →]
protected theorem ne (h : s.Separates p q) : p ≠ q := by
  rintro rfl
  obtain ⟨_, _, _, _, hp, hp'⟩ := separates_iff_exists_isClopen.1 h
  exact hp' hp

/-- A set separating two points still separates them when it is enlarged without reaching either
point. -/
protected theorem mono (h : s.Separates p q) (hst : s ⊆ t) (hp : p ∉ t) (hq : q ∉ t) :
    t.Separates p q := by
  obtain ⟨_, _, a, ha, hpa, hqa⟩ := separates_iff_exists_isClopen.1 h
  exact separates_iff_exists_isClopen.2
    ⟨hp, hq, _, ha.preimage (continuous_inclusion (compl_subset_compl.2 hst)), hpa, hqa⟩

/-- If a set separates `p` from `q`, then it separates every point outside it from `p` or from
`q`. -/
theorem separates_or_separates (h : s.Separates p q) (hx : x ∉ s) :
    s.Separates p x ∨ s.Separates x q := by
  obtain ⟨u, v, hp, hq, huv, hu, hv⟩ := separates_def.1 h
  rcases huv.ge hx with hxu | hxv
  · exact .inr (separates_def.2 ⟨u, v, hxu, hq, huv, hu, hv⟩)
  · exact .inl (separates_def.2 ⟨u, v, hp, hxv, huv, hu, hv⟩)

/-- Separation pulls back along a map `f`: if `t` separates `f p` and `f q`, then `f ⁻¹' t`
separates `p` and `q`. It is enough that `f` is continuous on the complement of `f ⁻¹' t`. For the
inclusion of a subspace, this says that separation in a space gives separation in the subspace. -/
protected theorem preimage {f : X → Y} {t : Set Y} (h : t.Separates (f p) (f q))
    (hf : ContinuousOn f (f ⁻¹' t)ᶜ) : (f ⁻¹' t).Separates p q := by
  obtain ⟨hp, hq, a, ha, hpa, hqa⟩ := separates_iff_exists_isClopen.1 h
  have hm : MapsTo f (f ⁻¹' t)ᶜ tᶜ := fun _ hx ↦ hx
  exact separates_iff_exists_isClopen.2
    ⟨hp, hq, hm.restrict ⁻¹' a, ha.preimage (hf.mapsToRestrict hm), hpa, hqa⟩

/-- Points separated by `s` lie in different connected components of `sᶜ`. -/
theorem notMem_connectedComponentIn (h : s.Separates p q) : q ∉ connectedComponentIn sᶜ p := by
  obtain ⟨hp, hq, a, ha, hpa, hqa⟩ := separates_iff_exists_isClopen.1 h
  rw [connectedComponentIn_eq_image hp]
  rintro ⟨x, hx, rfl⟩
  exact hqa (ha.connectedComponent_subset hpa hx)

/-- A preconnected set containing two points meets every set that separates them. -/
theorem inter_nonempty (h : s.Separates p q) (hc : IsPreconnected c) (hp : p ∈ c) (hq : q ∈ c) :
    (c ∩ s).Nonempty := by
  by_contra hcs
  have hcs' : c ⊆ sᶜ := fun x hx hxs ↦ hcs ⟨x, hx, hxs⟩
  exact h.notMem_connectedComponentIn (hc.subset_connectedComponentIn hp hcs' hq)

/-- No path in the complement of `s` joins two points that `s` separates. -/
theorem not_joinedIn (h : s.Separates p q) : ¬ JoinedIn sᶜ p q := by
  rintro ⟨γ, hγ⟩
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := h.inter_nonempty (isPreconnected_range γ.continuous)
    γ.source_mem_range γ.target_mem_range
  exact hγ t ht

/-- If a set separates `p` from `q`, then `q` does not lie in the closure of `{p}`. -/
theorem not_specializes (h : s.Separates p q) : ¬ p ⤳ q :=
  fun hpq ↦ h.not_joinedIn (hpq.joinedIn h.notMem_left h.notMem_right)

end Separates

/-- A preconnected set containing two points contains every point that separates them. -/
theorem _root_.IsPreconnected.setOf_separates_subset (hc : IsPreconnected c) (hp : p ∈ c)
    (hq : q ∈ c) : {z | z = p ∨ z = q ∨ ({z} : Set X).Separates p q} ⊆ c := by
  rintro z (rfl | rfl | hz)
  · exact hp
  · exact hq
  · exact inter_singleton_nonempty.1 (hz.inter_nonempty hc hp hq)

/-- Separation is symmetric in the two points. -/
theorem separates_comm : s.Separates p q ↔ s.Separates q p :=
  ⟨.symm, .symm⟩

/-- No set separates a point from itself. -/
@[simp]
theorem not_separates_self : ¬ s.Separates p p :=
  fun h ↦ h.ne rfl

/-- If the space of connected components of the subspace `sᶜ` is totally separated, then `s`
separates two points outside it if and only if they lie in different connected components of `sᶜ`.
The hypothesis holds if the components are open in `sᶜ`, for instance if `sᶜ` is locally
connected. -/
theorem separates_iff_notMem_connectedComponentIn
    [TotallySeparatedSpace (ConnectedComponents ↥sᶜ)] (hp : p ∉ s) (hq : q ∉ s) :
    s.Separates p q ↔ q ∉ connectedComponentIn sᶜ p := by
  refine ⟨fun h ↦ h.notMem_connectedComponentIn, fun h ↦ ?_⟩
  have hne : ConnectedComponents.mk (⟨p, hp⟩ : ↥sᶜ) ≠ ConnectedComponents.mk ⟨q, hq⟩ := by
    intro h'
    rw [connectedComponentIn_eq_image hp] at h
    exact h (mem_image_of_mem _ (ConnectedComponents.coe_eq_coe'.1 h'.symm))
  obtain ⟨a, ha, hpa, hqa⟩ := exists_isClopen_of_totally_separated hne
  exact separates_iff_exists_isClopen.2
    ⟨hp, hq, _, ha.preimage ConnectedComponents.continuous_coe, hpa, hqa⟩

/-- If the subspace `sᶜ` is locally path-connected, then `s` separates two points outside it if and
only if no path in `sᶜ` joins them. -/
theorem separates_iff_not_joinedIn [LocallyPathConnectedSpace ↥sᶜ] (hp : p ∉ s) (hq : q ∉ s) :
    s.Separates p q ↔ ¬ JoinedIn sᶜ p q :=
  ⟨Separates.not_joinedIn, fun h ↦ separates_iff_exists_isClopen.2
    ⟨hp, hq, _, .pathComponent ⟨p, hp⟩, mem_pathComponent_self _,
      fun h' ↦ h ((joinedIn_iff_joined hp hq).2 (mem_pathComponent_iff.1 h'))⟩⟩

end Set

/-- If a preconnected set lies in the union of two sets `u` and `v`, neither of which meets the
closure of the other, and meets `u`, then it lies in `u`. -/
theorem IsPreconnected.subset_left_of_subset_union_of_disjoint_closure {u v : Set X}
    (hs : IsPreconnected s) (huv : Disjoint (closure u) v) (hvu : Disjoint u (closure v))
    (hsuv : s ⊆ u ∪ v) (hsu : (s ∩ u).Nonempty) : s ⊆ u := by
  obtain ⟨p, hps, hpu⟩ := hsu
  refine fun q hq ↦ (hsuv hq).resolve_right fun hqv ↦ ?_
  have h : (u ∪ v)ᶜ.Separates p q := ⟨u, v, hpu, hqv, (compl_compl _).symm, huv, hvu⟩
  obtain ⟨x, hxs, hx⟩ := h.inter_nonempty hs hps hq
  exact hx (hsuv hxs)

/-- Separation descends along a surjective closed map `f` with preconnected fibres: if `f ⁻¹' t`
separates `p` and `q`, then `t` separates `f p` and `f q`. Instead of surjectivity and preconnected
fibres everywhere, it is enough that the fibres over the points outside `t` are nonempty and
preconnected. No continuity is needed; for continuous maps `Set.Separates.preimage` is the
converse. -/
theorem IsClosedMap.separates_of_preimage {f : X → Y} {t : Set Y} (hf : IsClosedMap f)
    (hfib : ∀ y ∉ t, IsPreconnected (f ⁻¹' {y})) (ht : tᶜ ⊆ range f)
    (h : (f ⁻¹' t).Separates p q) : t.Separates (f p) (f q) := by
  -- if the closure of one side meets the other side after applying `f`, then so it does before
  have key {u v : Set X} (huv : u ∪ v = (f ⁻¹' t)ᶜ) (hu : Disjoint (closure u) v)
      (hv : Disjoint u (closure v)) : Disjoint (closure (f '' u)) (f '' v) := by
    rw [disjoint_right]
    rintro _ ⟨b, hb, rfl⟩ hbu
    obtain ⟨a, ha, hab⟩ := hf.closure_image_subset u hbu
    have hbt : f b ∉ t := huv.le (.inr hb)
    have hsub : f ⁻¹' {f b} ⊆ v ∪ u := by
      rw [union_comm, huv, ← preimage_compl]
      exact preimage_mono (singleton_subset_iff.2 hbt)
    exact hu.notMem_of_mem_left ha <|
      (hfib _ hbt).subset_left_of_subset_union_of_disjoint_closure hv.symm hu.symm hsub
        ⟨b, rfl, hb⟩ hab
  obtain ⟨u, v, hp, hq, huv, hu, hv⟩ := h
  refine ⟨f '' u, f '' v, mem_image_of_mem f hp, mem_image_of_mem f hq, ?_, key huv hu hv,
    (key (union_comm u v ▸ huv) hv.symm hu.symm).symm⟩
  rw [← image_union, huv, ← preimage_compl, image_preimage_eq_of_subset ht]

/-- **Comparison of sides.** In a preconnected space let the complement of a preconnected set `c` be
the union of two sets `a` and `b`, neither of which meets the closure of the other, and let the
complement of a set `c'` be the union of two such sets `a'` and `b'`. If `c'` lies in `a`, and
`c ∪ b` meets `b'`, then `c ∪ b` lies in `b'`. -/
theorem IsPreconnected.union_subset_of_compl_eq_union [PreconnectedSpace X] {a b a' b' c' : Set X}
    (hc : IsPreconnected c) (h : cᶜ = a ∪ b) (hab : Disjoint (closure a) b)
    (hba : Disjoint a (closure b)) (h' : c'ᶜ = a' ∪ b') (hab' : Disjoint (closure a') b')
    (hba' : Disjoint a' (closure b')) (hc' : c' ⊆ a) (hne : ((c ∪ b) ∩ b').Nonempty) :
    c ∪ b ⊆ b' := by
  refine (hc.union_of_compl_eq_union h hab hba).subset_left_of_subset_union_of_disjoint_closure
    hba'.symm hab'.symm ?_ hne
  rw [union_comm b' a', ← h', subset_compl_comm, compl_union, h]
  exact fun x hx ↦ ⟨.inl (hc' hx), hba.notMem_of_mem_left (hc' hx) ∘ (subset_closure ·)⟩

/-- Let the complement of a preconnected set `c` be the union of two sets `u` and `v`, neither of
which meets the closure of the other. If two sets `s ⊆ u` and `t ⊆ v` have preconnected complements,
then so does their union. -/
theorem IsPreconnected.compl_union_of_compl_eq_union {u v : Set X} (hc : IsPreconnected c)
    (h : cᶜ = u ∪ v) (huv : Disjoint (closure u) v) (hvu : Disjoint u (closure v)) (hsu : s ⊆ u)
    (htv : t ⊆ v) (hs : IsPreconnected sᶜ) (ht : IsPreconnected tᶜ) : IsPreconnected (s ∪ t)ᶜ := by
  have key {a b r : Set X} (h : cᶜ = a ∪ b) (hab : Disjoint (closure a) b)
      (hba : Disjoint a (closure b)) (hra : r ⊆ a) (hr : IsPreconnected rᶜ) :
      IsPreconnected (c ∪ a \ r) := by
    have hd := hab.mono_left subset_closure
    refine hr.union_of_sdiff_eq_union (a := b) hc ?_ ?_ (hba.symm.mono_right sdiff_subset)
      (hab.symm.mono_right (closure_mono sdiff_subset))
    · exact subset_compl_comm.1 (hra.trans (subset_union_left.trans h.ge))
    · rw [← compl_compl c, compl_sdiff_compl, h, union_sdiff_distrib, union_comm,
        (hd.mono_left hra).symm.sdiff_eq_left]
  have hst : (s ∪ t)ᶜ = (c ∪ u \ s) ∪ (c ∪ v \ t) := by
    have hd := disjoint_left.1 (huv.mono_left subset_closure)
    ext z
    have := Set.ext_iff.1 h z
    grind
  obtain rfl | hcn := c.eq_empty_or_nonempty
  · -- The preconnected set `sᶜ` is the union of the separated sets `u \ s` and `v`.
    obtain hus | hus := (u \ s).eq_empty_or_nonempty
    · simpa [hst, hus] using key (union_comm u v ▸ h) hvu.symm huv.symm htv ht
    · have hsub : sᶜ ⊆ u \ s := hs.subset_left_of_subset_union_of_disjoint_closure (v := v)
        (huv.mono_left (closure_mono sdiff_subset)) (hvu.mono_left sdiff_subset)
        (fun z hz ↦ (h.le (notMem_empty z)).imp_left (⟨·, hz⟩))
        (hus.mono fun z (hz : z ∈ u \ s) ↦ ⟨hz.2, hz⟩)
      have ht' : t ⊆ s := disjoint_compl_left_iff_subset.1 <|
        huv.mono ((hsub.trans sdiff_subset).trans subset_closure) htv
      rwa [union_eq_self_of_subset_right ht']
  · exact hst ▸ (key h huv hvu hsu hs).union' (hcn.mono (subset_inter subset_union_left
      subset_union_left)) (key (union_comm u v ▸ h) hvu.symm huv.symm htv ht)

/-- Separation is invariant under homeomorphisms. -/
@[simp]
theorem Homeomorph.separates_image_iff (e : X ≃ₜ Y) :
    (e '' s).Separates (e p) (e q) ↔ s.Separates p q := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [e.preimage_image] using h.preimage e.continuous.continuousOn
  · rw [e.image_eq_preimage_symm]
    exact Set.Separates.preimage (by simpa using h) e.symm.continuous.continuousOn

/-- A closed set separates two points if and only if its complement is the union of two disjoint
open sets, one containing the first point and the other the second. -/
theorem IsClosed.separates_iff_exists_isOpen (hs : IsClosed s) : s.Separates p q ↔
    ∃ u v : Set X, IsOpen u ∧ IsOpen v ∧ Disjoint u v ∧ u ∪ v = sᶜ ∧ p ∈ u ∧ q ∈ v := by
  constructor
  · rw [Set.separates_iff_exists_isClopen]
    rintro ⟨hp, hq, a, ha, hpa, hqa⟩
    have h := hs.isOpen_compl.isOpenMap_subtypeVal
    exact ⟨(↑) '' a, (↑) '' aᶜ, h _ ha.isOpen, h _ ha.compl.isOpen,
      (disjoint_image_iff Subtype.val_injective).2 disjoint_compl_right,
      by rw [image_union_image_compl_eq_range, Subtype.range_coe],
      mem_image_of_mem _ hpa, mem_image_of_mem _ (mem_compl hqa)⟩
  · rintro ⟨u, v, hu, hv, huv, h, hp, hq⟩
    exact ⟨u, v, hp, hq, h, huv.closure_left hv, huv.closure_right hu⟩

/-- The points that a closed set separates from a given point form an open set. -/
theorem IsClosed.isOpen_setOf_separates (hs : IsClosed s) (p : X) :
    IsOpen {y | s.Separates p y} := by
  refine isOpen_iff_forall_mem_open.2 fun y hy ↦ ?_
  obtain ⟨u, v, hu, hv, huv, h, hp, hy⟩ := hs.separates_iff_exists_isOpen.1 hy
  exact ⟨v, fun z hz ↦ hs.separates_iff_exists_isOpen.2 ⟨u, v, hu, hv, huv, h, hp, hz⟩, hv, hy⟩

/-- In a locally connected space, a closed set separates two points outside it if and only if they
lie in different connected components of its complement. -/
theorem IsClosed.separates_iff_notMem_connectedComponentIn [LocallyConnectedSpace X]
    (hs : IsClosed s) (hp : p ∉ s) (hq : q ∉ s) :
    s.Separates p q ↔ q ∉ connectedComponentIn sᶜ p :=
  have := hs.isOpen_compl.locallyConnectedSpace
  Set.separates_iff_notMem_connectedComponentIn hp hq

/-- In a locally path-connected space, a closed set separates two points outside it if and only if
no path in its complement joins them. -/
theorem IsClosed.separates_iff_not_joinedIn [LocallyPathConnectedSpace X] (hs : IsClosed s)
    (hp : p ∉ s) (hq : q ∉ s) : s.Separates p q ↔ ¬ JoinedIn sᶜ p q :=
  have := hs.isOpen_compl.locallyPathConnectedSpace
  Set.separates_iff_not_joinedIn hp hq

namespace TauCeti

/-- The complement of a set is not preconnected if and only if the set separates some two points. -/
theorem not_isPreconnected_compl_iff_exists_separates :
    ¬ IsPreconnected sᶜ ↔ ∃ p q, s.Separates p q := by
  refine ⟨fun h ↦ ?_, fun ⟨p, q, h⟩ hs ↦ ?_⟩
  · rw [isPreconnected_iff_preconnectedSpace, preconnectedSpace_iff_clopen] at h
    push Not at h
    obtain ⟨a, ha, ⟨p, hp⟩, hne⟩ := h
    obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem a).1 hne
    exact ⟨p, q, separates_iff_exists_isClopen.2 ⟨p.property, q.property, a, ha, hp, hq⟩⟩
  · simpa using h.inter_nonempty hs h.notMem_left h.notMem_right

end TauCeti
