/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Separation.Regular

import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.LocalAtTarget

/-!
# Preconnected sets: disjoint open covers and compact injective images

A preconnected set covered by a family of pairwise disjoint open sets lies in each member of the
family that it meets. This is the form in which connectedness is used to show that a region
contained in a union of disjoint open cells lies in a single cell.

A union of a directed family of preconnected sets is preconnected
(`IsPreconnected.iUnion_of_directed`). In particular, a directed family of preconnected sets
covering the space makes the space preconnected (`TauCeti.preconnectedSpace_of_directed_iUnion`).

A preconnected set meeting an open parametrized image lies in that image when it admits
continuous coordinates which are a left inverse of the parametrization
(`IsPreconnected.subset_image_of_leftInvOn`).

Dually, when a preconnected set is the union of a locally finite family of closed sets, any two
nonempty members are joined by a chain of members in which consecutive sets meet
(`IsPreconnected.transGen_of_iUnion_of_isClosed`). For instance, the irreducible components of a
connected Noetherian space form a connected intersection graph. Conversely, for nonempty closed
preconnected members, the union is preconnected exactly when the members form a connected
intersection graph (`TauCeti.isPreconnected_iUnion_iff_reflTransGen`). Likewise, open sets
covering a preconnected set and each meeting it are joined by chains of members overlapping inside
the set (`IsPreconnected.reflTransGen_of_subset_biUnion`); in particular, if each member meets
only countably many others inside the set, then only countably many members meet the set
(`IsPreconnected.countable_setOf_inter_nonempty_of_isOpen_cover`). The preimage of a connected
subset of the range of a closed continuous map with preconnected fibres is connected
(`IsClosedMap.isConnected_preimage`). For an open map with preconnected fibres, the preimage of a
preconnected subset of the range is preconnected (`IsOpenMap.isPreconnected_preimage`). The fibres
`V ∩ f ⁻¹' {v}` of a map in a set `V` are all preconnected once those over points of `f '' V` are,
the others being empty
(`TauCeti.isPreconnected_inter_preimage_singleton_of_forall_mem_image`).

The same principle selects a limit: a function which tends to a finite subset of a Hausdorff
space along a filter in which arbitrarily small sets have preconnected images tends to a single
point of that subset (`Filter.Tendsto.exists_mem_tendsto_nhds`). For instance, near a point
whose punctured neighbourhoods are connected, a continuous function approaching a finite set
chooses one of its points.

An open set is not preconnected exactly when it is the union of two disjoint nonempty open sets
(`IsOpen.not_isPreconnected_iff`), as for clopen sets in Mathlib.
Likewise a closed set is preconnected exactly when it is not the union of two disjoint nonempty
closed sets (`IsClosed.isPreconnected_iff_forall_disjoint`).
The union of two closed sets is disconnected by removing a set that contains their common points and
neither of the two sets (`IsClosed.not_isPreconnected_union_sdiff`). The same holds for two compact
sets whose union is Hausdorff as a subspace (`IsCompact.not_isPreconnected_union_sdiff`).
If two disjoint closed sets cover the complement of a set `k`, a preconnected set meeting `k` can
reach either of them only through `closure k` (`IsPreconnected.disjoint_of_disjoint_closure_inter`).
In a normal space two disjoint open sets can cover a closed set that fails to be preconnected
while each meeting it (`IsClosed.exists_isOpen_disjoint_of_not_isPreconnected`). The same holds for
compact sets in an R₁ space, for instance in a Hausdorff space
(`IsCompact.exists_isOpen_disjoint_of_not_isPreconnected`).

For `f` continuously mapping a preconnected set `s` into `u`, with `x ∈ s` and
`t ∈ closure s` at which `f` is continuous within `s`, `f t` lies in the closure of
`connectedComponentIn u (f x)` (`IsPreconnected.mem_closure_connectedComponentIn`).

A continuous injection on a compact set into a Hausdorff space is a closed embedding of that set,
so preconnectedness of the image is equivalent to preconnectedness of the set
(`IsCompact.isPreconnected_image_iff_of_injOn`). An inducing map, such as the inclusion of a
subspace, reflects connectedness of images (`Topology.IsInducing.isConnected_image`). In particular,
the complement of a set `t` in a subspace `D` is preconnected exactly when `D \ t` is
(`TauCeti.isPreconnected_compl_iff_isPreconnected_sdiff`).

A continuous function on a preconnected set that is locally constant near each point where it
takes a given value `f z`, for some `z` in the set, is constant
(`IsPreconnected.eqOn_const_of_eventually_eq`). This is how a strong maximum principle spreads
from a neighbourhood of a maximum point to the whole domain. In the same way, a map continuous on
a preconnected set `U` which, at each point sent into a closed set `D`, either maps a whole
neighbourhood into `D` or sends all other nearby points outside `D`, maps all of `U` into `D` as
soon as it maps a neighbourhood of one point into `D`
(`IsPreconnected.mapsTo_of_eventually_mem`); otherwise the points sent into `D` are isolated
(`IsPreconnected.eventually_notMem_of_exists_notMem`). This is the shape of the identity theorem
for the zero set of a holomorphic function.

The same open-and-closed argument gives unique continuation for a dependent function `s` on a
connected space with values in types with a zero, such as a section of a bundle: `s` vanishes
identically as soon as it vanishes near one point, provided every point has a neighbourhood `N` on
which vanishing near one point of `N` forces vanishing on all of `N`
(`TauCeti.eq_zero_of_eventually_eq_zero_of_forall_mem_nhds`). This is the case when near every
point `s` either vanishes identically or has no zero other than that point
(`TauCeti.eq_zero_of_eventually_eq_zero_of_forall_eventually`). No continuity is needed: the set
of points near which `s` vanishes is open and closed.

The quotient of a preconnected space by any setoid, such as an orbit space, is preconnected
(`Quotient.instPreconnectedSpace`).

In a `T₁` space, the connected component `connectedComponentIn s x` of a point isolated in `s` is
the point itself (`TauCeti.connectedComponentIn_eq_singleton`): the component is covered by the
open sets `{x}ᶜ` and a neighbourhood of `x` meeting `s` only at `x`, whose intersection misses `s`.

A closed subset can be deleted from a preconnected set when it has an open neighborhood
inside the set with preconnected remainder (`IsPreconnected.sdiff_of_isPreconnected_sdiff`).
The finite-family form permits overlapping neighborhoods provided each avoids the other deleted
sets (`IsPreconnected.sdiff_biUnion_of_isPreconnected_sdiff`). Similarly, a dense subset `S` of a
preconnected set `D` is preconnected when every point of `D \ S` has a neighbourhood meeting `S` in
a preconnected set (`IsPreconnected.of_subset_closure_of_isPreconnected_inter`).

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Proposition 4.40, for the overlap-chain argument in
  `IsPreconnected.countable_setOf_inter_nonempty_of_isOpen_cover`.

## Attribution

The closure lemma is adapted from `Mei/Topology/Connected/Basic.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), at
`9cf969cdee9748087aae45dbf4888a130890655c` (Apache 2.0).
Original copyright (c) 2026 Mei contributors; original author: Codex.

`IsPreconnected.disjoint_of_disjoint_closure_inter` is adapted from an earlier Lean development by
Paulo Duarte.
-/

public section

open Filter Function Set Topology

/-- A union of a directed family of preconnected sets is preconnected. -/
theorem IsPreconnected.iUnion_of_directed {α : Type*} [TopologicalSpace α]
    {ι : Sort*} {s : ι → Set α} (hdir : Directed (· ⊆ ·) s) (hs : ∀ i, IsPreconnected (s i)) :
    IsPreconnected (⋃ i, s i) := by
  rw [← Set.sUnion_range]
  exact IsPreconnected.sUnion_directed hdir.directedOn_range (forall_mem_range.mpr hs)

/-- If a directed family of preconnected sets covers a space, the space is preconnected. -/
theorem TauCeti.preconnectedSpace_of_directed_iUnion {X : Type*} [TopologicalSpace X]
    {ι : Sort*} {s : ι → Set X} (hdir : Directed (· ⊆ ·) s) (hs : ∀ i, IsPreconnected (s i))
    (hcover : ⋃ i, s i = univ) : PreconnectedSpace X := by
  rw [preconnectedSpace_iff_univ, ← hcover]
  exact IsPreconnected.iUnion_of_directed hdir hs

variable {α ι : Type*} [TopologicalSpace α]

/-- A preconnected set meeting the open image of a continuous parametrization lies in that
image if it admits continuous coordinates there which are a left inverse of the parametrization.
The coordinate domain may be any subset of a topological space. -/
theorem IsPreconnected.subset_image_of_leftInvOn {β : Type*} [TopologicalSpace β] [T2Space α]
    {U : Set α} {D : Set β} {σ : β → α} {a : α → β} (hU : IsPreconnected U)
    (hσ : ContinuousOn σ D) (ha : ContinuousOn a U) (haD : MapsTo a U D)
    (hleft : LeftInvOn a σ D) (hopen : IsOpen (σ '' D))
    (hmeets : (U ∩ σ '' D).Nonempty) : U ⊆ σ '' D := by
  let S : Set U := Subtype.val ⁻¹' (σ '' D)
  have hc : Continuous (fun x : U ↦ σ (a x)) :=
    continuousOn_iff_continuous_domRestrict.1 (hσ.comp ha haD)
  have hclosed : IsClosed S := by
    convert isClosed_eq hc continuous_subtypeVal using 1
    ext x
    simp only [S, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, hxy⟩
      rw [← hxy, hleft hy]
    · intro hx
      exact ⟨a x, haD x.property, hx⟩
  have := isPreconnected_iff_preconnectedSpace.1 hU
  obtain ⟨x, hxU, hxW⟩ := hmeets
  have hS : S = univ := IsClopen.eq_univ ⟨hclosed, hopen.preimage continuous_subtypeVal⟩
    ⟨⟨x, hxU⟩, hxW⟩
  intro y hy
  exact Set.eq_univ_iff_forall.1 hS ⟨y, hy⟩

/-- If `f` continuously maps a preconnected set `s` into `u` and is continuous within `s`
at `t ∈ closure s`, then `f t` lies in the closure of `connectedComponentIn u (f x)` for any
`x ∈ s`. -/
theorem IsPreconnected.mem_closure_connectedComponentIn {β : Type*} [TopologicalSpace β]
    {s : Set α} {u : Set β} {f : α → β} (hs : IsPreconnected s) (hf : ContinuousOn f s)
    {x t : α} (hx : x ∈ s) (ht : t ∈ closure s) (hft : ContinuousWithinAt f s t)
    (hu : MapsTo f s u) : f t ∈ closure (_root_.connectedComponentIn u (f x)) := by
  exact hft.mem_closure ht (image_subset_iff.mp ((hs.image f hf).subset_connectedComponentIn
    (mem_image_of_mem f hx) (image_subset_iff.mpr hu)))

/-- A preconnected set covered by pairwise disjoint open sets `u i` lies in each `u i` that it
meets. -/
theorem IsPreconnected.subset_of_subset_iUnion {s : Set α} {u : ι → Set α}
    (hs : IsPreconnected s) (hu : ∀ i, IsOpen (u i)) (hdisj : Pairwise (Disjoint on u))
    (hsu : s ⊆ ⋃ i, u i) {i : ι} (hsi : (s ∩ u i).Nonempty) : s ⊆ u i := by
  classical
  refine hs.subset_left_of_subset_union (v := ⋃ (j) (_ : j ≠ i), u j) (hu i)
    (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hu j)
    (disjoint_iUnion₂_right.2 fun j hj ↦ hdisj (Ne.symm hj)) (fun x hx ↦ ?_) hsi
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hsu hx)
  by_cases hji : j = i
  · exact Or.inl (hji ▸ hj)
  · exact Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩)

/-- If the union of a locally finite family of closed sets `s i` is preconnected, any two nonempty
members are joined by a chain of members in which consecutive sets meet. This is the closed
counterpart of Mathlib's `IsPreconnected.transGen_of_iUnion` for open sets; local finiteness makes
the unions of subfamilies closed. -/
theorem IsPreconnected.transGen_of_iUnion_of_isClosed {s : ι → Set α} (hf : LocallyFinite s)
    (hs : IsPreconnected (⋃ n, s n)) (hs' : ∀ i, IsClosed (s i)) (i j : ι)
    (hi : (s i).Nonempty) (hj : (s j).Nonempty) :
    Relation.TransGen (fun a b ↦ (s a ∩ s b).Nonempty) i j := by
  by_contra hij
  let S : Set ι := {k | Relation.TransGen (fun a b ↦ (s a ∩ s b).Nonempty) i k}
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  have hiS : i ∈ S := Relation.TransGen.single ⟨a, ha, ha⟩
  have hcl (T : Set ι) : IsClosed (⋃ k ∈ T, s k) := by
    rw [biUnion_eq_iUnion]
    exact (hf.comp_injective Subtype.val_injective).isClosed_iUnion fun k ↦ hs' k
  -- The members reachable from `i` and the others give two closed sets covering the union.
  obtain ⟨x, -, hxU, hxV⟩ := isPreconnected_closed_iff.mp hs (⋃ k ∈ S, s k) (⋃ k ∈ Sᶜ, s k)
    (hcl S) (hcl Sᶜ) (iSup_split s (· ∈ S)).le
    ⟨a, mem_iUnion_of_mem i ha, mem_iUnion₂_of_mem hiS ha⟩
    ⟨b, mem_iUnion_of_mem j hb, mem_iUnion₂_of_mem hij hb⟩
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hxU
  obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hxV
  exact hl (hk.tail ⟨x, hxk, hxl⟩)

/-- **A union of closed preconnected sets is preconnected exactly when its intersection graph is
connected.** Let `s i` be a locally finite family of nonempty, closed, preconnected sets and `R` a
relation that holds between distinct indices `i ≠ j` exactly when `s i` and `s j` meet. Then
`⋃ i, s i` is preconnected if and only if any two indices are joined by a chain of indices in which
consecutive indices are distinct and related by `R`. -/
theorem TauCeti.isPreconnected_iUnion_iff_reflTransGen {s : ι → Set α} {R : ι → ι → Prop}
    (hf : LocallyFinite s) (hs : ∀ i, IsClosed (s i)) (hc : ∀ i, IsPreconnected (s i))
    (hne : ∀ i, (s i).Nonempty) (hR : ∀ i j, i ≠ j → (R i j ↔ (s i ∩ s j).Nonempty)) :
    IsPreconnected (⋃ i, s i) ↔ ∀ i j, Relation.ReflTransGen (fun i j ↦ i ≠ j ∧ R i j) i j := by
  refine ⟨fun hconn i j ↦ ?_, fun h ↦ ?_⟩
  · refine Relation.reflTransGen_closed (fun a b hab ↦ ?_) i j
      (hconn.transGen_of_iUnion_of_isClosed hf hs i j (hne i) (hne j)).to_reflTransGen
    by_cases hab' : a = b
    · exact hab' ▸ .refl
    · exact .single ⟨hab', (hR a b hab').mpr hab⟩
  · exact IsPreconnected.iUnion_of_reflTransGen hc
      fun i j ↦ Relation.ReflTransGen.mono (fun a b hab ↦ (hR a b hab.1).mp hab.2) _ _ (h i j)

/-- **Local constancy at a value spreads over a preconnected set.** Let `f` be continuous at each
point of a preconnected set `U` and `z ∈ U`. If `f` is identically `f z` near every point of `U`
at which it takes the value `f z`, then `f = f z` on all of `U`. -/
theorem IsPreconnected.eqOn_const_of_eventually_eq {β : Type*} [TopologicalSpace β] [T1Space β]
    {U : Set α} {f : α → β} {z : α} (hU : IsPreconnected U) (hz : z ∈ U)
    (hf : ∀ x ∈ U, ContinuousAt f x) (hlocal : ∀ x ∈ U, f x = f z → ∀ᶠ y in 𝓝 x, f y = f z) :
    EqOn f (const α (f z)) U := by
  -- The points near which `f` is identically `f z` form an open set, which is relatively closed
  -- in `U` by continuity and `hlocal`, and contains `z`.
  have hsubset : U ⊆ {x | ∀ᶠ y in 𝓝 x, f y = f z} := by
    refine hU.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨z, hz, hlocal z hz rfl⟩ ?_
    rintro x ⟨hxcl, hxU⟩
    refine hlocal x hxU (by_contra fun hxz ↦ ?_)
    obtain ⟨y, hy, hyO⟩ := mem_closure_iff_nhds.mp hxcl _
      ((hf x hxU).preimage_mem_nhds (isOpen_ne.mem_nhds hxz))
    exact hy hyO.self_of_nhds
  exact fun x hx ↦ (hsubset hx).self_of_nhds

/-- **Identity principle for a closed set.** Let `f` be continuous at each point of a preconnected
set `U`, and suppose that at each point of `U` sent into a closed set `D`, either `f` maps a whole
neighbourhood into `D`, or `f` sends all other nearby points outside `D`. If `f` maps a
neighbourhood of one point of `U` into `D`, then `f` maps all of `U` into `D`. -/
theorem IsPreconnected.mapsTo_of_eventually_mem {β : Type*} [TopologicalSpace β] {U : Set α}
    {D : Set β} {f : α → β} (hU : IsPreconnected U) (hD : IsClosed D)
    (hf : ∀ x ∈ U, ContinuousAt f x)
    (hlocal : ∀ x ∈ U, f x ∈ D → (∀ᶠ y in 𝓝 x, f y ∈ D) ∨ ∀ᶠ y in 𝓝[≠] x, f y ∉ D)
    {z : α} (hz : z ∈ U) (hev : ∀ᶠ y in 𝓝 z, f y ∈ D) : MapsTo f U D := by
  -- the points near which `f` maps into `D` form an open set `S`; it suffices to show that `S`
  -- is relatively closed in `U`, since `U` is preconnected and meets `S` at `z`
  set S : Set α := {x | ∀ᶠ y in 𝓝 x, f y ∈ D}
  have hSD : S ⊆ f ⁻¹' D := fun y hy ↦ hy.self_of_nhds
  suffices hsub : U ⊆ S from fun x hx ↦ hSD (hsub hx)
  refine hU.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨z, hz, hev⟩ ?_
  rintro x ⟨hxS, hxU⟩
  -- a closure point `x ∈ U` of `S` is sent into `D`, by continuity and closedness of `D`
  have hxD : f x ∈ D :=
    hD.closure_subset_iff.mpr (image_subset_iff.mpr hSD) (mem_closure_image (hf x hxU) hxS)
  -- either `x ∈ S`, or `f` sends the points near `x` other than `x` outside `D`, which fails
  -- since the points of `S` accumulate at `x`
  rcases hlocal x hxU hxD with hx | hiso
  · exact hx
  by_contra hxS'
  have hfreq : ∃ᶠ y in 𝓝[≠] x, y ∈ S :=
    frequently_nhdsWithin_iff.mpr <| (mem_closure_iff_frequently.mp hxS).mono fun y hy ↦
      ⟨hy, fun hyx ↦ hxS' (mem_singleton_iff.mp hyx ▸ hy)⟩
  obtain ⟨y, hyS, hyD⟩ := (hfreq.and_eventually hiso).exists
  exact hyD (hSD hyS)

/-- **Isolated points of a closed set along a preconnected set.** Under the hypotheses of
`IsPreconnected.mapsTo_of_eventually_mem`, if `f` sends some point of `U` outside `D`, then near
each point of `U`, `f` sends all other points outside `D`. -/
theorem IsPreconnected.eventually_notMem_of_exists_notMem {β : Type*} [TopologicalSpace β]
    {U : Set α} {D : Set β} {f : α → β} (hU : IsPreconnected U) (hD : IsClosed D)
    (hf : ∀ x ∈ U, ContinuousAt f x)
    (hlocal : ∀ x ∈ U, f x ∈ D → (∀ᶠ y in 𝓝 x, f y ∈ D) ∨ ∀ᶠ y in 𝓝[≠] x, f y ∉ D)
    (houtside : ∃ y ∈ U, f y ∉ D) {x : α} (hx : x ∈ U) : ∀ᶠ y in 𝓝[≠] x, f y ∉ D := by
  by_cases hxD : f x ∈ D
  · refine (hlocal x hx hxD).resolve_left fun hev ↦ ?_
    obtain ⟨y, hyU, hyD⟩ := houtside
    exact hyD (hU.mapsTo_of_eventually_mem hD hf hlocal hx hev hyU)
  · -- the complement of `D` is open
    exact nhdsWithin_le_nhds <| (hf x hx).eventually_mem (hD.isOpen_compl.mem_nhds hxD)

/-- An open set is not preconnected exactly when it is the union of two disjoint nonempty open
sets. -/
theorem IsOpen.not_isPreconnected_iff {s : Set α} (hs : IsOpen s) :
    ¬ IsPreconnected s ↔
      ∃ a b, IsOpen a ∧ IsOpen b ∧ a.Nonempty ∧ b.Nonempty ∧ Disjoint a b ∧ s = a ∪ b := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · simp only [IsPreconnected, not_forall, not_nonempty_iff_eq_empty, exists_prop] at h
    obtain ⟨u, v, hu, hv, huv, hsu, hsv, hsuv⟩ := h
    exact ⟨s ∩ u, s ∩ v, hs.inter hu, hs.inter hv, hsu, hsv,
      disjoint_iff_inter_eq_empty.2 (by rw [inter_inter_inter_comm, inter_self, hsuv]),
      by rw [← inter_union_distrib_left, inter_eq_left.2 huv]⟩
  · rintro ⟨a, b, ha, hb, ⟨x, hx⟩, ⟨y, hy⟩, hab, rfl⟩ h
    obtain ⟨z, -, hza, hzb⟩ := h a b ha hb subset_rfl ⟨x, Or.inl hx, hx⟩ ⟨y, Or.inr hy, hy⟩
    exact disjoint_left.1 hab hza hzb

/-- The union of two closed sets is disconnected by removing a set `u` that contains all their
common points, provided that `u` contains neither of the two sets. -/
theorem IsClosed.not_isPreconnected_union_sdiff {s t u : Set α} (hs : IsClosed s) (ht : IsClosed t)
    (hu : s ∩ t ⊆ u) (hsu : (s \ u).Nonempty) (htu : (t \ u).Nonempty) :
    ¬ IsPreconnected ((s ∪ t) \ u) := fun h ↦ by
  obtain ⟨a, ha⟩ := hsu
  obtain ⟨b, hb⟩ := htu
  obtain ⟨x, hx, hxst⟩ := isPreconnected_closed_iff.1 h s t hs ht sdiff_subset
    ⟨a, ⟨Or.inl ha.1, ha.2⟩, ha.1⟩ ⟨b, ⟨Or.inr hb.1, hb.2⟩, hb.1⟩
  exact hx.2 (hu hxst)

/-- The union of two compact sets is disconnected by removing a set `u` that contains all their
common points, provided that `u` contains neither of the two sets and that the union is Hausdorff as
a subspace, for example in a Hausdorff space. -/
theorem IsCompact.not_isPreconnected_union_sdiff {s t u : Set α} [T2Space ↥(s ∪ t)]
    (hs : IsCompact s) (ht : IsCompact t) (hu : s ∩ t ⊆ u) (hsu : (s \ u).Nonempty)
    (htu : (t \ u).Nonempty) : ¬ IsPreconnected ((s ∪ t) \ u) := by
  -- both sets are closed in the subspace `s ∪ t`, and there the statement for closed sets applies
  have hind : IsInducing (Subtype.val : ↥(s ∪ t) → α) := .subtypeVal
  have hsr : s ⊆ range (Subtype.val : ↥(s ∪ t) → α) := Subtype.range_val ▸ subset_union_left
  have htr : t ⊆ range (Subtype.val : ↥(s ∪ t) → α) := Subtype.range_val ▸ subset_union_right
  have h := ((hind.isCompact_preimage_iff hsr).2 hs).isClosed.not_isPreconnected_union_sdiff
    ((hind.isCompact_preimage_iff htr).2 ht).isClosed (preimage_mono hu)
    (hsu.preimage' (sdiff_subset.trans hsr)) (htu.preimage' (sdiff_subset.trans htr))
  rwa [← preimage_union, ← preimage_sdiff, ← hind.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 sdiff_subset] at h

/-- A closed set is preconnected if and only if it is not the union of two disjoint nonempty
closed sets. -/
theorem IsClosed.isPreconnected_iff_forall_disjoint {s : Set α} (hs : IsClosed s) :
    IsPreconnected s ↔ ∀ c d : Set α, IsClosed c → IsClosed d → Disjoint c d → c ∪ d = s →
      c.Nonempty → d.Nonempty → False := by
  rw [isPreconnected_closed_iff]
  refine ⟨?_, fun H u v hu hv huv hsu hsv ↦ ?_⟩
  · rintro h c d hc hd hcd rfl ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨z, -, hzc, hzd⟩ := h c d hc hd subset_rfl ⟨x, Or.inl hx, hx⟩ ⟨y, Or.inr hy, hy⟩
    exact disjoint_left.1 hcd hzc hzd
  · by_contra hne
    refine H (s ∩ u) (s ∩ v) (hs.inter hu) (hs.inter hv) ?_ ?_ hsu hsv
    · rwa [disjoint_iff_inter_eq_empty, ← inter_inter_distrib_left, ← not_nonempty_iff_eq_empty]
    · rw [← inter_union_distrib_left, inter_eq_left.2 huv]

/-- Let two disjoint closed sets `d` and `e` cover the complement of a set `k`. A preconnected set
which meets `k` can reach `d` only through `closure k`: if it misses `closure k ∩ d`, it misses
`d`. -/
theorem IsPreconnected.disjoint_of_disjoint_closure_inter {r k d e : Set α}
    (hr : IsPreconnected r) (hd : IsClosed d) (he : IsClosed e) (hde : Disjoint d e)
    (hk : kᶜ ⊆ d ∪ e) (hrk : (r ∩ k).Nonempty) (h : Disjoint r (closure k ∩ d)) :
    Disjoint r d := by
  have hdisj : Disjoint r ((closure k ∪ e) ∩ d) := by
    rwa [union_inter_distrib_right, hde.symm.inter_eq, union_empty]
  have hcov : r ⊆ (closure k ∪ e) ∪ d := fun y _ ↦ by
    by_cases hy : y ∈ k
    · exact .inl (.inl (subset_closure hy))
    · exact (hk hy).elim .inr fun hye ↦ .inl (.inr hye)
  obtain hr' | hr' := isPreconnected_iff_subset_of_disjoint_closed.1 hr _ _
    (isClosed_closure.union he) hd hcov hdisj.inter_eq
  · exact disjoint_left.2 fun y hy hyd ↦ disjoint_left.1 hdisj hy ⟨hr' hy, hyd⟩
  · obtain ⟨y, hy, hyk⟩ := hrk
    exact (disjoint_left.1 h hy ⟨subset_closure hyk, hr' hy⟩).elim

/-- In a normal space a closed set that is not preconnected admits a cover by two disjoint
open sets, each meeting it. -/
theorem IsClosed.exists_isOpen_disjoint_of_not_isPreconnected [NormalSpace α] {s : Set α}
    (hs : IsClosed s) (h : ¬IsPreconnected s) :
    ∃ U V : Set α, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ s ⊆ U ∪ V ∧
      (s ∩ U).Nonempty ∧ (s ∩ V).Nonempty := by
  simp only [isPreconnected_iff_subset_of_fully_disjoint_closed hs, not_forall, not_or,
    exists_prop] at h
  obtain ⟨u, v, hu, hv, hsuv, huv, hsu, hsv⟩ := h
  obtain ⟨U, V, hU, hV, huU, hvV, hUV⟩ := normal_separation hu hv huv
  obtain ⟨x, hxs, hxv⟩ := not_subset.1 hsv
  obtain ⟨y, hys, hyu⟩ := not_subset.1 hsu
  exact ⟨U, V, hU, hV, hUV, hsuv.trans (union_subset_union huU hvV),
    ⟨x, hxs, huU ((hsuv hxs).resolve_right hxv)⟩, ⟨y, hys, hvV ((hsuv hys).resolve_left hyu)⟩⟩

/-- In an R₁ space a compact set that is not preconnected admits a cover by two disjoint open sets,
each meeting it. -/
theorem IsCompact.exists_isOpen_disjoint_of_not_isPreconnected [R1Space α] {s : Set α}
    (hs : IsCompact s) (h : ¬IsPreconnected s) :
    ∃ U V : Set α, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ s ⊆ U ∪ V ∧
      (s ∩ U).Nonempty ∧ (s ∩ V).Nonempty := by
  simp only [IsPreconnected, not_forall, exists_prop] at h
  obtain ⟨u, v, hu, hv, huv, ⟨x, hxs, hxu⟩, ⟨y, hys, hyv⟩, hsuv⟩ := h
  -- the disjoint compact sets `s \ u` and `s \ v` have disjoint neighbourhoods
  have hcl : closure (s \ v) ⊆ u :=
    (hs.diff hv).closure_subset_of_isOpen hu (sdiff_subset_iff.2 (union_comm u v ▸ huv))
  obtain ⟨U, V, hU, hV, hsU, hsV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact_isClosed
    (hs.diff hu) (hs.diff hv).closure isClosed_closure (disjoint_sdiff_left.mono_right hcl)
  have hsV' : s \ v ⊆ V := subset_closure.trans hsV
  refine ⟨U, V, hU, hV, hUV, fun z hz ↦ ?_, ⟨y, hys, hsU ⟨hys, fun hyu ↦ ?_⟩⟩,
    ⟨x, hxs, hsV' ⟨hxs, fun hxv ↦ ?_⟩⟩⟩
  · by_cases hzu : z ∈ u
    · exact .inr (hsV' ⟨hz, fun hzv ↦ hsuv ⟨z, hz, hzu, hzv⟩⟩)
    · exact .inl (hsU ⟨hz, hzu⟩)
  · exact hsuv ⟨y, hys, hyu, hyv⟩
  · exact hsuv ⟨x, hxs, hxu, hxv⟩

namespace TauCeti

/-- In a `T₁` space, a point isolated in a set `s` is its own connected component in `s`. -/
theorem connectedComponentIn_eq_singleton [T1Space α] {s : Set α} {x : α} (hx : x ∈ s)
    (hiso : ∀ᶠ z in 𝓝 x, z ∈ s → z = x) : connectedComponentIn s x = {x} := by
  obtain ⟨U, hUx, hU, hxU⟩ := eventually_nhds_iff.1 hiso
  refine (subset_singleton_iff.2 fun z hz ↦ ?_).antisymm
    (singleton_subset_iff.2 (mem_connectedComponentIn hx))
  -- Otherwise the component meets both open sets `U ∋ x` and `{x}ᶜ ∋ z`, which cover it, so it
  -- meets their intersection; but `U` meets `s` only at `x`.
  by_contra hzx
  obtain ⟨y, hy, hyU, hyx⟩ := isPreconnected_connectedComponentIn U {x}ᶜ hU isOpen_compl_singleton
    (fun y _ ↦ (eq_or_ne y x).elim (fun hyx ↦ Or.inl (hyx ▸ hxU)) Or.inr)
    ⟨x, mem_connectedComponentIn hx, hxU⟩ ⟨z, hz, hzx⟩
  exact hyx (hUx y hyU (connectedComponentIn_subset _ _ hy))

/-- **Unique continuation on a connected space from local unique continuation.** Let `M` be a
connected space and `s` a dependent function on `M` with values in types with a zero, such as a
section of a bundle. Suppose every point has a neighbourhood `N` such that, if `s` vanishes near
some point of `N`, then `s` vanishes on all of `N`. If `s` vanishes near one point, then `s`
vanishes identically: the set of points near which `s` vanishes is open, nonempty and closed. -/
theorem eq_zero_of_eventually_eq_zero_of_forall_mem_nhds {M : Type*} [TopologicalSpace M]
    [PreconnectedSpace M] {E : M → Type*} [∀ x, Zero (E x)] {s : ∀ x, E x}
    (hloc : ∀ x, ∃ N ∈ 𝓝 x, ∀ x' ∈ N, (∀ᶠ y in 𝓝 x', s y = 0) → ∀ y ∈ N, s y = 0) {x₀ : M}
    (h₀ : ∀ᶠ y in 𝓝 x₀, s y = 0) : s = 0 := by
  set Z := {x | ∀ᶠ y in 𝓝 x, s y = 0}
  have hZc : IsClosed Z := isClosed_of_closure_subset fun x hx ↦ by
    obtain ⟨N, hN, hNs⟩ := hloc x
    obtain ⟨x', hx'N, hx'Z⟩ := mem_closure_iff_nhds.1 hx N hN
    exact eventually_of_mem hN (hNs x' hx'N hx'Z)
  have hZ : Z = univ := IsClopen.eq_univ ⟨hZc, isOpen_setOfPred_eventually_nhds⟩ ⟨x₀, h₀⟩
  funext x
  exact (hZ ▸ mem_univ x : x ∈ Z).self_of_nhds

/-- **Unique continuation on a connected space from isolated zeros.** Let `M` be a connected space
and `s` a dependent function on `M` with values in types with a zero. If near every point `x`
either `s` vanishes identically, or `s` has no zero other than possibly `x`, and `s` vanishes near
one point, then `s` vanishes identically. -/
theorem eq_zero_of_eventually_eq_zero_of_forall_eventually {M : Type*} [TopologicalSpace M]
    [PreconnectedSpace M] {E : M → Type*} [∀ x, Zero (E x)] {s : ∀ x, E x}
    (hdich : ∀ x, (∀ᶠ y in 𝓝 x, s y = 0) ∨ ∀ᶠ y in 𝓝[≠] x, s y ≠ 0) {x₀ : M}
    (h₀ : ∀ᶠ y in 𝓝 x₀, s y = 0) : s = 0 := by
  refine eq_zero_of_eventually_eq_zero_of_forall_mem_nhds (fun x ↦ ?_) h₀
  by_cases hx : ∀ᶠ y in 𝓝 x, s y = 0
  · exact ⟨_, hx, fun _ _ _ y hy ↦ hy⟩
  -- Otherwise, near `x` the function `s` vanishes at most at `x`, and does not vanish near `x`.
  refine ⟨_, eventually_nhdsWithin_iff.1 ((hdich x).resolve_left hx), fun x' hx' hx'0 ↦ ?_⟩
  by_cases hx'x : x' = x
  · exact absurd (hx'x ▸ hx'0) hx
  · exact absurd hx'0.self_of_nhds (hx' hx'x)

end TauCeti

/-- A function tending to a finite subset `S` of a Hausdorff space along a nontrivial filter `l`
tends to a single point of `S`, provided every set of `l` contains a set of `l` with preconnected
image. -/
theorem Filter.Tendsto.exists_mem_tendsto_nhds {β : Type*} [T2Space α] {f : β → α}
    {l : Filter β} [l.NeBot] {S : Set α} (hS : S.Finite) (hf : Tendsto f l (𝓝ˢ S))
    (hl : ∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected (f '' t)) : ∃ y ∈ S, Tendsto f l (𝓝 y) := by
  obtain ⟨U, hU, hdisj⟩ := hS.t2_separation
  have hdisj' : Pairwise (Disjoint on fun y : S ↦ U y) :=
    fun a b hab ↦ hdisj a.property b.property (Subtype.coe_injective.ne hab)
  -- Choose a set of `l` with preconnected image inside the union of the separating sets.
  have hV : (⋃ y : S, U y) ∈ 𝓝ˢ S :=
    (isOpen_iUnion fun y : S ↦ (hU y).2).mem_nhdsSet.2 fun y hy ↦
      mem_iUnion_of_mem ⟨y, hy⟩ (hU y).1
  obtain ⟨t, ht, hts, htc⟩ := hl _ (hf hV)
  obtain ⟨x, hx⟩ := l.nonempty_of_mem ht
  obtain ⟨y₀, hy₀⟩ := mem_iUnion.1 (hts hx)
  -- Its image lies in the single separating set it meets.
  have hsub : f '' t ⊆ U y₀ :=
    htc.subset_of_subset_iUnion (fun y : S ↦ (hU y).2) hdisj' (image_subset_iff.2 hts)
      ⟨f x, mem_image_of_mem f hx, hy₀⟩
  refine ⟨y₀, y₀.property, fun W hW ↦ ?_⟩
  -- Near `y₀` shrink its separating set to `W`; near the other points keep theirs.
  have hW' : (W ∩ U y₀ ∪ ⋃ y : {y : S // y ≠ y₀}, U y) ∈ 𝓝ˢ S := by
    refine mem_nhdsSet_iff_forall.2 fun y hy ↦ ?_
    by_cases hyy : (⟨y, hy⟩ : S) = y₀
    · subst hyy
      exact mem_of_superset (inter_mem hW ((hU _).2.mem_nhds (hU _).1)) subset_union_left
    · exact mem_of_superset ((hU y).2.mem_nhds (hU y).1)
        (subset_union_of_subset_right
          (subset_iUnion (fun y : {y : S // y ≠ y₀} ↦ U y) ⟨⟨y, hy⟩, hyy⟩) _)
  filter_upwards [hf hW', mem_map.2 (mem_of_superset ht (image_subset_iff.1 hsub))] with z hzW hz₀
  rcases hzW with hz | hz
  · exact hz.1
  · obtain ⟨y, hy⟩ := mem_iUnion.1 hz
    exact absurd (hdisj' y.property |>.ne_of_mem hy hz₀) (by simp)

/-- **Preconnectedness pulls back along a continuous injection on a compact set.** If `f` is
continuous and injective on a compact `K` with values in a Hausdorff space, then `f '' K` is
preconnected exactly when `K` is. -/
theorem IsCompact.isPreconnected_image_iff_of_injOn {β : Type*} [TopologicalSpace β] [T2Space β]
    {f : α → β} {K : Set α} (hK : IsCompact K) (hf : ContinuousOn f K) (hinj : InjOn f K) :
    IsPreconnected (f '' K) ↔ IsPreconnected K := by
  -- On the subtype the restriction is a closed embedding, so it reflects preconnectedness.
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [isPreconnected_iff_preconnectedSpace (s := K), preconnectedSpace_iff_univ,
    ← (hf.domRestrict.isClosedEmbedding hinj.injective).isInducing.isPreconnected_image, image_univ,
    range_domRestrict]

/-- **Connectedness pulls back along an inducing map.** For an inducing map `f`, for instance the
inclusion of a subspace, `f '' s` is connected exactly when `s` is. -/
theorem Topology.IsInducing.isConnected_image {β : Type*} [TopologicalSpace β] {f : α → β}
    {s : Set α} (hf : IsInducing f) : IsConnected (f '' s) ↔ IsConnected s :=
  ⟨fun h ↦ ⟨h.nonempty.of_image, hf.isPreconnected_image.1 h.isPreconnected⟩,
    fun h ↦ h.image f hf.continuous.continuousOn⟩

/-- The complement of a set `t` in a subspace `D` is preconnected if and only if `D \ t` is
preconnected as a subset of the whole space. In particular, a point `z` of `D` is a non-cut point of
`D` if and only if `D \ {z}` is preconnected. -/
@[simp low]
theorem TauCeti.isPreconnected_compl_iff_isPreconnected_sdiff {D : Set α} {t : Set D} :
    IsPreconnected tᶜ ↔ IsPreconnected (D \ (↑) '' t) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_val_compl]

/-- **Preimages of connected sets under a closed map with preconnected fibres.** If a closed
continuous map `f` has preconnected fibres over the points of a connected set `s` contained in its
range, then `f ⁻¹' s` is connected: the restriction `f ⁻¹' s → s` is a closed continuous
surjection, hence a quotient map, with preconnected fibres. -/
theorem IsClosedMap.isConnected_preimage {β : Type*} [TopologicalSpace β] {f : α → β}
    {s : Set β} (hcl : IsClosedMap f) (hf : Continuous f)
    (hfib : ∀ y ∈ s, IsPreconnected (f ⁻¹' {y})) (hs : IsConnected s) (hsf : s ⊆ range f) :
    IsConnected (f ⁻¹' s) := by
  -- The restriction `r : f⁻¹(s) → s` is a quotient map, being a closed continuous surjection.
  have hr : IsQuotientMap (s.restrictPreimage f) :=
    (hcl.restrictPreimage s).isQuotientMap hf.restrictPreimage fun ⟨_, hv⟩ ↦ by
      obtain ⟨y, rfl⟩ := hsf hv
      exact ⟨⟨y, hv⟩, rfl⟩
  -- Its fibres are the fibres of `f` over points of `s`, which are connected.
  have hfib' (t : s) : IsConnected (s.restrictPreimage f ⁻¹' {t}) := by
    obtain ⟨_, hv⟩ := t
    obtain ⟨y, rfl⟩ := hsf hv
    refine ⟨⟨⟨y, hv⟩, rfl⟩, ?_⟩
    rw [← IsInducing.subtypeVal.isPreconnected_image, image_val_preimage_restrictPreimage,
      image_singleton]
    exact hfib _ hv
  -- The whole of `s` is connected, hence so is its preimage, the whole of `f⁻¹(s)`.
  have : ConnectedSpace s := isConnected_iff_connectedSpace.1 hs
  have hc := hr.isCoinducing.isConnected_preimage_of_isClosed hfib' isClosed_univ isConnected_univ
  rw [preimage_univ, ← connectedSpace_iff_univ] at hc
  exact isConnected_iff_connectedSpace.2 hc

/-- **Preimages of preconnected sets under an open map with preconnected fibres.** If an open map
`f` has preconnected fibres over the points of a preconnected set `s` contained in its range, then
`f ⁻¹' s` is preconnected. No continuity is needed. This is the analogue of
`IsClosedMap.isConnected_preimage` for open maps, and it extends Mathlib's
`IsPreconnected.preimage_of_isOpenMap` from injective maps to maps with preconnected fibres. -/
theorem IsOpenMap.isPreconnected_preimage {β : Type*} [TopologicalSpace β] {f : α → β}
    {s : Set β} (ho : IsOpenMap f) (hfib : ∀ y ∈ s, IsPreconnected (f ⁻¹' {y}))
    (hs : IsPreconnected s) (hsf : s ⊆ range f) : IsPreconnected (f ⁻¹' s) := by
  intro u v hu hv hsuv ⟨a, has, hau⟩ ⟨b, hbs, hbv⟩
  by_contra hne
  -- The images of `u` and `v` are open and cover `s`, so they meet over some `f c ∈ s`.
  obtain ⟨_, hcs, ⟨c, hcu, rfl⟩, ⟨d, hdv, hdc⟩⟩ := hs (f '' u) (f '' v) (ho u hu) (ho v hv)
    (fun y hy ↦ by
      obtain ⟨z, rfl⟩ := hsf hy
      exact (hsuv hy).imp (mem_image_of_mem f) (mem_image_of_mem f))
    ⟨f a, has, mem_image_of_mem f hau⟩ ⟨f b, hbs, mem_image_of_mem f hbv⟩
  -- The fibre over `f c` meets both `u` and `v`, so it meets their intersection.
  have hfs {z : α} (hz : z ∈ f ⁻¹' {f c}) : z ∈ f ⁻¹' s :=
    preimage_mono (singleton_subset_iff.2 hcs) hz
  obtain ⟨z, hz, hzuv⟩ := hfib _ hcs u v hu hv (fun z hz ↦ hsuv (hfs hz))
    ⟨c, rfl, hcu⟩ ⟨d, hdc, hdv⟩
  exact hne ⟨z, hfs hz, hzuv⟩

/-- The quotient of a preconnected space by any setoid is preconnected, as the image of the
quotient map. This is the preconnected analogue of Mathlib's `Quotient.instConnectedSpace`. -/
instance Quotient.instPreconnectedSpace {s : Setoid α} [PreconnectedSpace α] :
    PreconnectedSpace (Quotient s) :=
  Quotient.mk_surjective.denseRange.preconnectedSpace continuous_quot_mk

namespace TauCeti

/-- **Chains of overlaps in a connected open cover.** If the union of the open sets `V i`, `i ∈ t`,
is preconnected, every nonempty `V j` is joined to a nonempty piece `V i₀` by a chain of pairwise
overlapping pieces. -/
theorem reflTransGen_inter_nonempty_of_isOpen_cover {t : Set ι} {V : ι → Set α}
    (hU : IsPreconnected (⋃ i ∈ t, V i)) (hV : ∀ i ∈ t, IsOpen (V i))
    {i₀ : ι} (hi₀ : i₀ ∈ t) (hVi₀ : (V i₀).Nonempty) {j : ι} (hj : j ∈ t)
    (hVj : (V j).Nonempty) :
    Relation.ReflTransGen (fun i j ↦ i ∈ t ∧ j ∈ t ∧ (V i ∩ V j).Nonempty) i₀ j := by
  have hU' : IsPreconnected (⋃ k : t, V k) := by
    convert hU using 1
    ext
    simp
  exact (hU'.transGen_of_iUnion (fun k ↦ hV k k.property) ⟨i₀, hi₀⟩ ⟨j, hj⟩
    hVi₀ hVj).to_reflTransGen.lift Subtype.val (fun k l hkl ↦ ⟨k.property, l.property, hkl⟩)

/-- **Chains of overlaps along a preconnected set.** If open sets `U i`, `i ∈ T`, cover a
preconnected set `C`, then any two members `U i` and `U j` meeting `C` are joined by a chain of
members any two consecutive of which meet inside `C`. -/
theorem _root_.IsPreconnected.reflTransGen_of_subset_biUnion {C : Set α} {T : Set ι}
    {U : ι → Set α} (hC : IsPreconnected C) (hU : ∀ i ∈ T, IsOpen (U i))
    (hcover : C ⊆ ⋃ i ∈ T, U i) {i j : ι} (hi : i ∈ T) (hiC : (U i ∩ C).Nonempty) (hj : j ∈ T)
    (hjC : (U j ∩ C).Nonempty) :
    Relation.ReflTransGen (fun i j ↦ i ∈ T ∧ j ∈ T ∧ (U i ∩ U j ∩ C).Nonempty) i j := by
  have := isPreconnected_iff_preconnectedSpace.1 hC
  have hunion : (⋃ k ∈ T, ((↑) : C → α) ⁻¹' U k) = univ :=
    eq_univ_of_forall fun c ↦ by simpa using hcover c.property
  have hne {k : ι} (hkC : (U k ∩ C).Nonempty) : (((↑) : C → α) ⁻¹' U k).Nonempty :=
    let ⟨c, hcU, hcC⟩ := hkC
    ⟨⟨c, hcC⟩, hcU⟩
  refine Relation.ReflTransGen.mono ?_ _ _ (reflTransGen_inter_nonempty_of_isOpen_cover
    (hunion ▸ isPreconnected_univ) (fun k hk ↦ continuous_subtypeVal.isOpen_preimage _ (hU k hk))
    hi (hne hiC) hj (hne hjC))
  rintro k l ⟨hk, hl, c, hck, hcl⟩
  exact ⟨hk, hl, c, ⟨hck, hcl⟩, c.property⟩

/-- If a preconnected set `s` is covered by open sets `V`, each meeting only countably many
members of `V` inside `s`, then only countably many members of `V` meet `s`. -/
theorem _root_.IsPreconnected.countable_setOf_inter_nonempty_of_isOpen_cover {s : Set α}
    (hs : IsPreconnected s) {V : ι → Set α} (hVo : ∀ i, IsOpen (V i)) (hcover : s ⊆ ⋃ i, V i)
    (hadj : ∀ i, {j | (s ∩ (V i ∩ V j)).Nonempty}.Countable) :
    {i | (s ∩ V i).Nonempty}.Countable := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  obtain ⟨a₀, ha₀⟩ := mem_iUnion.mp (hcover hx₀)
  let reach : ℕ → Set ι := Nat.rec {a₀} fun _ t ↦ ⋃ a ∈ t, {j | (s ∩ (V a ∩ V j)).Nonempty}
  have hcount : ∀ k, (reach k).Countable := fun k ↦ by
    induction k with
    | zero => exact countable_singleton a₀
    | succ k ih => exact ih.biUnion fun a _ ↦ hadj a
  let R : Set ι := ⋃ k, reach k
  have hstep {a b : ι} (ha : a ∈ R) (hab : (s ∩ (V a ∩ V b)).Nonempty) : b ∈ R := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨k + 1, mem_biUnion hk hab⟩
  refine (countable_iUnion hcount).mono fun i hi ↦ ?_
  have hchain := hs.reflTransGen_of_subset_biUnion (T := univ) (fun k _ ↦ hVo k)
    (by simpa only [mem_univ, iUnion_true] using hcover) (mem_univ a₀) ⟨x₀, ha₀, hx₀⟩
    (mem_univ i) (inter_comm s (V i) ▸ hi)
  clear hi
  induction hchain with
  | refl => exact mem_iUnion.mpr ⟨0, rfl⟩
  | tail _ hab ih => exact hstep ih (inter_comm (V _ ∩ V _) s ▸ hab.2.2)

/-- Fibres of `f` in `V` over points outside `f '' V` are empty, so it suffices to check that the
fibres over points of `f '' V` are preconnected. -/
theorem isPreconnected_inter_preimage_singleton_of_forall_mem_image {β : Type*} {f : α → β}
    {V : Set α} (h : ∀ v ∈ f '' V, IsPreconnected (V ∩ f ⁻¹' {v})) (v : β) :
    IsPreconnected (V ∩ f ⁻¹' {v}) := by
  by_cases hv : v ∈ f '' V
  · exact h v hv
  · convert isPreconnected_empty
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
      not_and]
    rintro hxV rfl
    exact hv (mem_image_of_mem f hxV)

end TauCeti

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

/-- Finitely many closed sets may be deleted from a preconnected set if each has an open
neighborhood inside the original set that avoids the other deleted sets and remains
preconnected after its own deletion. The neighborhoods may overlap. -/
theorem sdiff_biUnion_of_isPreconnected_sdiff {ι : Type*} (hS : IsPreconnected S)
    (s : Finset ι) {K V : ι → Set X} (hK : ∀ i ∈ s, IsClosed (K i))
    (hV : ∀ i ∈ s, IsOpen (V i)) (hKV : ∀ i ∈ s, K i ⊆ V i)
    (hVS : ∀ i ∈ s, V i ⊆ S)
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (V i) (K j))
    (hc : ∀ i ∈ s, IsPreconnected (V i \ K i)) :
    IsPreconnected (S \ ⋃ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hS
  | @insert a s has ih =>
    have hsub : (s : Set ι) ⊆ (↑(insert a s) : Set ι) := by simp
    have hs := ih (fun i hi ↦ hK i (hsub hi)) (fun i hi ↦ hV i (hsub hi))
      (fun i hi ↦ hKV i (hsub hi)) (fun i hi ↦ hVS i (hsub hi))
      (fun i hi j hj hij ↦ hdis i (hsub hi) j (hsub hj) hij) (fun i hi ↦ hc i (hsub hi))
    have hVa : V a ⊆ S \ ⋃ i ∈ s, K i :=
      subset_sdiff.mpr ⟨hVS a (by simp), disjoint_iUnion₂_right.mpr fun i hi ↦
        hdis a (by simp) i (hsub hi) (by grind)⟩
    simpa only [Finset.set_biUnion_insert, sdiff_sdiff, union_comm] using
      hs.sdiff_of_isPreconnected_sdiff (hK a (by simp)) (hV a (by simp))
        (hKV a (by simp)) hVa (hc a (by simp))

/-- A dense subset `S` of a preconnected set `D` is preconnected if every point of `D \ S` has a
neighbourhood meeting `S` in a preconnected set. -/
theorem of_subset_closure_of_isPreconnected_inter {D : Set X} (hD : IsPreconnected D)
    (hSD : S ⊆ D) (hDS : D ⊆ closure S)
    (hloc : ∀ x ∈ D \ S, ∃ U ∈ 𝓝 x, IsPreconnected (U ∩ S)) :
    IsPreconnected S := by
  intro u v hu hv hcover hsu hsv
  have hclosed : D ⊆ closure (S ∩ u) ∪ closure (S ∩ v) := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_left.mpr hcover]
    exact hDS
  obtain ⟨x, hxD, hxu, hxv⟩ := isPreconnected_closed_iff.mp hD (closure (S ∩ u)) (closure (S ∩ v))
    isClosed_closure isClosed_closure hclosed
    (let ⟨y, hyS, hyu⟩ := hsu; ⟨y, hSD hyS, subset_closure ⟨hyS, hyu⟩⟩)
    (let ⟨y, hyS, hyv⟩ := hsv; ⟨y, hSD hyS, subset_closure ⟨hyS, hyv⟩⟩)
  by_cases hxS : x ∈ S
  · rcases hcover hxS with hxu' | hxv'
    · obtain ⟨y, hyu, hyS, hyv⟩ := mem_closure_iff_nhds.mp hxv u (hu.mem_nhds hxu')
      exact ⟨y, hyS, hyu, hyv⟩
    · obtain ⟨y, hyv, hyS, hyu⟩ := mem_closure_iff_nhds.mp hxu v (hv.mem_nhds hxv')
      exact ⟨y, hyS, hyu, hyv⟩
  · obtain ⟨U, hU, hconn⟩ := hloc x ⟨hxD, hxS⟩
    obtain ⟨y, hyU, hyS, hyu⟩ := mem_closure_iff_nhds.mp hxu U hU
    obtain ⟨z, hzU, hzS, hzv⟩ := mem_closure_iff_nhds.mp hxv U hU
    obtain ⟨w, hw, hwuv⟩ :=
      hconn u v hu hv (inter_subset_right.trans hcover) ⟨y, ⟨hyU, hyS⟩, hyu⟩ ⟨z, ⟨hzU, hzS⟩, hzv⟩
    exact ⟨w, hw.2, hwuv⟩

end IsPreconnected
