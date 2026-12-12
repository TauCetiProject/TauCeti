/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.Compact

/-!
# The top sheet of a proper local homeomorphism with a separating height

Let `g : X → Y` be a proper local homeomorphism and `h : X → H` a continuous height in a
linearly ordered space with closed order relation. Suppose `(g, h)` is injective, so height
separates points in each fiber. The *top sheet* consists of points highest in their fiber.
It is open and closed. A preconnected subset meeting it lies in it and projects injectively.
If all points above an inner base region lie in one connected core, the projection over that
region is bijective, provided the base is preconnected.

These results apply to a projection defined only on a region `S` over a base region `B` by
using the subtype spaces `X := S` and `Y := B`. Openness of the top sheet in `S` gives
ambient openness when `S` is open, by the open embedding of the subtype.
For an embedded surface whose projection satisfies these proper local homeomorphism
hypotheses, the orthogonal coordinate separates points in each fiber. A connected piece
containing a point highest in its fiber within `S` is then a graph over its projected image.

## Main results

* `IsLocalHomeomorph.injOn_of_isPreconnected_of_isMaxOn_fiber`: injectivity on a preconnected
  set containing a point highest in its fiber.
* `IsLocalHomeomorph.bijOn_of_isPreconnected_of_fibers_subset`: bijectivity over an inner
  region whose fibers lie in one connected core.
-/

public section

open Filter Set
open scoped Topology

variable {X Y H : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [LinearOrder H] [TopologicalSpace H] [OrderClosedTopology H] {g : X → Y} {h : X → H}

/-- For a proper, locally injective map `g` and a continuous height `h` separating points in
its fibers, the points highest in their fiber form an open set. The height takes values in a
linear order with closed order relation; no separation or local compactness of the base is
required. -/
theorem IsProperMap.isOpen_setOf_isMaxOn_fiber (hproper : IsProperMap g)
    (hinj : IsLocallyInjective g) (hh : Continuous h)
    (hgh : Function.Injective (fun x ↦ (g x, h x))) :
    IsOpen {x | IsMaxOn h (g ⁻¹' {g x}) x} := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  obtain ⟨N, hNo, hxN, hNinj⟩ := hinj x
  -- Universal closedness excludes competing points outside the injectivity neighborhood,
  -- even when the height order has gaps or endpoints.
  let F : Set (X × X) := {p | p.1 ∉ N ∧ h p.2 ≤ h p.1}
  have hF : IsClosed F := (hNo.isClosed_compl.preimage continuous_fst).inter
    (isClosed_le (hh.comp continuous_snd) (hh.comp continuous_fst))
  let W := (fun z ↦ (g z, z)) ⁻¹' (Prod.map g id '' F)ᶜ
  have hWo : IsOpen W := ((hproper.universally_closed X F hF).isOpen_compl).preimage
    (hproper.continuous.prodMk continuous_id)
  have hxW : x ∈ W := by
    rintro ⟨⟨y, z⟩, ⟨hyN, hxy⟩, heq⟩
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at heq
    obtain ⟨hgy, hzx⟩ := heq
    subst z
    have hyx : y = x := hgh (Prod.ext hgy
      (le_antisymm (isMaxOn_iff.mp hx y (by simpa only [mem_preimage, mem_singleton_iff]
        using hgy)) hxy))
    exact hyN (hyx ▸ hxN)
  refine mem_of_superset ((hNo.inter hWo).mem_nhds ⟨hxN, hxW⟩) ?_
  rintro z ⟨hzN, hzW⟩
  refine isMaxOn_iff.mpr fun y hy ↦ ?_
  have hgy : g y = g z := by simpa only [mem_preimage, mem_singleton_iff] using hy
  by_cases hyN : y ∈ N
  · exact (congrArg h (hNinj hyN hzN hgy)).le
  · by_contra hlt
    exact hzW ⟨(y, z), ⟨hyN, le_of_not_ge hlt⟩, Prod.ext hgy rfl⟩

/-- For a continuous open map `g` and a continuous height into a linear order with closed
order relation, a point in the closure of the fiber-maximum locus is at least as high as every
point in its fiber. Neither properness nor separation of points by height is needed. -/
theorem IsOpenMap.le_of_mem_closure_setOf_isMaxOn_fiber (hopen : IsOpenMap g)
    (hg : Continuous g) (hh : Continuous h) {x : X}
    (hx : x ∈ closure {x | IsMaxOn h (g ⁻¹' {g x}) x}) {y : X}
    (hy : g y = g x) : h y ≤ h x := by
  by_contra hlt
  have hlt : h x < h y := lt_of_not_ge hlt
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp
    ((isOpen_lt (hh.comp continuous_fst) (hh.comp continuous_snd)).mem_nhds hlt)
  have hW : U ∩ g ⁻¹' (g '' V) ∈ 𝓝 x :=
    inter_mem hU (hg.continuousAt.preimage_mem_nhds (hy ▸ hopen.image_mem_nhds hV))
  obtain ⟨x', ⟨hx'U, y', hy'V, hy'⟩, hx'max⟩ := mem_closure_iff_nhds.1 hx _ hW
  have hle := isMaxOn_iff.mp hx'max y' (by
    simpa only [mem_preimage, mem_singleton_iff] using hy')
  exact (not_lt_of_ge hle) (hUV (a := (x', y')) ⟨hx'U, hy'V⟩)

/-- A proper local homeomorphism with a continuous height separating points in each fiber is
injective on any preconnected set containing a point highest in its fiber in the whole domain.
The height may take values in any linear order with closed order relation. -/
theorem IsLocalHomeomorph.injOn_of_isPreconnected_of_isMaxOn_fiber
    (hg : IsLocalHomeomorph g) (hproper : IsProperMap g) (hh : Continuous h)
    (hgh : Function.Injective (fun x ↦ (g x, h x))) {S₀ : Set X}
    (hS₀ : IsPreconnected S₀) {x₀ : X} (hx₀ : x₀ ∈ S₀)
    (hmax : IsMaxOn h (g ⁻¹' {g x₀}) x₀) : InjOn g S₀ := by
  have hsub : S₀ ⊆ {x | IsMaxOn h (g ⁻¹' {g x}) x} :=
    hS₀.subset_of_closure_inter_subset
      (hproper.isOpen_setOf_isMaxOn_fiber hg.isLocallyInjective hh hgh) ⟨x₀, hx₀, hmax⟩
      fun x hx ↦ isMaxOn_iff.mpr fun y hy ↦
        hg.isOpenMap.le_of_mem_closure_setOf_isMaxOn_fiber hg.continuous hh hx.1
          (by simpa only [mem_preimage, mem_singleton_iff] using hy)
  intro x hx y hy hxy
  apply hgh
  refine Prod.ext hxy (le_antisymm ?_ ?_)
  · exact isMaxOn_iff.mp (hsub hy) x (by
      simpa only [mem_preimage, mem_singleton_iff] using hxy)
  · exact isMaxOn_iff.mp (hsub hx) y (by
      simpa only [mem_preimage, mem_singleton_iff] using hxy.symm)

/-- Over a preconnected base, a proper local homeomorphism with a continuous height separating
points in each fiber projects bijectively over any region `B₀` whose full preimage lies in one
nonempty connected core `D`. The height takes values in a linear order with closed order
relation. The domain need not have a compact ambient enclosure. -/
theorem IsLocalHomeomorph.bijOn_of_isPreconnected_of_fibers_subset [PreconnectedSpace Y]
    (hg : IsLocalHomeomorph g) (hproper : IsProperMap g) (hh : Continuous h)
    (hgh : Function.Injective (fun x ↦ (g x, h x))) {B₀ : Set Y} {D : Set X}
    (hD : IsConnected D) (hcore : g ⁻¹' B₀ ⊆ D) : BijOn g (g ⁻¹' B₀) B₀ := by
  have hsurj : Function.Surjective g := by
    have hrange : univ ⊆ range g := isPreconnected_univ.subset_of_closure_inter_subset
      hg.isOpenMap.isOpen_range (by
        obtain ⟨x, _⟩ := hD.nonempty
        exact ⟨g x, mem_univ _, mem_range_self x⟩)
      (fun _ hx ↦ hproper.isClosedMap.isClosed_range.closure_eq ▸ hx.1)
    exact range_eq_univ.mp (eq_univ_of_univ_subset hrange)
  refine ⟨fun _ hx ↦ hx, fun x hx y hy hxy ↦ ?_, ?_⟩
  · obtain ⟨z, hz, hzmax⟩ :=
      (hproper.isCompact_preimage (isCompact_singleton (x := g x))).exists_isMaxOn
      (by exact ⟨x, by simp only [mem_preimage, mem_singleton_iff]⟩) hh.continuousOn
    have heq : g z = g x := by simpa only [mem_preimage, mem_singleton_iff] using hz
    have hzD : z ∈ D := hcore (by rw [mem_preimage, heq]; exact hx)
    have hzmax' : IsMaxOn h (g ⁻¹' {g z}) z := by rw [heq]; exact hzmax
    exact hg.injOn_of_isPreconnected_of_isMaxOn_fiber hproper hh hgh hD.isPreconnected
      hzD hzmax' (hcore hx) (hcore hy) hxy
  · rw [SurjOn, image_preimage_eq_inter_range, hsurj.range_eq, inter_univ]
