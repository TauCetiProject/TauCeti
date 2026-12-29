/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Clopen
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Connected.LocallyConnected

import TauCeti.Topology.Covering.Comp
import TauCeti.Topology.Covering.Homeomorph

/-!
# Covering maps and clopen sets

A covering map `p : E → ↥s` onto a subspace of `X` is also a covering map `E → X` as soon as `s`
is clopen: over a point of `s` an evenly covered neighbourhood in `↥s` is one in `X` because `s`
is open, and over a point outside `s` the open set `sᶜ` has empty preimage, which
`IsEvenlyCovered.of_preimage_eq_empty` accepts as an evenly covered neighbourhood with empty
fibre.

Openness alone is not enough: for `s` open but not closed, a point of `frontier s` has every
neighbourhood meeting `s`, so no neighbourhood of it is evenly covered by a surjection onto `s`.
Mathlib's `IsCoveringMap` allows empty fibres, which is exactly what makes the clopen statement
work without assuming `p` surjective or `s = X`. In particular the inclusion of a clopen subset is
a covering map, so a covering map with finite fibres restricts to a covering map on every clopen
subset of its domain. Over a locally connected base the finite-fibre assumption is unnecessary.
This applies to connected components of a locally connected total space. Likewise a
covering map into one summand of a disjoint union is a covering map into the union, with empty
fibres over the other summand.

The number of points in a fibre of a covering map is locally constant: an evenly covered
neighbourhood identifies the fibres over all of its points. So for any type `α`, the set of points
whose fibre is in bijection with `α` is clopen. In particular the image of a covering map is
clopen, and it is a connected component when the covering space is preconnected. The image of a
continuous section of a covering map is a clopen subset of the covering space.

## Main declarations

* `IsCoveringMap.subtypeVal_comp`: the composite of a covering map onto a clopen
  subspace with the subspace inclusion is a covering map.
* `IsCoveringMap.domRestrict_of_isClopen`: the restriction of a covering map with finite fibres to a
  clopen subset of its domain is a covering map.
* `IsCoveringMap.domRestrict_of_isClopen_of_locallyConnectedSpace`: over a locally connected
  base a covering map restricts to every clopen subset, with no finiteness assumption.
* `IsCoveringMap.sumInl_comp`, `IsCoveringMap.sumInr_comp`: a covering map into one summand of a
  disjoint union is a covering map into the union.
* `IsCoveringMap.isClopen_setOf_nonempty_fiber_equiv`: the points whose fibre is in bijection
  with a given type form a clopen set.
* `IsCoveringMap.nonempty_fiber_equiv`: over a preconnected base all fibres are in bijection, and
  `IsCoveringMap.surjective`: a covering map from a nonempty space onto a preconnected space is
  surjective.
* `IsCoveringMap.isClopen_range`, `IsCoveringMap.range_eq_connectedComponent`: the image of a
  covering map is clopen, and a connected component when the covering space is preconnected.
* `IsCoveringMap.isClopen_range_of_rightInverse`: the image of a continuous section of a covering
  map is clopen.
-/

public section

open Set Topology

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {s : Set X}

/-- **A covering map onto a clopen subspace is a covering map into the ambient space.** Points of
`s` inherit their evenly covered neighbourhoods through the open inclusion, and points outside
`s` are evenly covered by `sᶜ` with empty fibre. -/
theorem subtypeVal_comp {p : E → s} (hp : IsCoveringMap p) (hs : IsClopen s) :
    IsCoveringMap (Subtype.val ∘ p) := by
  intro x
  by_cases hx : x ∈ s
  · exact ((hp ⟨x, hx⟩).subtypeVal_comp _ hs.isOpen).to_isEvenlyCovered_preimage
  · refine IsEvenlyCovered.to_isEvenlyCovered_preimage
      (IsEvenlyCovered.of_preimage_eq_empty Empty (hs.isClosed.isOpen_compl.mem_nhds hx) ?_)
    exact Set.eq_empty_of_forall_notMem fun e he => he (p e).property

/-- **A covering map with finite fibres restricts to a covering map on a clopen set.** For a
clopen subset `t ⊆ E`, the inclusion `t ↪ E` followed by `p : E → X` is a covering map
`t → X`. -/
theorem domRestrict_of_isClopen {p : E → X} (hp : IsCoveringMap p)
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) {t : Set E} (ht : IsClopen t) :
    IsCoveringMap (t.domRestrict p) :=
  hp.comp (IsCoveringMap.id.subtypeVal_comp ht) hfin

/-- Over a locally connected base, a covering map restricts to a covering map on any clopen
subset of its domain, without a finite-fibre assumption. -/
theorem domRestrict_of_isClopen_of_locallyConnectedSpace [LocallyConnectedSpace X]
    {p : E → X} (hp : IsCoveringMap p) {t : Set E} (ht : IsClopen t) :
    IsCoveringMap (t.domRestrict p) := by
  intro x
  have hpc := hp.continuous
  obtain ⟨hd, U, hxU, hU, _, H, hH⟩ := hp x
  obtain ⟨V, ⟨hV, hxV, hVc⟩, hVU⟩ :=
    (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp (hU.mem_nhds hxU)
  let g : V × (p ⁻¹' {x}) → E := fun z ↦ H.symm (⟨z.1, hVU z.1.property⟩, z.2)
  have hg : Continuous g := by fun_prop
  have hpg (z : V × (p ⁻¹' {x})) : p (g z) = z.1 := by
    simpa only [g, Homeomorph.apply_symm_apply] using (hH (H.symm
      (⟨z.1, hVU z.1.property⟩, z.2))).symm
  have hmem (v : V) (i : p ⁻¹' {x}) : g (v, i) ∈ t ↔ g (⟨x, hxV⟩, i) ∈ t := by
    let : PreconnectedSpace V := Subtype.preconnectedSpace hVc.isPreconnected
    have hc : IsClopen {v : V | g (v, i) ∈ t} :=
      ht.preimage (hg.comp (continuous_id.prodMk continuous_const))
    constructor <;> intro h
    · exact hc.connectedComponent_subset h
        (by simp only [PreconnectedSpace.connectedComponent_eq_univ, mem_univ])
    · exact hc.connectedComponent_subset h
        (by simp only [PreconnectedSpace.connectedComponent_eq_univ, mem_univ])
  let J : Set (p ⁻¹' {x}) := {i | g (⟨x, hxV⟩, i) ∈ t}
  let K : (t.domRestrict p) ⁻¹' V ≃ₜ V × J :=
    { toFun e := (⟨p e, e.property⟩, ⟨(H ⟨e, hVU e.property⟩).2, by
        apply (hmem ⟨p e, e.property⟩ _).1
        have hv : (H ⟨(e : t), hVU e.property⟩).1 = ⟨p e, hVU e.property⟩ :=
          Subtype.ext (hH _)
        simpa only [g, ← hv, Prod.mk.eta, Homeomorph.symm_apply_apply] using e.val.property⟩)
      invFun z := ⟨⟨g (z.1, z.2), (hmem z.1 z.2).2 z.2.property⟩, by
        simpa only [mem_preimage, Set.domRestrict_apply, hpg] using z.1.property⟩
      left_inv e := by
        apply Subtype.ext
        apply Subtype.ext
        have hv : (H ⟨(e : t), hVU e.property⟩).1 = ⟨p e, hVU e.property⟩ :=
          Subtype.ext (hH _)
        simp only [g, ← hv, Prod.mk.eta, Homeomorph.symm_apply_apply]
      right_inv z := by
        apply Prod.ext
        · exact Subtype.ext (hpg _)
        · apply Subtype.ext
          exact congrArg Prod.snd (H.apply_symm_apply (⟨z.1, hVU z.1.property⟩, z.2))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage
    ⟨inferInstance, V, hxV, hV, hV.preimage (hp.continuous.comp continuous_subtypeVal), K,
      fun _ ↦ rfl⟩

/-- **A covering map into the left summand of a disjoint union is a covering map into the union.**
The summand is clopen, and it is homeomorphic to its image. -/
theorem sumInl_comp {Y : Type*} [TopologicalSpace Y] {p : E → X} (hp : IsCoveringMap p) :
    IsCoveringMap (Sum.inl ∘ p : E → X ⊕ Y) :=
  (hp.homeomorph_comp Topology.IsEmbedding.inl.toHomeomorph).subtypeVal_comp isClopen_range_inl

/-- **A covering map into the right summand of a disjoint union is a covering map into the
union.** The summand is clopen, and it is homeomorphic to its image. -/
theorem sumInr_comp {Y : Type*} [TopologicalSpace Y] {p : E → Y} (hp : IsCoveringMap p) :
    IsCoveringMap (Sum.inr ∘ p : E → X ⊕ Y) :=
  (hp.homeomorph_comp Topology.IsEmbedding.inr.toHomeomorph).subtypeVal_comp isClopen_range_inr

/-- **The number of points in a fibre of a covering map is locally constant.** Over an evenly
covered neighbourhood all fibres are in bijection, so both the points whose fibre is in bijection
with `α` and the points whose fibre is not are open. -/
theorem isClopen_setOf_nonempty_fiber_equiv {p : E → X} (hp : IsCoveringMap p)
    (α : Type*) : IsClopen {x : X | Nonempty (p ⁻¹' {x} ≃ α)} := by
  have key : ∀ y : X, ∃ U : Set X, y ∈ U ∧ IsOpen U ∧
      ∀ z ∈ U, Nonempty (p ⁻¹' {z} ≃ p ⁻¹' {y}) := by
    intro y
    obtain ⟨hd, U, hyU, hU, hfU, H, hH⟩ := hp y
    exact ⟨U, hyU, hU, fun z hz =>
      ⟨(IsEvenlyCovered.fiberHomeomorph ⟨hd, U, hz, hU, hfU, H, hH⟩).toEquiv.symm⟩⟩
  refine ⟨?_, isOpen_iff_forall_mem_open.2 fun y ⟨ν⟩ => ?_⟩
  · refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun y hy => ?_)
    obtain ⟨U, hyU, hU, hUy⟩ := key y
    exact ⟨U, fun z hz ⟨ν⟩ => hy ⟨(hUy z hz).some.symm.trans ν⟩, hU, hyU⟩
  · obtain ⟨U, hyU, hU, hUy⟩ := key y
    exact ⟨U, fun z hz => ⟨(hUy z hz).some.trans ν⟩, hU, hyU⟩

/-- **Over a preconnected base, all fibres of a covering map are in bijection.** The points whose
fibre is in bijection with the fibre over `y` form a clopen set containing `y`, hence everything. -/
theorem nonempty_fiber_equiv [PreconnectedSpace X] {p : E → X}
    (hp : IsCoveringMap p) (x y : X) : Nonempty (p ⁻¹' {x} ≃ p ⁻¹' {y}) :=
  (hp.isClopen_setOf_nonempty_fiber_equiv (p ⁻¹' {y})).connectedComponent_subset
    (x := y) ⟨Equiv.refl _⟩
    (by simp only [PreconnectedSpace.connectedComponent_eq_univ, Set.mem_univ])

/-- **A covering map from a nonempty space onto a preconnected space is surjective:** every fibre
is in bijection with the fibre through a given point. -/
theorem surjective [PreconnectedSpace X] [Nonempty E] {p : E → X}
    (hp : IsCoveringMap p) : Function.Surjective p := fun x => by
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨ν⟩ := hp.nonempty_fiber_equiv x (p e)
  exact ⟨(ν.symm ⟨e, rfl⟩).val, (ν.symm ⟨e, rfl⟩).property⟩

/-- **The image of a covering map is clopen:** it is the complement of the clopen set of points
with empty fibre. -/
theorem isClopen_range {p : E → X} (hp : IsCoveringMap p) : IsClopen (range p) := by
  convert (hp.isClopen_setOf_nonempty_fiber_equiv Empty).compl using 1
  ext x
  refine ⟨fun ⟨e, he⟩ ⟨ν⟩ ↦ (ν ⟨e, he⟩).elim, fun h ↦ ?_⟩
  by_contra hx
  have : IsEmpty (p ⁻¹' {x}) := ⟨fun e ↦ hx ⟨e, e.property⟩⟩
  exact h ⟨Equiv.equivEmpty _⟩

/-- The image of a continuous section of a covering map is clopen. -/
theorem isClopen_range_of_rightInverse {p : E → X} (hp : IsCoveringMap p) {s : X → E}
    (hs : Continuous s) (hsp : Function.RightInverse s p) : IsClopen (range s) := by
  have hrange : range s = {e | (s ∘ p) e = id e} := by
    ext e
    exact ⟨by rintro ⟨x, rfl⟩; exact congrArg s (hsp x), fun h ↦ ⟨p e, h⟩⟩
  have hcomp : p ∘ s ∘ p = p ∘ id := funext fun e ↦ hsp (p e)
  rw [hrange]
  exact ⟨hp.isSeparatedMap.isClosed_eqLocus (hs.comp hp.continuous) continuous_id hcomp,
    hp.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus (hs.comp hp.continuous) continuous_id
      hcomp⟩

/-- **The image of a covering map from a preconnected space is a connected component:** it is
preconnected, and clopen by `IsCoveringMap.isClopen_range`. -/
theorem range_eq_connectedComponent [PreconnectedSpace E] {p : E → X} (hp : IsCoveringMap p)
    (e : E) : range p = connectedComponent (p e) :=
  ((isPreconnected_range hp.continuous).subset_connectedComponent (mem_range_self e)).antisymm
    (hp.isClopen_range.connectedComponent_subset (mem_range_self e))

end IsCoveringMap
