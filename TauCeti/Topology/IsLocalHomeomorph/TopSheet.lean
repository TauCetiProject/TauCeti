/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.IsLocalHomeomorph
public import TauCeti.Topology.Maps.Proper.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.Compact
import TauCeti.Topology.Maps.IsOpenMap

/-!
# The top sheet of a proper local homeomorphism with a separating height

Let `g : X → Y` be a proper local homeomorphism and `h : X → H` a continuous height in a
linearly ordered space with closed order relation. Suppose `(g, h)` is injective, so height
separates points in each fiber. The *top sheet* consists of points highest in their fiber.
It is open and closed. A preconnected subset meeting it lies in it and projects injectively.
If all fibers over a region are nonempty and lie in one preconnected core, the projection
over that region is bijective. A proper local homeomorphism from a nonempty domain into a
preconnected base supplies the coverage hypothesis via its clopen range.

These results apply to a projection defined only on a region `S` over a base region `B` by
using the subtype spaces `X := S` and `Y := B`. Openness of the top sheet in `S` gives
ambient openness when `S` is open, by the open embedding of the subtype.
For an embedded surface in ℝ³ whose orthogonal projection onto a plane satisfies these
hypotheses, the height in a fixed unit normal direction separates points in each fiber.
A connected piece containing a point highest in its fiber within `S` is then a graph over
its projected image.

## Main results

* `IsLocalHomeomorph.injOn_of_isPreconnected_of_isMaxOn_fiber`: injectivity on a preconnected
  set containing a point highest in its fiber.
* `IsLocalHomeomorph.bijOn_preimage_of_isPreconnected_of_preimage_subset`: bijectivity over a
  covered region whose fibers lie in one preconnected core.
* `IsLocalHomeomorph.bijOn_preimage_of_isConnected_of_preimage_subset`: the corollary for a
  preconnected base.
-/

public section

open Set

variable {X Y H : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [LinearOrder H] [TopologicalSpace H] [OrderClosedTopology H] {g : X → Y} {h : X → H}

/-- A proper local homeomorphism with a continuous height separating points in each fiber is
injective on any preconnected set containing a point highest in its fiber in the whole domain.
The height may take values in any linear order with closed order relation. -/
theorem IsLocalHomeomorph.injOn_of_isPreconnected_of_isMaxOn_fiber
    (hg : IsLocalHomeomorph g) (hproper : IsProperMap g) (hh : Continuous h)
    (hgh : Function.Injective (fun x ↦ (g x, h x))) {S₀ : Set X}
    (hS₀ : IsPreconnected S₀) {x₀ : X} (hx₀ : x₀ ∈ S₀)
    (hmax : IsMaxOn h (g ⁻¹' {g x₀}) x₀) : InjOn g S₀ := by
  have hsub : S₀ ⊆ {x | IsMaxOn h (g ⁻¹' {g x}) x} :=
    hS₀.subset_isClopen
      ⟨hg.isOpenMap.isClosed_setOf_isMaxOn_fiber hg.continuous hh,
        hproper.isOpen_setOf_isMaxOn_fiber hg.isLocallyInjective hh hgh⟩ ⟨x₀, hx₀, hmax⟩
  intro x hx y hy hxy
  apply hgh
  refine Prod.ext hxy (le_antisymm ?_ ?_)
  · exact isMaxOn_iff.mp (hsub hy) x (by
      simpa only [mem_preimage, mem_singleton_iff] using hxy)
  · exact isMaxOn_iff.mp (hsub hx) y (by
      simpa only [mem_preimage, mem_singleton_iff] using hxy.symm)

/-- A proper local homeomorphism with a continuous height separating points in each fiber
projects bijectively over a covered region `B₀` whose full preimage lies in one preconnected
core `D`. -/
theorem IsLocalHomeomorph.bijOn_preimage_of_isPreconnected_of_preimage_subset
    (hg : IsLocalHomeomorph g) (hproper : IsProperMap g) (hh : Continuous h)
    (hgh : Function.Injective (fun x ↦ (g x, h x))) {B₀ : Set Y} {D : Set X}
    (hD : IsPreconnected D) (hcover : B₀ ⊆ range g) (hcore : g ⁻¹' B₀ ⊆ D) :
    BijOn g (g ⁻¹' B₀) B₀ := by
  refine ⟨mapsTo_preimage g B₀, fun x hx y hy hxy ↦ ?_, ?_⟩
  · have hxfiber : x ∈ g ⁻¹' {g x} := mem_preimage.mpr (mem_singleton _)
    obtain ⟨z, hz, hzmax⟩ :=
      (hproper.isCompact_preimage (isCompact_singleton (x := g x))).exists_isMaxOn
        ⟨x, hxfiber⟩ hh.continuousOn
    have heq : g z = g x := mem_singleton_iff.mp (mem_preimage.mp hz)
    have hzD : z ∈ D := hcore (by simpa only [mem_preimage, heq] using hx)
    have hzmax' : IsMaxOn h (g ⁻¹' {g z}) z := by simpa only [heq] using hzmax
    exact hg.injOn_of_isPreconnected_of_isMaxOn_fiber hproper hh hgh hD
      hzD hzmax' (hcore hx) (hcore hy) hxy
  · rw [SurjOn, image_preimage_eq_of_subset hcover]

/-- Over a preconnected base, the nonempty clopen range of a proper local homeomorphism is
the whole base. Thus, with a continuous separating height, the projection is bijective
over any region whose full preimage lies in a connected core. -/
theorem IsLocalHomeomorph.bijOn_preimage_of_isConnected_of_preimage_subset [PreconnectedSpace Y]
    (hg : IsLocalHomeomorph g) (hproper : IsProperMap g) (hh : Continuous h)
    (hgh : Function.Injective (fun x ↦ (g x, h x))) {B₀ : Set Y} {D : Set X}
    (hD : IsConnected D) (hcore : g ⁻¹' B₀ ⊆ D) : BijOn g (g ⁻¹' B₀) B₀ := by
  obtain ⟨x, _⟩ := hD.nonempty
  have hrange : range g = univ :=
    IsClopen.eq_univ ⟨hproper.isClosedMap.isClosed_range, hg.isOpenMap.isOpen_range⟩
      ⟨g x, mem_range_self x⟩
  exact hg.bijOn_preimage_of_isPreconnected_of_preimage_subset hproper hh hgh
    hD.isPreconnected (hrange.symm ▸ subset_univ B₀) hcore
