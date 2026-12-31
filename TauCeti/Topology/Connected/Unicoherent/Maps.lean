/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

public import TauCeti.Topology.Connected.Unicoherent.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.ZMod
import TauCeti.Topology.Connected.Unicoherent.Cocycle

/-!
# Images of unicoherent spaces

A continuous map is _monotone_ if its fibres are connected. A quotient map with connected fibres
pulls closed connected sets back to closed connected sets, so it carries unicoherence from its
source to its target. For example, collapsing a connected subset of a unicoherent space to a point
gives a unicoherent space. The theorem applies to closed continuous surjections with connected
fibres, and in particular to every continuous surjection with connected fibres from a compact
unicoherent space onto a Hausdorff space.

Connectedness of the fibres cannot be dropped: identifying the endpoints of a closed interval, which
is unicoherent, gives a circle, which is not.

There is no condition on the fibres for a retraction, that is, a continuous map with a continuous
right inverse, but then the source is assumed to be locally connected. This cannot be dropped. Let
`T` be the union of the unit circle and a ray `t ↦ (1 + exp (-t)) * exp (t * I)`, `t ≥ 0`, that
winds towards it. A closed connected subset of `T` that meets both the ray and the circle consists
of the circle and a final segment of the ray, so `T` is unicoherent. But the radial projection is a
retraction of `T` onto the circle.

## Main statements

* `Topology.IsQuotientMap.unicoherentSpace`: the image of a unicoherent space under a quotient map
  with preconnected fibres is unicoherent.
* `IsClosedMap.unicoherentSpace`: the image of a unicoherent space under a continuous closed
  surjection with preconnected fibres is unicoherent.
* `Function.LeftInverse.unicoherentSpace`: a retract of a unicoherent, locally connected space is
  unicoherent.

## References

* K. Kuratowski, _Topology_, Volume II, Academic Press, 1968, §46, I, Theorem 9 and §46, X,
  Theorem 3; §57, I, Theorem 2 (the analogue for retracts and maps to the circle)
* S. Eilenberg, _Transformations continues en circonférence et la topologie du plan_, Fund. Math. 26
  (1936), 61–112, Théorème 7 (the same analogue, for metric spaces)

The results of this file are adapted from an earlier Lean development by Paulo Duarte.

## Tags

unicoherent, connected, monotone map, quotient map, closed map, retract
-/

public section

open Set TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [UnicoherentSpace X] {f : X → Y}

/-- The image of a unicoherent space under a quotient map with preconnected fibres is
unicoherent. -/
theorem Topology.IsQuotientMap.unicoherentSpace (hf : IsQuotientMap f)
    (hfib : ∀ y, IsPreconnected (f ⁻¹' {y})) : UnicoherentSpace Y := by
  refine unicoherentSpace_iff_isConnected_inter.2
    ⟨hf.surjective.connectedSpace hf.continuous, fun s t hsc htc hs ht h ↦ ?_⟩
  have key {r : Set Y} (hrc : IsClosed r) (hr : IsConnected r) : IsConnected (f ⁻¹' r) :=
    hf.isCoinducing.isConnected_preimage_of_isClosed
      (fun y ↦ ⟨(singleton_nonempty y).preimage hf.surjective, hfib y⟩) hrc hr
  rw [← image_preimage_eq (s ∩ t) hf.surjective]
  exact ((key hsc hs).inter_of_union_eq_univ (key htc ht) (hsc.preimage hf.continuous)
    (htc.preimage hf.continuous) (by rw [← preimage_union, h, preimage_univ])).image f
      hf.continuous.continuousOn

/-- The image of a unicoherent space under a continuous closed surjection with preconnected fibres
is unicoherent. -/
theorem IsClosedMap.unicoherentSpace (hcl : IsClosedMap f) (hf : Continuous f)
    (hsurj : Function.Surjective f) (hfib : ∀ y, IsPreconnected (f ⁻¹' {y})) :
    UnicoherentSpace Y :=
  (hcl.isQuotientMap hf hsurj).unicoherentSpace hfib

/-- A retract of a unicoherent, locally connected space is unicoherent: if a continuous map `r` from
such a space has a continuous right inverse `i`, then its target is unicoherent. -/
theorem Function.LeftInverse.unicoherentSpace [LocallyConnectedSpace X] {r : X → Y} {i : Y → X}
    (h : Function.LeftInverse r i) (hr : Continuous r) (hi : Continuous i) :
    UnicoherentSpace Y := by
  have := h.surjective.connectedSpace hr
  refine .of_forall_exists_continuousOn_eq_add (A := ZMod 2) fun U V hU hV hUV g hg ↦ ?_
  -- Pull the cocycle back along `r`, split it on `X`, and pull the splitting back along `i`.
  obtain ⟨a, b, ha, hb, hab⟩ := (hU.preimage hr).exists_continuousOn_eq_add (hV.preimage hr)
    (by rw [← preimage_union, hUV, preimage_univ])
    (hg.comp hr.continuousOn (mapsTo_preimage r (U ∩ V)))
  have hir (W : Set Y) : MapsTo i W (r ⁻¹' W) := fun _ ↦ h.mem_preimage_iff.2
  exact ⟨a ∘ i, b ∘ i, ha.comp hi.continuousOn (hir U), hb.comp hi.continuousOn (hir V),
    fun y hy ↦ by simpa [h y] using hab (i y) (hir _ hy)⟩
