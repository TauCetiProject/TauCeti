/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

public import TauCeti.Topology.Connected.Unicoherent.Basic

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

## Main statements

* `Topology.IsQuotientMap.unicoherentSpace`: the image of a unicoherent space under a quotient map
  with preconnected fibres is unicoherent.
* `IsClosedMap.unicoherentSpace`: the image of a unicoherent space under a continuous closed
  surjection with preconnected fibres is unicoherent.

## References

* K. Kuratowski, _Topology_, Volume II, Academic Press, 1968, §46, I, Theorem 9 and §46, X,
  Theorem 3

The results of this file are adapted from an earlier Lean development by Paulo Duarte.

## Tags

unicoherent, connected, monotone map, quotient map, closed map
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
