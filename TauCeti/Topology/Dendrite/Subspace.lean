/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Connected.Unicoherent.Basic
public import TauCeti.Topology.Dendrite.Basic
import TauCeti.Topology.Arc.Separation
import TauCeti.Topology.Connected.Unicoherent.JordanCurve

/-!
# Connected subsets of dendrites

In a dendrite the intersection of any family of connected sets is connected or empty, because it
contains the arc between any two of its points. It follows that connected subsets of a dendrite are
locally path-connected, and that the closed ones are dendrites. In particular a dendrite is
unicoherent, and so is every nonempty closed connected subset of it.

The circle shows that intersections of connected sets need not be connected or empty in other
continua: two closed half-circles meet in two points, so the circle is not unicoherent. The square
`[0, 1]²` shows that connected subsets need not be locally connected, even if they are closed.

## Main results

* `TauCeti.DendriteSpace.isPreconnected_sInter`, `IsPreconnected.inter`: in a dendrite, an
  intersection of preconnected sets is preconnected.
* `IsPreconnected.locallyPathConnectedSpace`, `IsPreconnected.locallyConnectedSpace`: a preconnected
  subset of a dendrite is locally path-connected, and so locally connected.
* `IsClosed.dendriteSpace`: a closed connected subset of a dendrite is a dendrite.
* `TauCeti.DendriteSpace.unicoherentSpace`: a dendrite is unicoherent.

The results on intersections and on local path-connectedness hold in every locally path-connected
Hausdorff space for sets in which any two distinct points are the ends of exactly one arc of the
space. In this form they are in `TauCeti.Topology.Arc.Separation`.

## References

* S. B. Nadler, *Continuum Theory: An Introduction*, Dekker, 1992, 10.6 and 10.10.
* A. Illanes, *Continuum Theory*, Springer, 2025, Exercises 7.34 and 7.38.

## Tags

dendrite, continuum, unicoherent, locally connected
-/

public section

open Set

variable {X : Type*} [TopologicalSpace X] [TauCeti.DendriteSpace X] {s t : Set X}

namespace TauCeti.DendriteSpace

/-- **Intersections of connected sets in dendrites.** In a dendrite, the intersection of any family
of preconnected sets is preconnected. -/
theorem isPreconnected_sInter {S : Set (Set X)} (hS : ∀ s ∈ S, IsPreconnected s) :
    IsPreconnected (⋂₀ S) := by
  obtain rfl | hne := S.eq_empty_or_nonempty
  · rw [sInter_empty]
    exact isPreconnected_univ
  · exact isPreconnected_sInter_of_forall_not_isJordanCurve hS hne not_isJordanCurve

/-- A dendrite is unicoherent. -/
instance (priority := 100) unicoherentSpace : UnicoherentSpace X :=
  .of_forall_not_isJordanCurve not_isJordanCurve

end TauCeti.DendriteSpace

/-- In a dendrite, the intersection of two preconnected sets is preconnected. -/
theorem IsPreconnected.inter (hs : IsPreconnected s) (ht : IsPreconnected t) :
    IsPreconnected (s ∩ t) :=
  hs.inter_of_forall_not_isJordanCurve ht TauCeti.DendriteSpace.not_isJordanCurve

/-- A preconnected subset of a dendrite is locally path-connected. -/
theorem IsPreconnected.locallyPathConnectedSpace (hs : IsPreconnected s) :
    LocallyPathConnectedSpace s :=
  hs.locallyPathConnectedSpace_of_existsUnique fun _ _ _ _ ↦
    TauCeti.DendriteSpace.existsUnique_isArcBetween_iff.2

/-- A preconnected subset of a dendrite is locally connected. -/
theorem IsPreconnected.locallyConnectedSpace (hs : IsPreconnected s) : LocallyConnectedSpace s :=
  have := hs.locallyPathConnectedSpace
  inferInstance

/-- **Subcontinua of dendrites are dendrites**: a closed connected subset of a dendrite is a
dendrite. -/
theorem IsClosed.dendriteSpace (hs : IsClosed s) (hsc : IsConnected s) :
    TauCeti.DendriteSpace s where
  toCompactSpace := isCompact_iff_compactSpace.1 hs.isCompact
  toConnectedSpace := isConnected_iff_connectedSpace.1 hsc
  toLocallyConnectedSpace := hsc.isPreconnected.locallyConnectedSpace
  not_isJordanCurve _ hC := TauCeti.DendriteSpace.not_isJordanCurve _
    (hC.image continuous_subtypeVal.continuousOn injOn_subtypeVal)
