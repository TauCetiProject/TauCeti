/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import TauCeti.Topology.Arc.Basic
import TauCeti.Topology.Connected.CompletelyMetrizable
import TauCeti.Topology.JordanCurve.Separation
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact
import TauCeti.Topology.UnitInterval.PathConnected

/-!
# Dendrites

A *dendrite* is a compact, connected, locally connected, metrizable space that contains no simple
closed curve, that is, no Jordan curve in the sense of `TauCeti.IsJordanCurve`. So a dendrite can
branch, but it does not close up: any two distinct points of it are the ends of exactly one arc.

A one-point space and the unit interval are dendrites. The empty space, which is not connected, and
the circle are not.

## Main definitions

* `TauCeti.DendriteSpace X`: the space `X` is a dendrite.

## Main results

* `TauCeti.dendriteSpace_iff_forall_not_isJordanCurve`: a compact, connected, locally connected,
  metrizable space is a dendrite if and only if it contains no simple closed curve.
* `TauCeti.dendriteSpace_iff_forall_isArcBetween_eq`: a compact, connected, locally connected,
  metrizable space is a dendrite if and only if any two arcs with the same ends are equal.
* `Homeomorph.dendriteSpace_iff`: being a dendrite is invariant under homeomorphisms.
* `TauCeti.DendriteSpace.of_subsingleton`, `TauCeti.dendriteSpace_unitInterval`: a one-point space
  and the unit interval are dendrites.
* `TauCeti.DendriteSpace.isCompletelyMetrizableSpace`,
  `TauCeti.DendriteSpace.locallyPathConnectedSpace`, `TauCeti.DendriteSpace.pathConnectedSpace`: a
  dendrite is completely metrizable, locally path-connected and path-connected.
* `TauCeti.DendriteSpace.existsUnique_isArcBetween_iff`: two points of a dendrite are the ends of
  exactly one arc if and only if they are distinct.

## Implementation notes

`TauCeti.DendriteSpace` extends the classes for its four topological properties, so the instances
for them apply to a dendrite. A dendrite carries no chosen metric.

## References

* T. Wazewski, *Sur les courbes de Jordan ne renfermant aucune courbe simple fermée de Jordan*,
  thesis, Université de Paris, 1923, Part C.
* K. Kuratowski, *Topology*, Volume II, Academic Press, 1968, §51, VI.
* S. B. Nadler, *Continuum Theory: An Introduction*, Dekker, 1992, Chapter X.
* G. T. Whyburn, *Analytic Topology*, AMS Colloquium Publications 28, 1942, Chapter V, (1.2), for
  the characterisation by arcs.
* K. Menger, *Kurventheorie*, Teubner, 1932, p. 306, for the characterisation by arcs.

## Tags

dendrite, continuum, arc, simple closed curve
-/

public section

open Function Set TopologicalSpace

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A **dendrite** is a compact, connected, locally connected, metrizable space that contains no
simple closed curve.

A one-point space is a dendrite, and the empty space is not, since a connected space is nonempty.

None of the five conditions follows from the other four. The real line is not compact, and the
discrete space with two points is not connected. The union of the segments in the plane from
`(0, 1)` to `(0, 0)` and to the points `(1 / n, 0)`, `n ≥ 1`, is not locally connected. The square
`[0, 1]²` with the topology of the lexicographic order is not metrizable. The circle is a simple
closed curve. Each of these spaces satisfies the other four conditions. -/
class DendriteSpace (X : Type*) [TopologicalSpace X] : Prop extends CompactSpace X,
    ConnectedSpace X, LocallyConnectedSpace X, MetrizableSpace X where
  /-- A dendrite contains no simple closed curve. -/
  not_isJordanCurve : ∀ C : Set X, ¬ IsJordanCurve C

-- see Note [lower instance priority]
attribute [instance 100] DendriteSpace.toCompactSpace DendriteSpace.toConnectedSpace
  DendriteSpace.toLocallyConnectedSpace DendriteSpace.toMetrizableSpace

/-- A compact, connected, locally connected, metrizable space is a dendrite if and only if it
contains no simple closed curve. -/
theorem dendriteSpace_iff_forall_not_isJordanCurve [CompactSpace X] [ConnectedSpace X]
    [LocallyConnectedSpace X] [MetrizableSpace X] :
    DendriteSpace X ↔ ∀ C : Set X, ¬ IsJordanCurve C :=
  ⟨fun _ ↦ DendriteSpace.not_isJordanCurve, fun h ↦ { not_isJordanCurve := h }⟩

/-- **Dendrites and arcs.** A compact, connected, locally connected, metrizable space is a dendrite
if and only if any two arcs in it with the same ends are equal as sets. -/
theorem dendriteSpace_iff_forall_isArcBetween_eq [CompactSpace X] [ConnectedSpace X]
    [LocallyConnectedSpace X] [MetrizableSpace X] : DendriteSpace X ↔
      ∀ ⦃x y : X⦄ ⦃σ τ : Set X⦄, IsArcBetween x y σ → IsArcBetween x y τ → σ = τ :=
  dendriteSpace_iff_forall_not_isJordanCurve.trans
    forall_not_isJordanCurve_iff_forall_isArcBetween_eq

/-- A space homeomorphic to a dendrite is a dendrite. -/
protected theorem _root_.Homeomorph.dendriteSpace [DendriteSpace X] (e : X ≃ₜ Y) :
    DendriteSpace Y where
  toCompactSpace := e.compactSpace
  toConnectedSpace := e.surjective.connectedSpace e.continuous
  toLocallyConnectedSpace := e.symm.locallyConnectedSpace
  toMetrizableSpace := e.symm.isEmbedding.metrizableSpace
  not_isJordanCurve _ hC :=
    DendriteSpace.not_isJordanCurve _ ((isJordanCurve_image_homeomorph_iff e.symm).2 hC)

/-- Of two homeomorphic spaces, one is a dendrite if and only if the other is. -/
theorem _root_.Homeomorph.dendriteSpace_iff (e : X ≃ₜ Y) : DendriteSpace X ↔ DendriteSpace Y :=
  ⟨fun _ ↦ e.dendriteSpace, fun _ ↦ e.symm.dendriteSpace⟩

/-- A one-point space is a dendrite. -/
instance (priority := 100) DendriteSpace.of_subsingleton [Subsingleton X] [Nonempty X] :
    DendriteSpace X where
  toNonempty := ‹_›
  not_isJordanCurve C hC := hC.not_subsingleton C.subsingleton_of_subsingleton

/-- The unit interval is a dendrite. -/
instance dendriteSpace_unitInterval : DendriteSpace unitInterval where
  not_isJordanCurve := Set.not_isJordanCurve_of_linearOrder

namespace DendriteSpace

/-- A dendrite is completely metrizable. -/
instance (priority := 100) isCompletelyMetrizableSpace [DendriteSpace X] :
    IsCompletelyMetrizableSpace X :=
  isCompletelyMetrizableSpace_of_weaklyLocallyCompactSpace X

/-- A dendrite is locally path-connected. -/
instance (priority := 100) locallyPathConnectedSpace [DendriteSpace X] :
    LocallyPathConnectedSpace X :=
  locallyPathConnectedSpace_of_isCompletelyPseudoMetrizableSpace X

/-- A dendrite is path-connected. -/
instance (priority := 100) pathConnectedSpace [DendriteSpace X] : PathConnectedSpace X :=
  pathConnectedSpace_iff_connectedSpace.2 inferInstance

/-- **Arcs in dendrites are unique.** Two points of a dendrite are the ends of exactly one arc if
and only if they are distinct. -/
@[simp]
theorem existsUnique_isArcBetween_iff [DendriteSpace X] {x y : X} :
    (∃! σ, IsArcBetween x y σ) ↔ x ≠ y :=
  (TauCeti.existsUnique_isArcBetween_iff not_isJordanCurve).trans
    (and_iff_right (PathConnectedSpace.joined x y))

end DendriteSpace

end TauCeti
