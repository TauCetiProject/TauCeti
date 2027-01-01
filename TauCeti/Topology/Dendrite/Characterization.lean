/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Dendrite.Basic
import TauCeti.Topology.Arc.Separation
import TauCeti.Topology.JordanCurve.Separation

/-!
# Characterisations of dendrites among locally connected metric continua

A compact, connected, locally connected, metrizable space is a dendrite if and only if any two arcs
in it with the same ends are equal, and if and only if the intersection of any two closed
preconnected subsets is preconnected. By
`TauCeti.forall_isClosed_isPreconnected_inter_iff_forall_unicoherentSpace` the second condition says
that every nonempty closed connected subset is unicoherent.

Local connectedness is needed in both: the closed topologist's sine curve is a compact, connected,
metrizable space that satisfies both conditions, and it is not a dendrite.

## Main results

* `TauCeti.dendriteSpace_iff_forall_isArcBetween_eq`: a compact, connected, locally connected,
  metrizable space is a dendrite if and only if any two arcs with the same ends are equal.
* `TauCeti.dendriteSpace_iff_forall_isClosed_isPreconnected_inter`: a compact, connected, locally
  connected, metrizable space is a dendrite if and only if the intersection of any two closed
  preconnected subsets is preconnected.

The parts of the proofs that concern simple closed curves need neither compactness nor
metrizability. They are `TauCeti.forall_not_isJordanCurve_iff_forall_isArcBetween_eq`, for Hausdorff
spaces, and `TauCeti.forall_not_isJordanCurve_iff_forall_isClosed_isPreconnected_inter`, for locally
path-connected Hausdorff spaces.

## References

* G. T. Whyburn, *Analytic Topology*, AMS Colloquium Publications 28, 1942, Chapter V, (1.2).
* S. B. Nadler, *Continuum Theory: An Introduction*, Dekker, 1992, 10.35.
* K. Menger, *Kurventheorie*, Teubner, 1932, p. 306.

## Tags

dendrite, continuum, arc, unicoherent, locally connected
-/

public section

open TopologicalSpace

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
  [LocallyConnectedSpace X] [MetrizableSpace X]

/-- **Dendrites and arcs.** A compact, connected, locally connected, metrizable space is a dendrite
if and only if any two arcs in it with the same ends are equal as sets. -/
theorem dendriteSpace_iff_forall_isArcBetween_eq :
    DendriteSpace X ↔
      ∀ ⦃x y : X⦄ ⦃σ τ : Set X⦄, IsArcBetween x y σ → IsArcBetween x y τ → σ = τ :=
  dendriteSpace_iff_forall_not_isJordanCurve.trans
    forall_not_isJordanCurve_iff_forall_isArcBetween_eq

/-- **Dendrites and intersections of subcontinua.** A compact, connected, locally connected,
metrizable space is a dendrite if and only if the intersection of any two closed preconnected
subsets is preconnected. -/
theorem dendriteSpace_iff_forall_isClosed_isPreconnected_inter :
    DendriteSpace X ↔ ∀ ⦃s t : Set X⦄, IsClosed s → IsClosed t →
      IsPreconnected s → IsPreconnected t → IsPreconnected (s ∩ t) :=
  ⟨fun _ ↦ forall_not_isJordanCurve_iff_forall_isClosed_isPreconnected_inter.1
      DendriteSpace.not_isJordanCurve,
    fun h ↦ dendriteSpace_iff_forall_not_isJordanCurve.2
      (not_isJordanCurve_of_forall_isClosed_isPreconnected_inter h)⟩

end TauCeti
