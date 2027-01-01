/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import TauCeti.Geometry.Manifold.LocallyPlanar
public import TauCeti.Topology.Arc.FiniteCrossing
public import TauCeti.Topology.JordanCurve.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex.Basic
import TauCeti.Topology.TameDisc.RegularCell
import TauCeti.Topology.Triangulable.RegularCell

/-!
# Compact subsurfaces can be triangulated with their frontier as a subcomplex

Let `S` be a compact subset of a Hausdorff surface without boundary that is the closure of its
interior, and suppose that its frontier is the union of finitely many tame Jordan curves with finite
pairwise intersections. This file proves that `S` is homeomorphic to the realization of a finite
simplicial complex of dimension at most two, such that the frontier of `S` corresponds to a full
subcomplex (`TauCeti.IsLocallyPlanar.exists_finite_triangulation_of_isCompact`).

This is the part of the triangulation theorem for compact surfaces with boundary that takes place
inside a surface without boundary. An abstract surface with boundary, and its links, are not treated
here.

Here a curve is tame if it satisfies the condition `TauCeti.HasFiniteCrossings`: near all but
finitely many points of the surface, any two points are equal or joined by a short arc that meets
the curve in finitely many points. The frontiers of tame discs have this property
(`TauCeti.IsTameDisc.hasFiniteCrossings_frontier`).

## Main results

* `TauCeti.IsLocallyPlanar.exists_finite_triangulation_of_isCompact`: the triangulation of a compact
  subsurface that is bounded by such curves, with its frontier as a full subcomplex.

## References

* J. Gallier, D. Xu, *A Guide to the Classification Theorem for Compact Surfaces*, Springer (2013),
  Appendix E, Theorem E.3.
-/

public section

open Set

universe u

namespace TauCeti

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- **Triangulation of a compact subsurface relative to its frontier.** Let `S` be a compact subset
of a locally planar Hausdorff space that is the closure of its interior and whose frontier is the
union of finitely many Jordan curves that can be crossed finitely often and have finite pairwise
intersections. Then `S` is homeomorphic to the realization of a finite simplicial complex, all of
whose simplices have at most three vertices. The points of the frontier of `S` correspond to the
points of the full subcomplex on a set `J` of vertices. -/
theorem IsLocallyPlanar.exists_finite_triangulation_of_isCompact (hX : IsLocallyPlanar X)
    {S : Set X} (hS : IsCompact S) (hSc : closure (interior S) = S) {𝓑 : Set (Set X)}
    (h𝓑 : 𝓑.Finite) (h𝓑J : ∀ B ∈ 𝓑, IsJordanCurve B) (h𝓑f : ∀ B ∈ 𝓑, HasFiniteCrossings B)
    (h𝓑pw : 𝓑.Pairwise fun B B' ↦ (B ∩ B').Finite) (hfr : frontier S = ⋃₀ 𝓑) :
    ∃ (ι : Type u) (_ : Finite ι) (K : AbstractSimplicialComplex ι)
      (e : AbstractSimplicialComplex.Realization K ≃ₜ S) (J : Set ι),
      (∀ s ∈ K, s.card ≤ 3) ∧ ∀ x, (e x : X) ∈ frontier S ↔ ↑x.val.support ⊆ J := by
  obtain ⟨ι, hι, n, _, C, hmono, hn, -, J, hJ⟩ :=
    hX.exists_regularCellDecomposition_of_isCompact hS hSc h𝓑 h𝓑J h𝓑f h𝓑pw hfr
  refine ⟨ι, hι, AbstractSimplicialComplex.orderComplex ι, C.realizationHomeomorph,
    {i | ∃ j ∈ J, i ≤ j}, fun s hs ↦ ?_, fun x ↦ ?_⟩
  · exact AbstractSimplicialComplex.card_le_of_mem_orderComplex hmono hn hs
  · rw [← mem_preimage, hJ, C.realizationHomeomorph_mem_biUnion_closedCell_iff]
    simp [subset_def]

end TauCeti
