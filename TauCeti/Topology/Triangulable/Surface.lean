/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocallyPlanar
public import TauCeti.Topology.Triangulable.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
import TauCeti.Topology.TameDisc.RegularCell
import TauCeti.Topology.Triangulable.RegularCell

/-!
# Compact surfaces can be triangulated

This file proves that a compact Hausdorff surface without boundary is triangulable
(`TauCeti.isTriangulable_of_finrank_eq_two_of_chartedSpace`), the compact case without boundary of
Radó's theorem. No smooth structure, orientation, countability or connectedness is assumed.

The surface has a finite regular cell decomposition into points, arcs and discs
(`TauCeti.IsLocallyPlanar.exists_regularCellDecomposition`), and a space with such a decomposition
is triangulated by the chains of its cells
(`TauCeti.RegularCellDecomposition.realizationHomeomorph`).

The triangulation is by a finite simplicial complex of dimension at most two
(`TauCeti.exists_finite_realization_homeomorph_of_finrank_eq_two_of_chartedSpace`). The theorem does
not record that every edge lies in exactly two triangles, or that the links of the vertices are
circles; and surfaces with boundary are not treated.

## Main results

* `TauCeti.exists_finite_realization_homeomorph_of_finrank_eq_two_of_chartedSpace`: a compact
  surface is homeomorphic to the realization of a finite simplicial complex of dimension at most
  two.
* `TauCeti.isTriangulable_of_finrank_eq_two_of_chartedSpace`: **compact surfaces without boundary
  are triangulable**.

## References

* J. Gallier, D. Xu, *A Guide to the Classification Theorem for Compact Surfaces*, Springer (2013),
  Appendix E, Theorem E.3.
-/

public section

open Set

universe t u

namespace TauCeti

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- A compact Hausdorff space that is locally planar is homeomorphic to the geometric realization of
a finite simplicial complex, all of whose simplices have at most three vertices. -/
theorem IsLocallyPlanar.exists_finite_realization_homeomorph [CompactSpace X]
    (hX : IsLocallyPlanar X) :
    ∃ (ι : Type u) (_ : Finite ι) (K : AbstractSimplicialComplex ι),
      (∀ s ∈ K, s.card ≤ 3) ∧ Nonempty (AbstractSimplicialComplex.Realization K ≃ₜ X) := by
  obtain ⟨ι, hι, n, _, D, hmono, hn, -⟩ := hX.exists_regularCellDecomposition
  refine ⟨ι, hι, AbstractSimplicialComplex.orderComplex ι, fun s hs ↦ ?_,
    ⟨D.realizationHomeomorph⟩⟩
  -- The simplices are chains of cells, on which the dimension is injective.
  have hinj : InjOn n s := fun i hi j hj hij ↦ by
    by_contra hne
    rcases AbstractSimplicialComplex.le_or_le_of_mem_orderComplex hs hi hj with h | h
    exacts [(hmono (h.lt_of_ne hne)).ne hij, (hmono (h.lt_of_ne' hne)).ne' hij]
  exact (Finset.card_le_card_of_injOn (t := Finset.range 3) n
    (fun i _ ↦ by simpa using (hn i).trans_lt (by decide : 2 < 3)) hinj).trans
      (Finset.card_range 3).le

/-- A compact Hausdorff space that is locally planar is triangulable. -/
theorem IsLocallyPlanar.isTriangulable [CompactSpace X] (hX : IsLocallyPlanar X) :
    IsTriangulable.{t} X := by
  obtain ⟨ι, _, n, _, D, -⟩ := hX.exists_regularCellDecomposition
  exact D.isTriangulable

/-- **Compact surfaces have finite triangulations** (Radó): a compact Hausdorff space charted on a
two-dimensional real normed space is homeomorphic to the geometric realization of a finite
simplicial complex, all of whose simplices have at most three vertices. -/
theorem exists_finite_realization_homeomorph_of_finrank_eq_two_of_chartedSpace [CompactSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : Module.finrank ℝ E = 2)
    [ChartedSpace E X] :
    ∃ (ι : Type u) (_ : Finite ι) (K : AbstractSimplicialComplex ι),
      (∀ s ∈ K, s.card ≤ 3) ∧ Nonempty (AbstractSimplicialComplex.Realization K ≃ₜ X) :=
  (isLocallyPlanar_of_chartedSpace hE X).exists_finite_realization_homeomorph

/-- **Compact surfaces without boundary are triangulable** (Radó): a compact Hausdorff space charted
on a two-dimensional real normed space, for instance a compact Riemann surface, is homeomorphic to
the geometric realization of an abstract simplicial complex. -/
theorem isTriangulable_of_finrank_eq_two_of_chartedSpace [CompactSpace X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : Module.finrank ℝ E = 2) [ChartedSpace E X] :
    IsTriangulable.{t} X :=
  (isLocallyPlanar_of_chartedSpace hE X).isTriangulable

end TauCeti
