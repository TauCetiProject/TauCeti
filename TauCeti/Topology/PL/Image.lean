/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PL.Compact
import TauCeti.Analysis.Convex.Polyhedron.Boundary.Compact
import TauCeti.Analysis.Convex.Polyhedron.Bounded
import TauCeti.Analysis.Convex.Polyhedron.Image

/-!
# Compact polyhedral images under PL maps

If a finite union of compact convex polyhedra in a Hausdorff real topological vector space
is nonempty, one of its pieces gives finite-dimensionality of the source. A PL map then has
a finite affine decomposition on the union. Cutting each source polyhedron by
the affine cells and mapping the intersections gives an exact finite union of
compact convex polyhedra in a finite-dimensional Hausdorff real topological vector
space. This applies to PL images of the ambient frontiers of compact convex polyhedra.

The planar motivation is the [polygonal trace] in `lean-low-dimensional-topology`,
defined as the finite union of a path's closed segments. The definition comes from
[Google DeepMind's PaperLib], distributed under the [Apache 2.0 license].

[polygonal trace]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Topology/SurfaceMappingClass/PlanarPolygonal.lean#L264-L268
[Google DeepMind's PaperLib]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Topology/SurfaceMappingClass/PlanarPolygonal.lean
[Apache 2.0 license]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/LICENSE
-/

public section

open Set

namespace TauCeti

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [T2Space F] [FiniteDimensional ℝ F] {f : E → F}

/-- A PL map sends a finite union of compact convex polyhedra to a finite union of compact
convex polyhedra. -/
theorem IsPLOn.exists_polyhedral_image {C : Finset (Set E)}
    (hf : IsPLOn f (⋃ P ∈ C, P)) (hC : ∀ P ∈ C, IsCompact P ∧ IsConvexPolyhedron P) :
    ∃ D : Finset (Set F),
      (∀ Q ∈ D, IsCompact Q ∧ IsConvexPolyhedron Q) ∧ (⋃ Q ∈ D, Q) = f '' (⋃ P ∈ C, P) := by
  classical
  rcases (⋃ P ∈ C, P).eq_empty_or_nonempty with hempty | ⟨x, hx⟩
  · exact ⟨∅, by simp, by simp [hempty]⟩
  obtain ⟨P, hP, hxP⟩ := mem_iUnion₂.mp hx
  obtain ⟨hcompact, hpoly⟩ := hC P hP
  have : FiniteDimensional ℝ E :=
    hpoly.finiteDimensional_of_isVonNBounded ⟨x, hxP⟩ (hcompact.isVonNBounded ℝ)
  obtain ⟨n, D, A, hD, hcover, heq⟩ := isPiecewiseAffineOn_iff.mp
    (hf.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      (C.isCompact_biUnion fun P hP => (hC P hP).1))
  let imageCell (p : C × Fin n) : Set F := A p.2 '' ((p.1 : Set E) ∩ D p.2)
  have hfinite : (range imageCell).Finite := finite_range imageCell
  refine ⟨hfinite.toFinset, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨⟨P, i⟩, rfl⟩ := hfinite.mem_toFinset.mp hQ
    obtain ⟨hcompact, hpoly⟩ := hC P P.property
    exact ⟨(hcompact.inter_right (hD i).isClosed).image (A i).continuous,
      by simpa only [ContinuousAffineMap.coe_toAffineMap] using
        (hpoly.inter (hD i)).image (A i).toAffineMap⟩
  · have hcells : (⋃ p : C × Fin n, (p.1 : Set E) ∩ D p.2) = ⋃ P ∈ C, P := by
      rw [iUnion_prod', ← iUnion_inter_iUnion, iUnion_subtype, inter_eq_left.mpr hcover]
    rw [← Finset.set_biUnion_coe, ← sUnion_eq_biUnion, hfinite.coe_toFinset, sUnion_range,
      ← hcells, image_iUnion]
    have hsub (P : C) : (P : Set E) ⊆ ⋃ Q ∈ C, Q :=
      Finset.subset_set_biUnion_of_mem (f := id) P.property
    exact iUnion_congr fun p => ((heq p.2).mono
      (inter_subset_inter_left _ (hsub p.1))).image_eq.symm

/-- The image of the ambient frontier of a compact convex polyhedron under a map that is PL
on the frontier is exactly a finite union of compact convex polyhedra. -/
theorem IsPLOn.exists_polyhedral_image_frontier {s : Set E}
    (hf : IsPLOn f (frontier s)) (hs : IsConvexPolyhedron s) (hcompact : IsCompact s) :
    ∃ D : Finset (Set F),
      (∀ Q ∈ D, IsCompact Q ∧ IsConvexPolyhedron Q) ∧ (⋃ Q ∈ D, Q) = f '' frontier s := by
  obtain ⟨C, hC, hfrontier⟩ := hs.exists_polyhedral_frontier hcompact
  rw [← hfrontier] at hf ⊢
  exact hf.exists_polyhedral_image hC

end TauCeti
