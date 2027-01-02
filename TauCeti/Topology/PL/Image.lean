/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PL.Compact
import TauCeti.Analysis.Convex.Polyhedron.Frontier
import TauCeti.Analysis.Convex.Polyhedron.Bounded
import TauCeti.Analysis.Convex.Polyhedron.Image

/-!
# Polyhedral images under piecewise-affine and PL maps

Cutting each source polyhedron by the cells of a finite affine decomposition and mapping
the intersections gives an exact polyhedral cover of the image in a finite-dimensional
Hausdorff real topological vector space.

If a finite union of compact convex polyhedra in a Hausdorff real topological vector space
is nonempty, one of its pieces gives finite-dimensionality of the source. A PL map then has
a finite affine decomposition on the union. The image pieces are compact because they are
closed subsets of a compact image. This applies to PL images of the ambient frontiers of
compact convex polyhedra.

## Main results

* `TauCeti.IsPiecewiseAffineOn.exists_polyhedral_image` covers the image of a finite union of
  convex polyhedra.
* `TauCeti.IsPLOn.exists_polyhedral_image` gives a compact cover for the PL image of a finite
  union of compact convex polyhedra.
* `TauCeti.IsPLOn.exists_polyhedral_image_frontier` gives a compact cover for the PL image of
  the ambient frontier of a compact convex polyhedron.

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
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [T2Space F] [FiniteDimensional ℝ F] {f : E → F}

/-- A map that is piecewise affine on a finite union of convex polyhedra sends that union to
another finite union of convex polyhedra. -/
theorem IsPiecewiseAffineOn.exists_polyhedral_image {C : Finset (Set E)}
    (hf : IsPiecewiseAffineOn f (⋃ P ∈ C, P)) (hC : ∀ P ∈ C, IsConvexPolyhedron P) :
    ∃ D : Finset (Set F), (∀ Q ∈ D, IsConvexPolyhedron Q) ∧
      (⋃ Q ∈ D, Q) = f '' (⋃ P ∈ C, P) := by
  classical
  obtain ⟨n, D, A, hD, hcover, heq⟩ := isPiecewiseAffineOn_iff.mp hf
  let imageCell (p : C × Fin n) : Set F := A p.2 '' ((p.1 : Set E) ∩ D p.2)
  refine ⟨Finset.univ.image imageCell, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨⟨P, i⟩, _, rfl⟩ := Finset.mem_image.mp hQ
    simpa only [ContinuousAffineMap.coe_toAffineMap] using
      ((hC P P.property).inter (hD i)).image (A i).toAffineMap
  · rw [Finset.set_biUnion_finset_image]
    simp only [Finset.mem_univ, iUnion_true]
    have hcells : (⋃ p : C × Fin n, (p.1 : Set E) ∩ D p.2) = ⋃ P ∈ C, P := by
      rw [iUnion_prod', ← iUnion_inter_iUnion, iUnion_subtype, inter_eq_left.mpr hcover]
    rw [← hcells, image_iUnion]
    have hsub (P : C) : (P : Set E) ⊆ ⋃ Q ∈ C, Q :=
      Finset.subset_set_biUnion_of_mem (f := id) P.property
    exact iUnion_congr fun p => ((heq p.2).mono
      (inter_subset_inter_left _ (hsub p.1))).image_eq.symm

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

private theorem IsPLOn.exists_polyhedral_image_of_isCompact {C : Finset (Set E)}
    (hf : IsPLOn f (⋃ P ∈ C, P)) (hC : ∀ P ∈ C, IsConvexPolyhedron P)
    (hcompact : IsCompact (⋃ P ∈ C, P)) :
    ∃ D : Finset (Set F),
      (∀ Q ∈ D, IsCompact Q ∧ IsConvexPolyhedron Q) ∧ (⋃ Q ∈ D, Q) = f '' (⋃ P ∈ C, P) := by
  rcases (⋃ P ∈ C, P).eq_empty_or_nonempty with hempty | ⟨x, hx⟩
  · exact ⟨∅, by simp, by simp [hempty]⟩
  obtain ⟨P, hP, hxP⟩ := mem_iUnion₂.mp hx
  have hPsub : P ⊆ ⋃ Q ∈ C, Q := Finset.subset_set_biUnion_of_mem (f := id) hP
  have : FiniteDimensional ℝ E :=
    (hC P hP).finiteDimensional_of_isVonNBounded ⟨x, hxP⟩
      ((hcompact.isVonNBounded ℝ).subset hPsub)
  obtain ⟨D, hD, himage⟩ :=
    (hf.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hcompact).exists_polyhedral_image hC
  have hcompactImage := hcompact.image_of_continuousOn hf.continuousOn
  refine ⟨D, ?_, himage⟩
  intro Q hQ
  have hpoly := hD Q hQ
  have hQsub : Q ⊆ f '' (⋃ P ∈ C, P) := himage ▸ Finset.subset_set_biUnion_of_mem (f := id) hQ
  exact ⟨hcompactImage.of_isClosed_subset hpoly.isClosed hQsub, hpoly⟩

/-- A PL map sends a finite union of compact convex polyhedra to a finite union of compact
convex polyhedra. -/
theorem IsPLOn.exists_polyhedral_image {C : Finset (Set E)}
    (hf : IsPLOn f (⋃ P ∈ C, P)) (hC : ∀ P ∈ C, IsCompact P ∧ IsConvexPolyhedron P) :
    ∃ D : Finset (Set F),
      (∀ Q ∈ D, IsCompact Q ∧ IsConvexPolyhedron Q) ∧ (⋃ Q ∈ D, Q) = f '' (⋃ P ∈ C, P) :=
  hf.exists_polyhedral_image_of_isCompact (fun P hP => (hC P hP).2)
    (C.isCompact_biUnion fun P hP => (hC P hP).1)

/-- The image of the ambient frontier of a compact convex polyhedron under a map that is PL
on the frontier is exactly a finite union of compact convex polyhedra. -/
theorem IsPLOn.exists_polyhedral_image_frontier {s : Set E}
    (hf : IsPLOn f (frontier s)) (hs : IsConvexPolyhedron s) (hcompact : IsCompact s) :
    ∃ D : Finset (Set F),
      (∀ Q ∈ D, IsCompact Q ∧ IsConvexPolyhedron Q) ∧ (⋃ Q ∈ D, Q) = f '' frontier s := by
  obtain ⟨C, hC, hfrontier⟩ := hs.exists_polyhedral_frontier
  have hcompactFrontier : IsCompact (frontier s) :=
    hcompact.of_isClosed_subset isClosed_frontier hs.isClosed.frontier_subset
  rw [← hfrontier] at hf hcompactFrontier ⊢
  exact hf.exists_polyhedral_image_of_isCompact hC hcompactFrontier

end TauCeti
