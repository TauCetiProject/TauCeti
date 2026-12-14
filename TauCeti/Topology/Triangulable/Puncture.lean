/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Triangulable.Vertices
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Complement
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Vertex

/-!
# Finite punctures of compact triangulable spaces

Every finite set of points of a compact triangulable space is the image of a set of vertices in
some finite triangulation: subdivide stellarly at the open simplex containing each point and move
the new vertex onto it inside that open simplex
(`AbstractSimplicialComplex.exists_homeomorph_subset_range_vertex`). The points may lie anywhere,
for instance on the boundary of a manifold with boundary, and no manifold structure is assumed.

Consequently a compact triangulable space remains of finite CW type after deleting any finite set:
in the new triangulation the complement is the realization minus a set of vertices, which has
finite CW type by `AbstractSimplicialComplex.instFiniteCWTypeComplVertexImage`. This supplies
finite CW models for punctured compact surfaces, for instance the base of a branched cover with
its branch values removed, in Euler-characteristic calculations.

## Main results

* `Set.Finite.exists_triangulation_vertex_image`: a finite subset of a compact triangulable space
  is the image of a set of vertices of a finite triangulation.
* `Set.Finite.finiteCWType_compl_of_isTriangulable`: the complement of a finite subset of a
  compact triangulable space has finite CW type.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Chapters 2 and 3
  (stellar subdivision, complements of subpolyhedra).
-/

public section

noncomputable section

open Set AbstractSimplicialComplex TauCeti.SetLike TauCeti

namespace Set.Finite

universe u w

variable {X : Type u} [TopologicalSpace X] [CompactSpace X]

/-- Every finite set in a compact triangulable space is the image of a set of vertices in some
finite triangulation. The points may be arbitrary, including points on the boundary of a manifold
with boundary. -/
theorem exists_triangulation_vertex_image {S : Set X} (hS : S.Finite)
    (htri : IsTriangulable.{w} X) :
    ∃ (ι : Type w) (K : AbstractSimplicialComplex ι) (e : Realization K ≃ₜ X) (s : Set ι),
      Finite ι ∧ e '' (K.vertex '' s) = S := by
  obtain ⟨ι, K, ⟨e⟩⟩ := (isTriangulable_iff X).mp htri
  have := e.symm.compactSpace
  have : Finite ι := (K.compactSpace_realization_iff_finite).mp inferInstance
  obtain ⟨κ, hκ, L, f, hS', -, -⟩ :=
    K.exists_homeomorph_subset_range_vertex (hS.preimage e.injective.injOn)
  refine ⟨κ, L, f.trans e, (f.trans e ∘ L.vertex) ⁻¹' S, hκ, ?_⟩
  have hrange : range ((f.trans e) ∘ L.vertex) = e '' range (f ∘ L.vertex) := by
    ext; simp
  have hsub : S ⊆ range ((f.trans e) ∘ L.vertex) :=
    hrange ▸ (image_preimage_eq S e.surjective).ge.trans (image_mono hS')
  rw [image_image, ← Function.comp_def, image_preimage_eq_of_subset hsub]

/-- Deleting finitely many points from a compact triangulable space leaves a space of finite CW
type. The removed points need not be vertices of the supplied triangulation. -/
theorem finiteCWType_compl_of_isTriangulable {S : Set X} (hS : S.Finite)
    (htri : IsTriangulable.{w} X) : FiniteCWType ↥Sᶜ := by
  classical
  have htri' : IsTriangulable.{u} X := htri.lift_of_compactSpace
  obtain ⟨ι, K, e, s, hι, hS⟩ := hS.exists_triangulation_vertex_image htri'
  let := Fintype.ofFinite ι
  have heq : e ⁻¹' Sᶜ = (K.vertex '' s)ᶜ := by
    rw [← hS, preimage_compl, e.injective.preimage_image]
  have := K.instFiniteCWTypeComplVertexImage s
  exact ((e.sets heq.symm).symm).finiteCWType

end Set.Finite
