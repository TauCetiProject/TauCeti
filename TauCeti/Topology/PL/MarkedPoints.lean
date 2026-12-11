/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PL.Structure
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Vertex

/-!
# PL structures with prescribed vertices

A space with a PL structure of dimension `n` carries, for every finite set `S` of its points, a
PL structure of the same dimension in which every point of `S` is the image of a vertex
(`TauCeti.PLStructure.exists_subset_range_vertex`). The new triangulating complex is obtained
from the old one by stellar subdivisions at the open simplices containing the points of `S`,
followed by a move of each new vertex inside its open simplex
(`AbstractSimplicialComplex.exists_homeomorph_subset_range_vertex`); stellar subdivisions keep
the complex a combinatorial `n`-manifold. The vertices of the old structure remain vertices.

For a compact surface this is the triangulation with prescribed points among the vertices that
the Euler-characteristic count of a branched cover uses, with the branch values as the
prescribed points.

## Main results

* `TauCeti.PLStructure.exists_subset_range_vertex`: a PL structure in which a given finite set of
  points consists of vertices.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapter 2 (stellar subdivision of combinatorial manifolds).
-/

public section

open Set AbstractSimplicialComplex

namespace TauCeti.PLStructure

universe u

variable {M : Type u} [TopologicalSpace M] {n : ℕ}

/-- For every finite set `S` of points of a space with a PL structure `s` of dimension `n` there
is a PL structure `t` of dimension `n` in which every point of `S` is the image of a vertex. The
vertices of `s` are vertices of `t` as well. -/
theorem exists_subset_range_vertex (s : PLStructure M n) {S : Set M} (hS : S.Finite) :
    ∃ t : PLStructure M n, S ⊆ range (t.e ∘ t.K.vertex) ∧
      range (s.e ∘ s.K.vertex) ⊆ range (t.e ∘ t.K.vertex) := by
  obtain ⟨κ, hκ, L, f, hS', hK, hL⟩ :=
    s.K.exists_homeomorph_subset_range_vertex (hS.preimage s.e.injective.injOn)
  refine ⟨⟨κ, L, hL n s.isCombinatorialManifold, f.trans s.e⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj⟩ := hS' (by simpa using hx : s.e.symm x ∈ s.e ⁻¹' S)
    refine ⟨j, ?_⟩
    simp only [Function.comp_apply, Homeomorph.trans_apply] at hj ⊢
    rw [hj, Homeomorph.apply_symm_apply]
  · rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hK ⟨i, rfl⟩
    refine ⟨j, ?_⟩
    simp only [Function.comp_apply, Homeomorph.trans_apply] at hj ⊢
    rw [hj]

end TauCeti.PLStructure
