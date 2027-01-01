/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.LocallyPlanar
public import TauCeti.Topology.Arc.FiniteCrossing
public import TauCeti.Topology.CWComplex.Regular.OfCells
public import TauCeti.Topology.JordanCurve.Basic
public import TauCeti.Topology.TameDisc.Subdivision
import TauCeti.Topology.TameDisc.Surface

/-!
# Regular cell decompositions of compact surfaces

This file proves that a compact Hausdorff surface without boundary has a finite regular cell
decomposition into points, arcs and closed discs
(`TauCeti.exists_regularCellDecomposition_of_finrank_eq_two_of_chartedSpace`). It need not be
connected or orientable.

By `TauCeti.IsLocallyPlanar.exists_isDiscSubdivision_univ` the surface is the union of finitely many
tame closed discs with disjoint interiors, and there is a set `G` in which the frontier of each disc
is relatively open apart from finitely many points. Collect these points in a finite set `V`, and
add two points of the frontier of each disc. Then `V` cuts the frontier of each disc into arcs. If
two such arcs, for different discs, have a common point outside `V`, they are equal: without its
endpoints the first arc is connected, and the set of its points in the second arc is both open
and closed in it. So the points of `V`, the arcs and the discs are the cells of a regular cell
decomposition (`TauCeti.IsDiscSubdivision.exists_regularCellDecomposition`).

## Main results

* `TauCeti.IsDiscSubdivision.exists_regularCellDecomposition_subtype`: a subdivision of a subset
  into discs, whose frontiers are relatively open in a common set `G` apart from finitely many
  points, is refined to a finite regular cell decomposition with the same discs as two-dimensional
  cells, in which a given closed part of the grid that is relatively open in `G` apart from finitely
  many points is a union of cells.
* `TauCeti.IsLocallyPlanar.exists_regularCellDecomposition_of_isCompact`: a compact subset of a
  surface that is the closure of its interior, and whose frontier is the union of finitely many
  Jordan curves that can be crossed finitely often (`TauCeti.HasFiniteCrossings`) and have finite
  pairwise intersections, has a finite regular cell decomposition in which its frontier is a union
  of closed cells.
* `TauCeti.IsDiscSubdivision.exists_regularCellDecomposition`: a subdivision of the whole space into
  discs, whose frontiers are relatively open in a common set `G` apart from finitely many points, is
  refined to a finite regular cell decomposition with the same discs as two-dimensional cells.
* `TauCeti.exists_regularCellDecomposition_of_finrank_eq_two_of_chartedSpace`: a compact surface has
  a finite regular cell decomposition into points, arcs and discs.
-/

public section

open Function Set Topology

universe u

namespace TauCeti

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- The vertices, edges and faces of a subdivision into discs. The vertices form a finite set `V` in
the grid. The edges form a finite family `E` of arcs in the grid, each of which meets `V` exactly in
its endpoints, and which meet each other only in `V`. The frontier of every disc is a union of
edges. The vertices include a given finite set `W` of points of the grid. -/
private theorem IsDiscSubdivision.exists_vertices_edges {𝓕 : Set (Set X)} {D G W : Set X}
    (h : IsDiscSubdivision 𝓕 D) (hG : ∀ A ∈ 𝓕, IsRelOpenExceptFinite (frontier A) G)
    (hW : W.Finite) (hWg : W ⊆ discGrid 𝓕) :
    ∃ V : Set X, V.Finite ∧ V ⊆ discGrid 𝓕 ∧ W ⊆ V ∧ ∃ E : Set (Set X), E.Finite ∧
      (∀ τ ∈ E, τ ⊆ discGrid 𝓕 ∧ ∃ a b, IsArcBetween a b τ ∧ τ ∩ V = {a, b}) ∧
      (E.Pairwise fun τ τ' ↦ τ ∩ τ' ⊆ V) ∧
      ∀ A ∈ 𝓕, ∀ x ∈ frontier A, ∃ τ ∈ E, x ∈ τ ∧ τ ⊆ frontier A := by
  -- The vertices are the boundary points of the frontiers in `G`, and two points of each frontier.
  have hP : ∀ A ∈ 𝓕, ∃ P : Set X, P.Finite ∧ P ⊆ frontier A ∧ P.Nontrivial := fun A hA ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := not_subsingleton_iff.1
      (h.isTameDisc A hA).isJordanCurve_frontier.not_subsingleton
    exact ⟨{x, y}, toFinite _, pair_subset hx hy, nontrivial_pair hxy⟩
  choose! P hPfin hPsub hPnt using hP
  let V : Set X := W ∪ ⋃ A ∈ 𝓕, (closure (G \ frontier A) ∩ frontier A ∪ P A)
  have hV : V.Finite :=
    hW.union (h.finite.biUnion fun A hA ↦ (hG A hA).finite.union (hPfin A hA))
  have hVA' : ∀ A ∈ 𝓕, closure (G \ frontier A) ∩ frontier A ∪ P A ⊆ V := fun A hA x hx ↦
    Or.inr (mem_iUnion₂.2 ⟨A, hA, hx⟩)
  have hVA : ∀ A ∈ 𝓕, closure (G \ frontier A) ∩ frontier A ⊆ V := fun A hA ↦
    subset_union_left.trans (hVA' A hA)
  -- The edges are the arcs into which the vertices cut the frontiers of the discs.
  have h𝒯 : ∀ A ∈ 𝓕, ∃ 𝒯, IsArcSubdivision 𝒯 (frontier A) V := fun A hA ↦
    (h.isTameDisc A hA).isJordanCurve_frontier.exists_isArcSubdivision (hV.inter_of_right _) <|
      (hPnt A hA).mono <| subset_inter (hPsub A hA) <|
        subset_union_right.trans (hVA' A hA)
  choose! 𝒯 h𝒯 using h𝒯
  have hkey : ∀ A ∈ 𝓕, ∀ B ∈ 𝓕, ∀ τ ∈ 𝒯 A, ∀ τ' ∈ 𝒯 B, ∀ x ∈ τ, x ∈ τ' → x ∉ V → τ ⊆ τ' := by
    intro A hA B hB τ hτ τ' hτ' x hx hx' hxV
    obtain ⟨a, b, hab, hτV⟩ := (h𝒯 A hA).exists_isArcBetween τ hτ
    exact (h𝒯 B hB).subset_of_mem_of_mem (hVA B hB) hab hτV.subset
      (hτV.symm.subset.trans inter_subset_right) (((h𝒯 A hA).subset hτ).trans (hG A hA).subset)
      hτ' hx hx' hxV
  refine ⟨V, hV, union_subset hWg (iUnion₂_subset fun A hA ↦ (union_subset inter_subset_right
    (hPsub A hA)).trans (frontier_subset_discGrid hA)), subset_union_left, ⋃ A ∈ 𝓕, 𝒯 A,
    h.finite.biUnion fun A hA ↦ (h𝒯 A hA).finite,
    fun τ hτ ↦ ?_, fun τ hτ τ' hτ' hne x hx ↦ by_contra fun hxV ↦ hne ?_, fun A hA x hx ↦ ?_⟩
  · obtain ⟨A, hA, hτA⟩ := mem_iUnion₂.1 hτ
    exact ⟨((h𝒯 A hA).subset hτA).trans (frontier_subset_discGrid hA),
      (h𝒯 A hA).exists_isArcBetween τ hτA⟩
  · obtain ⟨A, hA, hτA⟩ := mem_iUnion₂.1 hτ
    obtain ⟨B, hB, hτB⟩ := mem_iUnion₂.1 hτ'
    exact (hkey A hA B hB τ hτA τ' hτB x hx.1 hx.2 hxV).antisymm
      (hkey B hB A hA τ' hτB τ hτA x hx.2 hx.1 hxV)
  · obtain ⟨τ, hτ, hxτ⟩ := (h𝒯 A hA).sUnion_eq.symm ▸ hx
    exact ⟨τ, mem_iUnion₂.2 ⟨A, hA, hτ⟩, hxτ, (h𝒯 A hA).subset hτ⟩

section Cells

variable {𝓕 E : Set (Set X)} {D V : Set X}

/-- The dimension of a vertex, an edge or a disc. -/
@[simp]
private def cellDim : V ⊕ (E ⊕ 𝓕) → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

/-- The closed cell of a vertex, an edge or a disc. -/
@[simp]
private def cell : V ⊕ (E ⊕ 𝓕) → Set X
  | .inl v => {v.val}
  | .inr (.inl τ) => τ.val
  | .inr (.inr A) => A.val

/-- The boundary of a vertex, an edge or a disc: empty, the vertices on the edge, the frontier. -/
@[simp]
private def cellBoundary : V ⊕ (E ⊕ 𝓕) → Set X
  | .inl _ => ∅
  | .inr (.inl τ) => τ.val ∩ V
  | .inr (.inr A) => frontier A.val

/-- Vertices, edges and discs are closed cells of their dimensions. -/
private theorem IsDiscSubdivision.isClosedCell_cell (h : IsDiscSubdivision 𝓕 D)
    (hE : ∀ τ ∈ E, ∃ a b, IsArcBetween a b τ ∧ τ ∩ V = {a, b}) :
    ∀ i : V ⊕ (E ⊕ 𝓕), IsClosedCell (EuclideanSpace ℝ (Fin (cellDim i))) (cell i) (cellBoundary i)
  | .inl v => isClosedCell_singleton (EuclideanSpace ℝ (Fin 0)) v.val
  | .inr (.inl τ) => by
    obtain ⟨a, b, hab, hτV⟩ := hE τ τ.property
    have h1 := hab.isClosedCell (E := EuclideanSpace ℝ (Fin 1)) (by simp)
    rwa [← hτV] at h1
  | .inr (.inr A) => (h.isTameDisc A A.property).isClosedCell.of_linearIsometryEquiv
      Complex.orthonormalBasisOneI.repr.symm

/-- A cell in the boundary of another cell has smaller dimension: the boundary of a point is empty,
that of an arc is finite, and that of a disc lies in the grid. -/
private theorem IsDiscSubdivision.cellDim_lt (h : IsDiscSubdivision 𝓕 D) (hV : V.Finite)
    (hVg : V ⊆ discGrid 𝓕) (hE : ∀ τ ∈ E, ∃ a b, IsArcBetween a b τ ∧ τ ∩ V = {a, b})
    {i j : V ⊕ (E ⊕ 𝓕)} (hi : (cell i).Nonempty) (hij : cell i ⊆ cellBoundary j) :
    cellDim i < cellDim j := by
  rcases j with w | τ' | A'
  · exact absurd (hij hi.some_mem) (notMem_empty _)
  all_goals rcases i with v | τ | A <;> simp only [cell, cellBoundary] at hij
  · simp
  · obtain ⟨a, b, hab, -⟩ := hE τ τ.property
    exact absurd (hV.subset (hij.trans inter_subset_right)) hab.infinite
  · exact absurd ((hij.trans inter_subset_right).trans hVg) (h.not_subset_discGrid A.property)
  · simp
  · simp
  · exact absurd (hij.trans (frontier_subset_discGrid A'.property))
      (h.not_subset_discGrid A.property)

/-- The dimension is strictly monotone for every order on the cells in which each cell lies in the
boundary of every larger one. -/
private theorem IsDiscSubdivision.strictMono_cellDim (h : IsDiscSubdivision 𝓕 D) (hV : V.Finite)
    (hVg : V ⊆ discGrid 𝓕) (hE : ∀ τ ∈ E, ∃ a b, IsArcBetween a b τ ∧ τ ∩ V = {a, b})
    [PartialOrder (V ⊕ (E ⊕ 𝓕))]
    (hlt : ∀ i j : V ⊕ (E ⊕ 𝓕), i < j → cell i ⊆ cellBoundary j) :
    StrictMono (cellDim : V ⊕ (E ⊕ 𝓕) → ℕ) := fun i j hij ↦
  h.cellDim_lt hV hVg hE ((h.isClosedCell_cell hE i).sdiff_nonempty.mono sdiff_subset) (hlt i j hij)

omit [TopologicalSpace X] [T2Space X] in
/-- Cells have dimension at most two. -/
private theorem cellDim_le_two : ∀ i : V ⊕ (E ⊕ 𝓕), cellDim i ≤ 2 := by
  rintro (_ | _ | _) <;> simp

omit [TopologicalSpace X] [T2Space X] in
/-- The cells of dimension two are the discs. -/
private theorem image_cell_cellDim_eq_two :
    (cell : V ⊕ (E ⊕ 𝓕) → Set X) '' {i | cellDim i = 2} = 𝓕 := by
  refine Subset.antisymm ?_ fun A hA ↦ ⟨.inr (.inr ⟨A, hA⟩), rfl, rfl⟩
  rintro _ ⟨v | τ | A, hi, rfl⟩
  · simp at hi
  · simp at hi
  · exact A.property

/-- Different cells are disjoint apart from their boundaries. -/
private theorem IsDiscSubdivision.pairwise_disjoint_cells (h : IsDiscSubdivision 𝓕 D)
    (hVg : V ⊆ discGrid 𝓕) (hE : ∀ τ ∈ E, τ ⊆ discGrid 𝓕)
    (hEpw : E.Pairwise fun τ τ' ↦ τ ∩ τ' ⊆ V) :
    Pairwise fun i j : V ⊕ (E ⊕ 𝓕) ↦
      Disjoint (cell i \ cellBoundary i) (cell j \ cellBoundary j) := by
  have hint : ∀ A ∈ 𝓕, ∀ x ∈ A \ frontier A, x ∉ discGrid 𝓕 := fun A hA x hx ↦ disjoint_left.1
    (h.disjoint_interior_discGrid hA) ((mem_interior_iff_notMem_frontier hx.1).2 hx.2)
  -- The three cases of cells of different dimensions.
  have h01 : ∀ (v : V) (τ : E), Disjoint ({v.val} \ ∅ : Set X) (τ.val \ (τ.val ∩ V)) := by simp
  have h02 : ∀ (v : V) (A : 𝓕), Disjoint ({v.val} \ ∅ : Set X) (A.val \ frontier A.val) :=
    fun v A ↦ disjoint_left.2 fun x hx hx' ↦
      hint A A.property x hx' (hVg (mem_singleton_iff.1 hx.1 ▸ v.property))
  have h12 : ∀ (τ : E) (A : 𝓕), Disjoint (τ.val \ (τ.val ∩ V)) (A.val \ frontier A.val) :=
    fun τ A ↦ disjoint_left.2 fun x hx hx' ↦
      hint A A.property x hx' (hE τ τ.property hx.1)
  rintro (v | τ | A) (w | τ' | A') hne <;> simp only [cell, cellBoundary]
  · refine disjoint_left.2 ?_
    rintro x ⟨hx, -⟩ ⟨hx', -⟩
    exact hne (congrArg Sum.inl (Subtype.ext (hx.symm.trans hx')))
  · exact h01 v τ'
  · exact h02 v A'
  · exact (h01 w τ).symm
  · refine disjoint_left.2 fun x hx hx' ↦ hx.2 ⟨hx.1, ?_⟩
    exact hEpw τ.property τ'.property
      (fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h))) ⟨hx.1, hx'.1⟩
  · exact h12 τ A'
  · exact (h02 w A).symm
  · exact (h12 τ' A).symm
  · refine disjoint_left.2 fun x hx hx' ↦ ?_
    have hAA' : A.val ≠ A'.val := fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext h))
    exact disjoint_left.1 (h.pairwise_disjoint_interior A.property A'.property hAA')
      ((mem_interior_iff_notMem_frontier hx.1).2 hx.2)
      ((mem_interior_iff_notMem_frontier hx'.1).2 hx'.2)

/-- If the frontiers of the discs of a subdivision of `D` are relatively open in `G` apart from
finitely many points, then its vertices, edges and discs satisfy the conditions for the cells of a
regular cell decomposition of `D`. A given closed subset `Γ` of the grid with the same property is a
union of cells. -/
private theorem IsDiscSubdivision.exists_cells {G Γ : Set X} (h : IsDiscSubdivision 𝓕 D)
    (hG : ∀ A ∈ 𝓕, IsRelOpenExceptFinite (frontier A) G) (hΓ : Γ ⊆ discGrid 𝓕) (hΓc : IsClosed Γ)
    (hΓG : IsRelOpenExceptFinite Γ G) :
    ∃ V : Set X, V.Finite ∧ V ⊆ discGrid 𝓕 ∧ ∃ E : Set (Set X), E.Finite ∧
      (∀ τ ∈ E, ∃ a b, IsArcBetween a b τ ∧ τ ∩ V = {a, b}) ∧
      (Pairwise fun i j : V ⊕ (E ⊕ 𝓕) ↦
        Disjoint (cell i \ cellBoundary i) (cell j \ cellBoundary j)) ∧
      (∀ i : V ⊕ (E ⊕ 𝓕), ∀ x ∈ cellBoundary i, ∃ j : V ⊕ (E ⊕ 𝓕),
        x ∈ cell j ∧ cell j ⊆ cellBoundary i) ∧
      ⋃ i : V ⊕ (E ⊕ 𝓕), cell i = D ∧
      ∀ x ∈ Γ, ∃ i : V ⊕ (E ⊕ 𝓕), x ∈ cell i ∧ cell i ⊆ Γ := by
  obtain ⟨V, hV, hVg, hWV, E, hEfin, hE, hEpw, hEA⟩ :=
    h.exists_vertices_edges hG hΓG.finite (inter_subset_right.trans hΓ)
  refine ⟨V, hV, hVg, E, hEfin, fun τ hτ ↦ (hE τ hτ).2,
    h.pairwise_disjoint_cells hVg (fun τ hτ ↦ (hE τ hτ).1) hEpw, ?_, Subset.antisymm ?_ ?_, ?_⟩
  · rintro (v | τ | A) x hx
    · exact absurd hx (notMem_empty x)
    · exact ⟨.inl ⟨x, hx.2⟩, rfl, singleton_subset_iff.2 hx⟩
    · obtain ⟨τ, hτ, hxτ, hτA⟩ := hEA A A.property x hx
      exact ⟨.inr (.inl ⟨τ, hτ⟩), hxτ, hτA⟩
  · refine iUnion_subset ?_
    rintro (v | τ | A)
    exacts [singleton_subset_iff.2 (h.discGrid_subset (hVg v.property)),
      (hE τ τ.property).1.trans h.discGrid_subset, h.subset A.property]
  · intro x hx
    obtain ⟨A, hA, hxA⟩ := h.sUnion_eq.symm ▸ hx
    exact mem_iUnion.2 ⟨.inr (.inr ⟨A, hA⟩), hxA⟩
  · intro x hx
    by_cases hxV : x ∈ V
    · exact ⟨.inl ⟨x, hxV⟩, rfl, singleton_subset_iff.2 hx⟩
    obtain ⟨A, hA, hxA⟩ := mem_discGrid_iff.1 (hΓ hx)
    obtain ⟨τ, hτ, hxτ, hτA⟩ := hEA A hA x hxA
    obtain ⟨a, b, hab, hτV⟩ := (hE τ hτ).2
    exact ⟨.inr (.inl ⟨τ, hτ⟩), hxτ, hab.subset_of_mem_of_notMem hτV.subset
      (hτV.symm.subset.trans inter_subset_right) (hτA.trans (hG A hA).subset) hΓc hWV hxτ hx hxV⟩

end Cells

/-- **From discs to cells.** Let the subset `D` of `X` be the union of finitely many tame discs with
disjoint interiors, such that the frontiers of the discs are relatively open in a set `G` apart from
finitely many points, in the sense of `TauCeti.IsRelOpenExceptFinite`. Then `D` has a finite regular
cell decomposition into points, arcs and discs, whose two-dimensional closed cells are the given
discs. Smaller cells have smaller dimension. Moreover, a given closed subset `Γ` of the grid that is
relatively open in `G` apart from finitely many points is a union of closed cells. -/
theorem IsDiscSubdivision.exists_regularCellDecomposition_subtype {𝓕 : Set (Set X)} {D G Γ : Set X}
    (h : IsDiscSubdivision 𝓕 D) (hG : ∀ A ∈ 𝓕, IsRelOpenExceptFinite (frontier A) G)
    (hΓ : Γ ⊆ discGrid 𝓕) (hΓc : IsClosed Γ) (hΓG : IsRelOpenExceptFinite Γ G) :
    ∃ (ι : Type u) (_ : Finite ι) (n : ι → ℕ) (_ : PartialOrder ι)
      (C : RegularCellDecomposition ι (fun i ↦ EuclideanSpace ℝ (Fin (n i))) D),
      StrictMono n ∧ (∀ i, n i ≤ 2) ∧
        (fun i ↦ Subtype.val '' C.closedCell i) '' {i | n i = 2} = 𝓕 ∧
        ∃ J : Set ι, Subtype.val ⁻¹' Γ = ⋃ i ∈ J, C.closedCell i := by
  obtain ⟨V, hV, hVg, E, hEfin, hE, hdisj, hB, hcov, hΓcell⟩ := h.exists_cells hG hΓ hΓc hΓG
  have : Finite V := hV.to_subtype
  have : Finite E := hEfin.to_subtype
  have : Finite 𝓕 := h.finite.to_subtype
  obtain ⟨hι, C, -, hlt, hC⟩ :=
    exists_regularCellDecomposition_of_iUnion_eq (h.isClosedCell_cell hE) hdisj hB hcov
  have hCim : (fun i ↦ Subtype.val '' C.closedCell i) = cell := funext fun i ↦ by
    rw [hC, Subtype.image_preimage_coe, inter_eq_right]
    exact hcov ▸ subset_iUnion _ i
  refine ⟨_, inferInstance, cellDim, hι, C, h.strictMono_cellDim hV hVg hE hlt, cellDim_le_two,
    hCim ▸ image_cell_cellDim_eq_two, {i | cell i ⊆ Γ},
    Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun i hi ↦ ?_)⟩
  · obtain ⟨i, hxi, hi⟩ := hΓcell x hx
    exact mem_iUnion₂.2 ⟨i, hi, (hC i).symm.subset hxi⟩
  · exact (hC i).subset.trans (preimage_mono hi)

/-- **From discs to cells, for the whole space.** Let `X` be the union of finitely many tame discs
with disjoint interiors, such that the frontiers of the discs are relatively open in a set `G` apart
from finitely many points, in the sense of `TauCeti.IsRelOpenExceptFinite`. Then `X` has a finite
regular cell decomposition into points, arcs and discs, whose two-dimensional closed cells are the
given discs. Smaller cells have smaller dimension. -/
theorem IsDiscSubdivision.exists_regularCellDecomposition {𝓕 : Set (Set X)} {G : Set X}
    (h : IsDiscSubdivision 𝓕 univ) (hG : ∀ A ∈ 𝓕, IsRelOpenExceptFinite (frontier A) G) :
    ∃ (ι : Type u) (_ : Finite ι) (n : ι → ℕ) (_ : PartialOrder ι)
      (D : RegularCellDecomposition ι (fun i ↦ EuclideanSpace ℝ (Fin (n i))) X),
      StrictMono n ∧ (∀ i, n i ≤ 2) ∧ D.closedCell '' {i | n i = 2} = 𝓕 := by
  obtain ⟨V, hV, hVg, E, hEfin, hE, hdisj, hB, hcov, -⟩ := h.exists_cells hG (empty_subset _)
    isClosed_empty (isRelOpenExceptFinite_empty G)
  have : Finite V := hV.to_subtype
  have : Finite E := hEfin.to_subtype
  have : Finite 𝓕 := h.finite.to_subtype
  obtain ⟨hι, D, -, hlt, hD⟩ :=
    TauCeti.exists_regularCellDecomposition (h.isClosedCell_cell hE) hdisj hB hcov
  exact ⟨_, inferInstance, cellDim, hι, D, h.strictMono_cellDim hV hVg hE hlt, cellDim_le_two,
    (funext hD : D.closedCell = cell) ▸ image_cell_cellDim_eq_two⟩

/-- **A compact surface has a finite regular cell decomposition**: a compact Hausdorff space that is
locally planar is cut into finitely many points, arcs and discs. Every closed cell of dimension two
is a tame disc, these discs cover the surface, and smaller cells have smaller dimension. -/
theorem IsLocallyPlanar.exists_regularCellDecomposition [CompactSpace X] (hX : IsLocallyPlanar X) :
    ∃ (ι : Type u) (_ : Finite ι) (n : ι → ℕ) (_ : PartialOrder ι)
      (D : RegularCellDecomposition ι (fun i ↦ EuclideanSpace ℝ (Fin (n i))) X),
      StrictMono n ∧ (∀ i, n i ≤ 2) ∧ (∀ i, n i = 2 → IsTameDisc (D.closedCell i)) ∧
        ⋃₀ (D.closedCell '' {i | n i = 2}) = univ := by
  obtain ⟨𝓕, G, h, hG⟩ := hX.exists_isDiscSubdivision_univ
  obtain ⟨ι, hι, n, hP, D, hmono, hn, hD⟩ := h.exists_regularCellDecomposition hG
  exact ⟨ι, hι, n, hP, D, hmono, hn, fun i hi ↦ h.isTameDisc _ (hD.subset (mem_image_of_mem _ hi)),
    hD.symm ▸ h.sUnion_eq⟩

/-- **A compact subsurface has a finite regular cell decomposition in which its frontier is a union
of closed cells.** Let `S` be a compact subset of a locally planar Hausdorff space that is the
closure of its interior and whose frontier is the union of finitely many Jordan curves that can be
crossed finitely often and have finite pairwise intersections. Then `S` is cut into finitely many
points, arcs and discs, and the frontier of `S` is a union of closed cells. -/
theorem IsLocallyPlanar.exists_regularCellDecomposition_of_isCompact (hX : IsLocallyPlanar X)
    {S : Set X} (hS : IsCompact S) (hSc : closure (interior S) = S) {𝓑 : Set (Set X)}
    (h𝓑 : 𝓑.Finite) (h𝓑J : ∀ B ∈ 𝓑, IsJordanCurve B) (h𝓑f : ∀ B ∈ 𝓑, HasFiniteCrossings B)
    (h𝓑pw : 𝓑.Pairwise fun B B' ↦ (B ∩ B').Finite) (hfr : frontier S = ⋃₀ 𝓑) :
    ∃ (ι : Type u) (_ : Finite ι) (n : ι → ℕ) (_ : PartialOrder ι)
      (C : RegularCellDecomposition ι (fun i ↦ EuclideanSpace ℝ (Fin (n i))) S),
      StrictMono n ∧ (∀ i, n i ≤ 2) ∧ (∀ i, n i = 2 → IsTameDisc (Subtype.val '' C.closedCell i)) ∧
        ∃ J : Set ι, Subtype.val ⁻¹' frontier S = ⋃ i ∈ J, C.closedCell i := by
  obtain ⟨𝓕, G, h, hG, hSG⟩ :=
    hX.exists_isDiscSubdivision_of_isCompact hS hSc h𝓑 h𝓑J h𝓑f h𝓑pw hfr
  obtain ⟨ι, hι, n, hP, C, hmono, hn, hC, hJ⟩ := h.exists_regularCellDecomposition_subtype hG
    h.frontier_subset_discGrid isClosed_frontier hSG
  exact ⟨ι, hι, n, hP, C, hmono, hn,
    fun i hi ↦ h.isTameDisc _ (hC.subset (mem_image_of_mem _ hi)), hJ⟩

/-- **Compact surfaces have finite regular cell decompositions** into points, arcs and discs. Here a
surface is a Hausdorff space charted on a two-dimensional real normed space, for instance on `ℂ` or
on the Euclidean plane, so it has no boundary; it need not be connected or orientable. -/
theorem exists_regularCellDecomposition_of_finrank_eq_two_of_chartedSpace [CompactSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : Module.finrank ℝ E = 2)
    [ChartedSpace E X] :
    ∃ (ι : Type u) (_ : Finite ι) (n : ι → ℕ) (_ : PartialOrder ι)
      (D : RegularCellDecomposition ι (fun i ↦ EuclideanSpace ℝ (Fin (n i))) X),
      StrictMono n ∧ (∀ i, n i ≤ 2) ∧ (∀ i, n i = 2 → IsTameDisc (D.closedCell i)) ∧
        ⋃₀ (D.closedCell '' {i | n i = 2}) = univ :=
  (isLocallyPlanar_of_chartedSpace hE X).exists_regularCellDecomposition

end TauCeti
