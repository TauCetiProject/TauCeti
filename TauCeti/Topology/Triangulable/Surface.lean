/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Regular.OfCells
public import TauCeti.Topology.TameDisc.Cover
public import TauCeti.Topology.TameDisc.Subdivision
public import TauCeti.Topology.Triangulable.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
import TauCeti.Topology.Path.Arc
import TauCeti.Topology.TameDisc.Surface
import TauCeti.Topology.Triangulable.RegularCell

/-!
# Compact surfaces can be triangulated

This file proves that a compact Hausdorff surface without boundary is triangulable
(`TauCeti.isTriangulable_of_compactSpace_of_chartedSpace`), the first part of Radó's theorem. No
smooth structure, orientation, countability or connectedness is assumed.

By `TauCeti.IsLocallyPlanar.exists_isDiscSubdivision_univ` the surface is the union of finitely many
tame closed discs with disjoint interiors, and there is a set `G` in which the frontier of each disc
is relatively open apart from finitely many points. Collect these points in a finite set `V`, and
add two points of the frontier of each disc. Then `V` cuts the frontier of each disc into arcs. If
two such arcs, for different discs, have a common point outside `V`, they are equal: without its
endpoints the first arc is connected, and the set of its points in the second arc is both open
and closed in it. So the points of `V`, the arcs and the discs are the cells of a regular cell
decomposition (`TauCeti.IsDiscSubdivision.exists_regularCellDecomposition`), and a space with a
finite regular cell decomposition is triangulated by the chains of its cells
(`TauCeti.RegularCellDecomposition.realizationHomeomorph`).

The triangulation is by a finite simplicial complex of dimension at most two
(`TauCeti.exists_finite_realization_homeomorph_of_chartedSpace`). The theorem does not record that
every edge lies in exactly two triangles, or that the links of the vertices are circles; and
surfaces with boundary are not treated.

## Main results

* `TauCeti.IsDiscSubdivision.exists_regularCellDecomposition`: a subdivision into discs is refined
  to a regular cell decomposition with the same discs as two-dimensional cells.
* `TauCeti.exists_regularCellDecomposition_of_chartedSpace`: a compact surface has a finite regular
  cell decomposition into points, arcs and discs.
* `TauCeti.exists_finite_realization_homeomorph_of_chartedSpace`: a compact surface is homeomorphic
  to the realization of a finite simplicial complex of dimension at most two.
* `TauCeti.isTriangulable_of_compactSpace_of_chartedSpace`: **compact surfaces without boundary are
  triangulable**.

## References

* J. Gallier, D. Xu, *A Guide to the Classification Theorem for Compact Surfaces*, Springer (2013),
  Appendix E, Theorem E.3.
-/

public section

open Function Metric Set Topology

universe t u

namespace TauCeti

section

variable {X : Type*} [TopologicalSpace X] [T2Space X] {D σ : Set X} {a b : X}

/-- An arc is a closed `1`-cell with boundary its two endpoints. -/
theorem IsArcBetween.isClosedCell (h : IsArcBetween a b σ) : IsClosedCell 1 σ {a, b} := by
  obtain ⟨γ, hγ, rfl⟩ := isArcBetween_iff.1 h
  obtain ⟨e, he⟩ := Path.exists_homeomorph_range_closedBall
    (E := EuclideanSpace ℝ (Fin 1)) hγ (by simp)
  refine isClosedCell_iff.2 ⟨fun v ↦ e.symm v, continuous_subtypeVal.comp e.symm.continuous,
    Subtype.val_injective.comp e.symm.injective, ?_, ?_⟩
  · exact (e.symm.surjective.range_comp Subtype.val).trans Subtype.range_val
  · ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (he (e.symm v)).2 (by rwa [e.apply_symm_apply])
    · intro hx
      have hxγ : x ∈ range γ := (isArcBetween_range hγ).pair_subset hx
      exact ⟨e ⟨x, hxγ⟩, (he ⟨x, hxγ⟩).1 hx,
        congrArg Subtype.val (e.symm_apply_apply ⟨x, hxγ⟩)⟩

/-- A tame disc is a closed `2`-cell with boundary its frontier. -/
theorem IsTameDisc.isClosedCell (hD : IsTameDisc D) : IsClosedCell 2 D (frontier D) := by
  obtain ⟨e, he, rfl⟩ := isTameDisc_iff.1 hD
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  refine isClosedCell_iff.2 ⟨fun v ↦ e (L v), he.continuous.comp (L.continuous.comp
    continuous_subtypeVal), he.injective.comp (L.injective.comp Subtype.val_injective), ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨v, rfl⟩
      have hv : ‖v.val‖ ≤ 1 := mem_closedBall_zero_iff.1 v.property
      exact mem_image_of_mem e (by simpa using hv)
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨L.symm z, by simpa using hz⟩, congrArg e (L.apply_symm_apply z)⟩
  · rw [he.frontier_image_closedBall]
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact mem_image_of_mem e (by simpa using hv)
    · rintro ⟨z, hz, rfl⟩
      have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
      exact ⟨⟨L.symm z, by simp [hz1]⟩, by simpa using hz1, congrArg e (L.apply_symm_apply z)⟩

end

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- The vertices, edges and faces of a subdivision into discs. The vertices form a finite set `V` in
the grid. The edges form a finite family `E` of arcs in the grid, each of which meets `V` exactly in
its endpoints, and which meet each other only in `V`. The frontier of every disc is a union of
edges. -/
private theorem IsDiscSubdivision.exists_vertices_edges {𝓕 : Set (Set X)} {D G : Set X}
    (h : IsDiscSubdivision 𝓕 D) (hG : ∀ A ∈ 𝓕, HasFiniteBoundaryIn (frontier A) G) :
    ∃ V : Set X, V.Finite ∧ V ⊆ discGrid 𝓕 ∧ ∃ E : Set (Set X), E.Finite ∧
      (∀ τ ∈ E, τ ⊆ discGrid 𝓕 ∧ ∃ a b, IsArcBetween a b τ ∧ τ ∩ V = {a, b}) ∧
      (E.Pairwise fun τ τ' ↦ τ ∩ τ' ⊆ V) ∧
      ∀ A ∈ 𝓕, ∀ x ∈ frontier A, ∃ τ ∈ E, x ∈ τ ∧ τ ⊆ frontier A := by
  -- The vertices are the boundary points of the frontiers in `G`, and two points of each frontier.
  have hP : ∀ A ∈ 𝓕, ∃ P : Set X, P.Finite ∧ P ⊆ frontier A ∧ P.Nontrivial := fun A hA ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := not_subsingleton_iff.1
      (h.isTameDisc A hA).isJordanCurve_frontier.not_subsingleton
    exact ⟨{x, y}, toFinite _, pair_subset hx hy, nontrivial_pair hxy⟩
  choose! P hPfin hPsub hPnt using hP
  let V : Set X := ⋃ A ∈ 𝓕, (closure (G \ frontier A) ∩ frontier A ∪ P A)
  have hV : V.Finite := h.finite.biUnion fun A hA ↦ (hG A hA).finite.union (hPfin A hA)
  have hVA : ∀ A ∈ 𝓕, closure (G \ frontier A) ∩ frontier A ⊆ V := fun A hA ↦
    subset_union_left.trans (subset_iUnion₂_of_subset A hA subset_rfl)
  -- The edges are the arcs into which the vertices cut the frontiers of the discs.
  have h𝒯 : ∀ A ∈ 𝓕, ∃ 𝒯, IsArcSubdivision 𝒯 (frontier A) V := fun A hA ↦
    (h.isTameDisc A hA).isJordanCurve_frontier.exists_isArcSubdivision hV <|
      (hPnt A hA).mono <| subset_inter (hPsub A hA) <|
        subset_union_right.trans (subset_iUnion₂_of_subset A hA subset_rfl)
  choose! 𝒯 h𝒯 using h𝒯
  have hkey : ∀ A ∈ 𝓕, ∀ B ∈ 𝓕, ∀ τ ∈ 𝒯 A, ∀ τ' ∈ 𝒯 B, ∀ x ∈ τ, x ∈ τ' → x ∉ V → τ ⊆ τ' := by
    intro A hA B hB τ hτ τ' hτ' x hx hx' hxV
    obtain ⟨a, b, hab, hτV⟩ := (h𝒯 A hA).exists_isArcBetween τ hτ
    exact (h𝒯 B hB).subset_of_mem_of_mem (hVA B hB) hab hτV.subset
      (hτV.symm.subset.trans inter_subset_right) (((h𝒯 A hA).subset hτ).trans (hG A hA).subset)
      hτ' hx hx' hxV
  refine ⟨V, hV, iUnion₂_subset fun A hA ↦ (union_subset inter_subset_right (hPsub A hA)).trans
    (frontier_subset_discGrid hA), ⋃ A ∈ 𝓕, 𝒯 A, h.finite.biUnion fun A hA ↦ (h𝒯 A hA).finite,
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

/-- Different open cells are disjoint. The cells are the vertices `v ∈ V`, the edges `τ ∈ E` without
the vertices, and the interiors of the discs. -/
private theorem IsDiscSubdivision.pairwise_disjoint_cells {𝓕 E : Set (Set X)} {D V : Set X}
    (h : IsDiscSubdivision 𝓕 D) (hVg : V ⊆ discGrid 𝓕) (hE : ∀ τ ∈ E, τ ⊆ discGrid 𝓕)
    (hEpw : E.Pairwise fun τ τ' ↦ τ ∩ τ' ⊆ V) :
    let K : V ⊕ (E ⊕ 𝓕) → Set X := Sum.elim (fun v ↦ {v.val}) (Sum.elim Subtype.val Subtype.val)
    let B : V ⊕ (E ⊕ 𝓕) → Set X :=
      Sum.elim (fun _ ↦ ∅) (Sum.elim (fun τ ↦ τ.val ∩ V) fun A ↦ frontier A.val)
    Pairwise fun i j ↦ Disjoint (K i \ B i) (K j \ B j) := by
  intro K B
  have hint : ∀ A ∈ 𝓕, ∀ x ∈ A \ frontier A, x ∉ discGrid 𝓕 := fun A hA x hx ↦
    disjoint_left.1 (h.disjoint_interior_discGrid hA)
      ((h.isTameDisc A hA).mem_interior_of_notMem_frontier hx.1 hx.2)
  -- The three cases of cells of different dimensions.
  have h01 : ∀ (v : V) (τ : E), Disjoint ({v.val} \ ∅ : Set X) (τ.val \ (τ.val ∩ V)) := by
    refine fun v τ ↦ disjoint_left.2 ?_
    rintro _ ⟨rfl, -⟩ hx
    exact hx.2 ⟨hx.1, v.property⟩
  have h02 : ∀ (v : V) (A : 𝓕), Disjoint ({v.val} \ ∅ : Set X) (A.val \ frontier A.val) := by
    refine fun v A ↦ disjoint_left.2 ?_
    rintro _ ⟨rfl, -⟩ hx
    exact hint A A.property _ hx (hVg v.property)
  have h12 : ∀ (τ : E) (A : 𝓕), Disjoint (τ.val \ (τ.val ∩ V)) (A.val \ frontier A.val) :=
    fun τ A ↦ disjoint_left.2 fun x hx hx' ↦
      hint A A.property x hx' (hE τ τ.property hx.1)
  rintro (v | τ | A) (w | τ' | A') hne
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
      ((h.isTameDisc A A.property).mem_interior_of_notMem_frontier hx.1 hx.2)
      ((h.isTameDisc A' A'.property).mem_interior_of_notMem_frontier hx'.1 hx'.2)

/-- **From discs to cells.** Let `X` be the union of finitely many tame discs with disjoint
interiors, such that the frontiers of the discs have finite boundary in a set `G` in the sense of
`TauCeti.HasFiniteBoundaryIn`. Then `X` has a finite regular cell decomposition into points, arcs
and discs, whose two-dimensional closed cells are the given discs. Smaller cells have smaller
dimension. -/
theorem IsDiscSubdivision.exists_regularCellDecomposition {𝓕 : Set (Set X)} {G : Set X}
    (h : IsDiscSubdivision 𝓕 univ) (hG : ∀ A ∈ 𝓕, HasFiniteBoundaryIn (frontier A) G) :
    ∃ (ι : Type u) (_ : Finite ι) (n : ι → ℕ) (_ : PartialOrder ι)
      (D : RegularCellDecomposition ι (fun i ↦ EuclideanSpace ℝ (Fin (n i))) X),
      StrictMono n ∧ (∀ i, n i ≤ 2) ∧ D.closedCell '' {i | n i = 2} = 𝓕 := by
  obtain ⟨V, hV, hVg, E, hEfin, hE, hEpw, hEA⟩ := h.exists_vertices_edges hG
  have : Finite V := hV
  have : Finite E := hEfin
  have : Finite 𝓕 := h.finite
  let ι := V ⊕ (E ⊕ 𝓕)
  let n : ι → ℕ := Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) fun _ ↦ 2)
  let K : ι → Set X := Sum.elim (fun v ↦ {v.val}) (Sum.elim Subtype.val Subtype.val)
  let B : ι → Set X := Sum.elim (fun _ ↦ ∅) (Sum.elim (fun τ ↦ τ.val ∩ V) fun A ↦ frontier A.val)
  have hK : ∀ i, IsClosedCell (n i) (K i) (B i) := by
    rintro (v | τ | A)
    · exact .singleton v.val
    · obtain ⟨-, a, b, hab, hτV⟩ := hE τ τ.property
      exact (hτV ▸ hab.isClosedCell : IsClosedCell 1 τ.val (τ.val ∩ V))
    · exact (h.isTameDisc A A.property).isClosedCell
  have hdisj : Pairwise fun i j ↦ Disjoint (K i \ B i) (K j \ B j) :=
    h.pairwise_disjoint_cells hVg (fun τ hτ ↦ (hE τ hτ).1) hEpw
  have hB : ∀ i, ∀ x ∈ B i, ∃ j, x ∈ K j ∧ K j ⊆ B i := by
    rintro (v | τ | A) x hx
    · exact absurd hx (notMem_empty x)
    · exact ⟨Sum.inl ⟨x, hx.2⟩, rfl, singleton_subset_iff.2 hx⟩
    · obtain ⟨τ, hτ, hxτ, hτA⟩ := hEA A A.property x hx
      exact ⟨Sum.inr (Sum.inl ⟨τ, hτ⟩), hxτ, hτA⟩
  have hcov : ⋃ i, K i = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨A, hA, hxA⟩ := h.sUnion_eq.symm ▸ mem_univ x
    exact mem_iUnion.2 ⟨Sum.inr (Sum.inr ⟨A, hA⟩), hxA⟩
  obtain ⟨hι, D, -, hlt, hD⟩ := TauCeti.exists_regularCellDecomposition hK hdisj hB hcov
  refine ⟨ι, inferInstance, n, hι, D, fun i j hij ↦ ?_, ?_, ?_⟩
  · -- The boundary of a point is empty, that of an arc finite, and that of a disc in the grid.
    have hsub := hlt i j hij
    rcases i with v | τ | A <;> rcases j with w | τ' | A'
    · exact absurd (hsub rfl) (notMem_empty _)
    · exact zero_lt_one
    · exact zero_lt_two
    · exact absurd (hsub (hE τ τ.property).2.choose_spec.choose_spec.1.left_mem) (notMem_empty _)
    · obtain ⟨-, a, b, hab, -⟩ := hE τ τ.property
      exact absurd (hV.subset (hsub.trans inter_subset_right)) hab.infinite
    · exact one_lt_two
    · exact absurd (hsub.trans (empty_subset _)) (h.not_subset_discGrid A.property)
    · exact absurd ((hsub.trans inter_subset_right).trans hVg) (h.not_subset_discGrid A.property)
    · exact absurd (hsub.trans (frontier_subset_discGrid A'.property))
        (h.not_subset_discGrid A.property)
  · rintro (v | τ | A) <;> simp [n]
  · ext A
    constructor
    · rintro ⟨v | τ | A, hi, rfl⟩
      · simp [n] at hi
      · simp [n] at hi
      · exact (hD _).symm ▸ A.property
    · exact fun hA ↦ ⟨Sum.inr (Sum.inr ⟨A, hA⟩), rfl, hD _⟩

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
    (fun i _ ↦ by simpa using Nat.lt_succ_of_le (hn i)) hinj).trans (Finset.card_range 3).le

/-- A compact Hausdorff space that is locally planar is triangulable. -/
theorem IsLocallyPlanar.isTriangulable [CompactSpace X] (hX : IsLocallyPlanar X) :
    IsTriangulable.{t} X := by
  obtain ⟨ι, _, n, _, D, -⟩ := hX.exists_regularCellDecomposition
  exact D.isTriangulable

/-- **Compact surfaces have finite regular cell decompositions** into points, arcs and discs. Here a
surface is a Hausdorff space charted on the Euclidean plane, so it has no boundary; it need not be
connected or orientable. -/
theorem exists_regularCellDecomposition_of_chartedSpace [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] :
    ∃ (ι : Type u) (_ : Finite ι) (n : ι → ℕ) (_ : PartialOrder ι)
      (D : RegularCellDecomposition ι (fun i ↦ EuclideanSpace ℝ (Fin (n i))) X),
      StrictMono n ∧ (∀ i, n i ≤ 2) ∧ (∀ i, n i = 2 → IsTameDisc (D.closedCell i)) ∧
        ⋃₀ (D.closedCell '' {i | n i = 2}) = univ :=
  (isLocallyPlanar_of_chartedSpace X).exists_regularCellDecomposition

/-- **Compact surfaces have finite triangulations** (Radó): a compact Hausdorff space charted on the
Euclidean plane is homeomorphic to the geometric realization of a finite simplicial complex, all of
whose simplices have at most three vertices. -/
theorem exists_finite_realization_homeomorph_of_chartedSpace [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] :
    ∃ (ι : Type u) (_ : Finite ι) (K : AbstractSimplicialComplex ι),
      (∀ s ∈ K, s.card ≤ 3) ∧ Nonempty (AbstractSimplicialComplex.Realization K ≃ₜ X) :=
  (isLocallyPlanar_of_chartedSpace X).exists_finite_realization_homeomorph

/-- **Compact surfaces without boundary are triangulable** (Radó): a compact Hausdorff space charted
on the Euclidean plane is homeomorphic to the geometric realization of an abstract simplicial
complex. -/
theorem isTriangulable_of_compactSpace_of_chartedSpace [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] : IsTriangulable.{t} X :=
  (isLocallyPlanar_of_chartedSpace X).isTriangulable

end TauCeti
