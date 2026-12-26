/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.CWComplex.Regular.OfCells
public import TauCeti.Topology.TameDisc.LocallyPlanar
public import TauCeti.Topology.TameDisc.Subdivision
import TauCeti.Topology.Path.Arc
import TauCeti.Topology.TameDisc.Surface

/-!
# Regular cell decompositions of compact surfaces

This file proves that a compact Hausdorff surface without boundary has a finite regular cell
decomposition into points, arcs and closed discs
(`TauCeti.exists_regularCellDecomposition_of_chartedSpace`). It need not be connected or orientable.

By `TauCeti.IsLocallyPlanar.exists_isDiscSubdivision_univ` the surface is the union of finitely many
tame closed discs with disjoint interiors, and there is a set `G` in which the frontier of each disc
is relatively open apart from finitely many points. Collect these points in a finite set `V`, and
add two points of the frontier of each disc. Then `V` cuts the frontier of each disc into arcs. If
two such arcs, for different discs, have a common point outside `V`, they are equal: without its
endpoints the first arc is connected, and the set of its points in the second arc is both open
and closed in it. So the points of `V`, the arcs and the discs are the cells of a regular cell
decomposition (`TauCeti.IsDiscSubdivision.exists_regularCellDecomposition`).

## Main results

* `TauCeti.IsArcBetween.isClosedCell`, `TauCeti.IsTameDisc.isClosedCell`: arcs and tame discs are
  closed cells of dimensions one and two.
* `TauCeti.IsDiscSubdivision.exists_regularCellDecomposition`: a subdivision of the whole space into
  discs, whose frontiers are relatively open in a common set `G` apart from finitely many points, is
  refined to a finite regular cell decomposition with the same discs as two-dimensional cells.
* `TauCeti.exists_regularCellDecomposition_of_chartedSpace`: a compact surface has a finite regular
  cell decomposition into points, arcs and discs.
-/

public section

open Function Metric Set Topology

universe u

namespace TauCeti

section

variable {X : Type*} [TopologicalSpace X] [T2Space X] {D σ : Set X} {a b : X}

/-- An arc is a closed cell with boundary its two endpoints, modelled on any one-dimensional real
normed space. -/
theorem IsArcBetween.isClosedCell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : IsArcBetween a b σ) (hE : Module.finrank ℝ E = 1) : IsClosedCell E σ {a, b} := by
  obtain ⟨γ, hγ, rfl⟩ := isArcBetween_iff.1 h
  obtain ⟨e, he⟩ := Path.exists_homeomorph_range_closedBall hγ hE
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

/-- A tame disc is a closed cell with boundary its frontier, modelled on the plane. -/
theorem IsTameDisc.isClosedCell (hD : IsTameDisc D) : IsClosedCell ℂ D (frontier D) := by
  obtain ⟨e, he, rfl⟩ := isTameDisc_iff.1 hD
  refine isClosedCell_iff.2 ⟨fun v ↦ e v, he.continuous.comp continuous_subtypeVal,
    he.injective.comp Subtype.val_injective, (image_eq_range e _).symm, ?_⟩
  have hs : Subtype.val '' {v : closedBall (0 : ℂ) 1 | ‖v.val‖ = 1} = sphere 0 1 :=
    Subset.antisymm (image_subset_iff.2 fun v hv ↦ mem_sphere_zero_iff_norm.2 hv)
      fun v hv ↦ ⟨⟨v, sphere_subset_closedBall hv⟩, mem_sphere_zero_iff_norm.1 hv, rfl⟩
  rw [he.frontier_image_closedBall, ← hs, image_image]

end

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- The vertices, edges and faces of a subdivision into discs. The vertices form a finite set `V` in
the grid. The edges form a finite family `E` of arcs in the grid, each of which meets `V` exactly in
its endpoints, and which meet each other only in `V`. The frontier of every disc is a union of
edges. -/
private theorem IsDiscSubdivision.exists_vertices_edges {𝓕 : Set (Set X)} {D G : Set X}
    (h : IsDiscSubdivision 𝓕 D) (hG : ∀ A ∈ 𝓕, IsRelOpenExceptFinite (frontier A) G) :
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
    (hEpw : E.Pairwise fun τ τ' ↦ τ ∩ τ' ⊆ V) {K B : V ⊕ (E ⊕ 𝓕) → Set X}
    (hK : K = Sum.elim (fun v ↦ {v.val}) (Sum.elim Subtype.val Subtype.val))
    (hB : B = Sum.elim (fun _ ↦ ∅) (Sum.elim (fun τ ↦ τ.val ∩ V) fun A ↦ frontier A.val)) :
    Pairwise fun i j ↦ Disjoint (K i \ B i) (K j \ B j) := by
  have hint : ∀ A ∈ 𝓕, ∀ x ∈ A \ frontier A, x ∉ discGrid 𝓕 := fun A hA x hx ↦
    disjoint_left.1 (h.disjoint_interior_discGrid hA)
      ((mem_interior_iff_notMem_frontier hx.1).2 hx.2)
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
  rintro (v | τ | A) (w | τ' | A') hne <;> simp only [hK, hB, Sum.elim_inl, Sum.elim_inr]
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

/-- **From discs to cells.** Let `X` be the union of finitely many tame discs with disjoint
interiors, such that the frontiers of the discs are relatively open in a set `G` apart from finitely
many points, in the sense of `TauCeti.IsRelOpenExceptFinite`. Then `X` has a finite regular cell
decomposition into points, arcs and discs, whose two-dimensional closed cells are the given discs.
Smaller cells have smaller dimension. -/
theorem IsDiscSubdivision.exists_regularCellDecomposition {𝓕 : Set (Set X)} {G : Set X}
    (h : IsDiscSubdivision 𝓕 univ) (hG : ∀ A ∈ 𝓕, IsRelOpenExceptFinite (frontier A) G) :
    ∃ (ι : Type u) (_ : Finite ι) (n : ι → ℕ) (_ : PartialOrder ι)
      (D : RegularCellDecomposition ι (fun i ↦ EuclideanSpace ℝ (Fin (n i))) X),
      StrictMono n ∧ (∀ i, n i ≤ 2) ∧ D.closedCell '' {i | n i = 2} = 𝓕 := by
  obtain ⟨V, hV, hVg, E, hEfin, hE, hEpw, hEA⟩ := h.exists_vertices_edges hG
  have : Finite V := hV
  have : Finite E := hEfin
  have : Finite 𝓕 := h.finite
  obtain ⟨n, hn⟩ : ∃ n : V ⊕ (E ⊕ 𝓕) → ℕ,
    n = Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) fun _ ↦ 2) := ⟨_, rfl⟩
  obtain ⟨K, hKd⟩ : ∃ K : V ⊕ (E ⊕ 𝓕) → Set X,
    K = Sum.elim (fun v ↦ {v.val}) (Sum.elim Subtype.val Subtype.val) := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : V ⊕ (E ⊕ 𝓕) → Set X,
    B = Sum.elim (fun _ ↦ ∅) (Sum.elim (fun τ ↦ τ.val ∩ V) fun A ↦ frontier A.val) := ⟨_, rfl⟩
  have hK : ∀ i, IsClosedCell (EuclideanSpace ℝ (Fin (n i))) (K i) (B i) := by
    rw [hn, hKd, hBd]
    rintro (v | τ | A)
    · iterate 3 rw [Sum.elim_inl]
      exact .singleton _ v.val
    · obtain ⟨-, a, b, hab, hτV⟩ := hE τ τ.property
      iterate 3 rw [Sum.elim_inr, Sum.elim_inl]
      rw [hτV]
      exact hab.isClosedCell (by simp)
    · iterate 3 rw [Sum.elim_inr, Sum.elim_inr]
      exact (h.isTameDisc A A.property).isClosedCell.of_linearIsometryEquiv
        Complex.orthonormalBasisOneI.repr.symm
  have hdisj := h.pairwise_disjoint_cells hVg (fun τ hτ ↦ (hE τ hτ).1) hEpw hKd hBd
  have hB : ∀ i, ∀ x ∈ B i, ∃ j, x ∈ K j ∧ K j ⊆ B i := by
    rintro (v | τ | A) x hx <;> simp only [hBd, Sum.elim_inl, Sum.elim_inr] at hx ⊢
    · exact absurd hx (notMem_empty x)
    · exact ⟨Sum.inl ⟨x, hx.2⟩, by simp [hKd], by simpa [hKd] using hx⟩
    · obtain ⟨τ, hτ, hxτ, hτA⟩ := hEA A A.property x hx
      exact ⟨Sum.inr (Sum.inl ⟨τ, hτ⟩), by simpa [hKd] using hxτ, by simpa [hKd] using hτA⟩
  have hcov : ⋃ i, K i = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨A, hA, hxA⟩ := h.sUnion_eq.symm ▸ mem_univ x
    exact mem_iUnion.2 ⟨Sum.inr (Sum.inr ⟨A, hA⟩), by simpa [hKd] using hxA⟩
  obtain ⟨hι, D, -, hlt, hD⟩ := TauCeti.exists_regularCellDecomposition hK hdisj hB hcov
  refine ⟨_, inferInstance, n, hι, D, fun i j hij ↦ ?_, ?_, ?_⟩
  · -- The boundary of a point is empty, that of an arc finite, and that of a disc in the grid.
    have hsub := hlt i j hij
    rcases j with w | τ' | A' <;> simp only [hBd, Sum.elim_inl, Sum.elim_inr] at hsub
    · exact absurd (hsub (hK i).sdiff_nonempty.some_mem.1) (notMem_empty _)
    · rcases i with v | τ | A
      · simp [hn]
      · obtain ⟨-, a, b, hab, -⟩ := hE τ τ.property
        simp only [hKd, Sum.elim_inl, Sum.elim_inr] at hsub
        exact absurd (hV.subset (hsub.trans inter_subset_right)) hab.infinite
      · simp only [hKd, Sum.elim_inr] at hsub
        exact absurd ((hsub.trans inter_subset_right).trans hVg) (h.not_subset_discGrid A.property)
    · rcases i with v | τ | A
      · simp [hn]
      · simp [hn]
      · simp only [hKd, Sum.elim_inr] at hsub
        exact absurd (hsub.trans (frontier_subset_discGrid A'.property))
          (h.not_subset_discGrid A.property)
  · rintro (_ | _ | _) <;> simp [hn]
  · ext A
    constructor
    · rintro ⟨v | τ | A, hi, rfl⟩
      · simp [hn] at hi
      · simp [hn] at hi
      · rw [hD, hKd, Sum.elim_inr, Sum.elim_inr]
        exact A.property
    · exact fun hA ↦ ⟨Sum.inr (Sum.inr ⟨A, hA⟩), by simp [hn],
        by rw [hD, hKd, Sum.elim_inr, Sum.elim_inr]⟩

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

/-- **Compact surfaces have finite regular cell decompositions** into points, arcs and discs. Here a
surface is a Hausdorff space charted on a two-dimensional real normed space, for instance on `ℂ` or
on the Euclidean plane, so it has no boundary; it need not be connected or orientable. -/
theorem exists_regularCellDecomposition_of_chartedSpace [CompactSpace X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : Module.finrank ℝ E = 2) [ChartedSpace E X] :
    ∃ (ι : Type u) (_ : Finite ι) (n : ι → ℕ) (_ : PartialOrder ι)
      (D : RegularCellDecomposition ι (fun i ↦ EuclideanSpace ℝ (Fin (n i))) X),
      StrictMono n ∧ (∀ i, n i ≤ 2) ∧ (∀ i, n i = 2 → IsTameDisc (D.closedCell i)) ∧
        ⋃₀ (D.closedCell '' {i | n i = 2}) = univ :=
  (isLocallyPlanar_of_chartedSpace hE X).exists_regularCellDecomposition

end TauCeti
