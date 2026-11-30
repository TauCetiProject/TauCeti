/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PL.Structure
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.HalfSpaceBoundary
public import TauCeti.Geometry.Manifold.Boundary.Homeomorph
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction

/-!
# Topological invariance of the boundary of a PL manifold

Using the boundary characterization on the realization of a positive-dimensional combinatorial
manifold (`HalfSpaceBoundary`) and homeomorphism invariance of manifold boundary and interior
(`Geometry.Manifold.Boundary.Homeomorph`), we show that for any `(n + 1)`-dimensional PL structure
`s : PLStructure M (n + 1)`:

* Relative to any model with corners `I` on `M`, the manifold boundary `I.boundary M`
  corresponds under `s.e` to the points of `Realization s.K` whose support belongs to
  `manifoldBoundary s.K.toPreAbstractSimplicialComplex`, and `M` is boundaryless iff
  `manifoldBoundary s.K.toPreAbstractSimplicialComplex = ⊥`. (Compactness of `M` forces any
  chart model space of a nonempty `M` to be finite-dimensional of dimension `n + 1`.)
* Restricting `manifoldBoundary s.K.toPreAbstractSimplicialComplex` to its boundary vertices endows
  `I.boundary M` with a canonical `n`-dimensional PL structure `PLStructure.boundary` whose own
  combinatorial boundary is empty (`⊥`).
* Even without any `ChartedSpace` instance on `M` or `N`, any homeomorphism `M ≃ₜ N` carrying
  `s : PLStructure M (n + 1)` and `t : PLStructure N (n + 1)` respects the combinatorial boundary
  subpolyhedra and preserves emptiness of the combinatorial boundary.

## Main definitions

* `TauCeti.PLStructure.boundary`: the induced `n`-dimensional PL structure on `I.boundary M`
  obtained from an `(n + 1)`-dimensional PL structure on `M`.

## Main results

* `TauCeti.PLStructure.isBoundaryPoint_iff` and `TauCeti.PLStructure.isInteriorPoint_iff`
* `TauCeti.PLStructure.preimage_boundary`, `TauCeti.PLStructure.image_boundary`, and
  `TauCeti.PLStructure.image_manifoldInterior`
* `TauCeti.PLStructure.boundary_eq_empty_iff` and `TauCeti.PLStructure.boundarylessManifold_iff`
* `TauCeti.PLStructure.boundary_ι`, `TauCeti.PLStructure.boundary_K`, and
  `TauCeti.PLStructure.coe_boundary_e`
* `TauCeti.PLStructure.manifoldBoundary_boundary_eq_bot`
* `TauCeti.PLStructure.image_manifoldBoundary_of_homeomorph` and
  `TauCeti.PLStructure.manifoldBoundary_eq_bot_iff_of_homeomorph`

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapters 2–3 (boundary of a PL manifold and closedness of the boundary).
-/

public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex Set Module Topology
open scoped Manifold

namespace TauCeti.PLStructure

attribute [local instance] Classical.decEq

section ChartedBoundary

variable {M : Type u} [TopologicalSpace M] {n : ℕ} (s : PLStructure M (n + 1))
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

private theorem finiteDimensional_of_plStructure
    (s : PLStructure M (n + 1)) {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [Nonempty M] :
    FiniteDimensional ℝ E := by
  have : CompactSpace M := s.compactSpace
  have : T2Space M := s.t2Space
  obtain ⟨x⟩ := ‹Nonempty M›
  let c := extChartAt I x
  obtain ⟨z, hz⟩ := interior_extChartAt_target_nonempty I x
  let y := c.symm z
  have hy : y ∈ c.source := c.map_target (interior_subset hz)
  have hcy : c y = z := c.right_inv (interior_subset hz)
  have hO : IsOpen (c.source ∩ c ⁻¹' interior c.target) :=
    isOpen_extChartAt_preimage' x isOpen_interior
  obtain ⟨K, hKc, hyK, hKsub⟩ :=
    exists_compact_subset hO ⟨hy, by simpa only [mem_preimage, hcy] using hz⟩
  have hK_im : IsCompact (c '' K) :=
    hKc.image_of_continuousOn ((continuousOn_extChartAt x).mono (hKsub.trans inter_subset_left))
  have hKnhds : K ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hyK
  have hznhds : c '' K ∈ 𝓝 z := by
    have h1 : c.symm ⁻¹' K ∈ 𝓝 z :=
      hcy ▸ (continuousAt_extChartAt_symm' hy).preimage_mem_nhds
        ((c.left_inv hy).symm ▸ hKnhds)
    refine Filter.mem_of_superset (Filter.inter_mem (isOpen_interior.mem_nhds hz) h1) ?_
    rintro w ⟨hwI, hwK⟩
    exact ⟨c.symm w, hwK, c.right_inv (interior_subset hwI)⟩
  obtain ⟨r, hr₀, hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hznhds
  exact .of_isCompact_closedBall ℝ hr₀ (hK_im.of_isClosed_subset Metric.isClosed_closedBall hr)

/-- For any `(n + 1)`-dimensional PL structure on a charted space `M`, a point lies on the
manifold boundary iff its barycentric support lies in `manifoldBoundary`. -/
theorem isBoundaryPoint_iff (x : M) :
    I.IsBoundaryPoint x ↔
      (s.e.symm x).val.support ∈ manifoldBoundary s.K.toPreAbstractSimplicialComplex := by
  have : Nonempty M := ⟨x⟩
  have : FiniteDimensional ℝ E := finiteDimensional_of_plStructure s I
  let := s.isCombinatorialManifold.realizationChartedSpace
  rw [s.e.symm.isBoundaryPoint_iff I (𝓡∂ (n + 1)) x]
  exact s.isCombinatorialManifold.isBoundaryPoint_realizationChartedSpace_iff (s.e.symm x)

/-- For any `(n + 1)`-dimensional PL structure on a charted space `M`, a point lies in the
manifold interior iff its barycentric support avoids `manifoldBoundary`. -/
theorem isInteriorPoint_iff (x : M) :
    I.IsInteriorPoint x ↔
      (s.e.symm x).val.support ∉ manifoldBoundary s.K.toPreAbstractSimplicialComplex := by
  rw [I.isInteriorPoint_iff_not_isBoundaryPoint]
  exact not_congr (s.isBoundaryPoint_iff I x)

/-- The preimage of `I.boundary M` in `Realization s.K` under `s.e` is the subpolyhedron spanned
by `manifoldBoundary`. -/
theorem preimage_boundary :
    s.e ⁻¹' I.boundary M =
      {x : Realization s.K |
        x.val.support ∈ manifoldBoundary s.K.toPreAbstractSimplicialComplex} := by
  by_cases hM : Nonempty M
  · have : FiniteDimensional ℝ E := finiteDimensional_of_plStructure s I
    let := s.isCombinatorialManifold.realizationChartedSpace
    rw [s.e.preimage_boundary (𝓡∂ (n + 1)) I]
    exact s.isCombinatorialManifold.boundary_realizationChartedSpace
  · have : IsEmpty M := not_nonempty_iff.mp hM
    have : IsEmpty (Realization s.K) := s.e.isEmpty
    exact (Set.eq_empty_of_isEmpty _).trans (Set.eq_empty_of_isEmpty _).symm

/-- `I.boundary M` is the `s.e`-image of the combinatorial boundary subpolyhedron. -/
theorem image_boundary :
    s.e '' {x : Realization s.K |
      x.val.support ∈ manifoldBoundary s.K.toPreAbstractSimplicialComplex} = I.boundary M :=
  (s.e.eq_preimage_iff_image_eq _ _).1 (s.preimage_boundary I).symm

/-- `I.interior M` is the `s.e`-image of the complement of the combinatorial boundary
subpolyhedron. -/
theorem image_manifoldInterior :
    s.e '' {x : Realization s.K |
      x.val.support ∉ manifoldBoundary s.K.toPreAbstractSimplicialComplex} = I.interior M := by
  by_cases hM : Nonempty M
  · have : FiniteDimensional ℝ E := finiteDimensional_of_plStructure s I
    let := s.isCombinatorialManifold.realizationChartedSpace
    rw [← s.isCombinatorialManifold.interior_realizationChartedSpace]
    exact s.e.image_manifoldInterior (𝓡∂ (n + 1)) I
  · have : IsEmpty M := not_nonempty_iff.mp hM
    exact (Set.eq_empty_of_isEmpty _).trans (Set.eq_empty_of_isEmpty _).symm

/-- The manifold boundary of `M` is empty iff the combinatorial boundary of `s.K` is `⊥`. -/
theorem boundary_eq_empty_iff :
    I.boundary M = ∅ ↔ manifoldBoundary s.K.toPreAbstractSimplicialComplex = ⊥ := by
  rw [← s.image_boundary I, image_eq_empty, eq_empty_iff_forall_notMem]
  exact AbstractSimplicialComplex.forall_support_notMem_iff_eq_bot manifoldBoundary_le

/-- `M` is a boundaryless manifold iff the combinatorial boundary of `s.K` is `⊥`. -/
theorem boundarylessManifold_iff :
    BoundarylessManifold I M ↔ manifoldBoundary s.K.toPreAbstractSimplicialComplex = ⊥ := by
  rw [← ModelWithCorners.Boundaryless.iff_boundary_eq_empty]
  exact s.boundary_eq_empty_iff I

/-- The boundary `I.boundary M` inherits an `n`-dimensional PL structure by restricting the
combinatorial boundary of `s.K` to its boundary vertices. The body is exposed so that the
vertex type and triangulating complex of `s.boundary I` are given by `restrictToVertices`
definitionally. -/
@[expose] def boundary : PLStructure (I.boundary M) n where
  ι := {v : s.ι // ({v} : Finset s.ι) ∈ manifoldBoundary s.K.toPreAbstractSimplicialComplex}
  K := (manifoldBoundary s.K.toPreAbstractSimplicialComplex).restrictToVertices
  isCombinatorialManifold := by
    rw [isCombinatorialManifold_congr_decidableEq (Classical.decEq _) Subtype.instDecidableEq,
      ← isCombinatorialManifold_map_iff Subtype.val_injective, map_val_restrictToVertices]
    exact s.isCombinatorialManifold.isCombinatorialManifold_manifoldBoundary
  e :=
    letI := Classical.propDecidable
    if hM : Nonempty M then
      have : FiniteDimensional ℝ E := by
        have : CompactSpace M := s.compactSpace
        have : T2Space M := s.t2Space
        obtain ⟨x⟩ := hM
        let c := extChartAt I x
        obtain ⟨z, hz⟩ := interior_extChartAt_target_nonempty I x
        have hy := c.map_target (interior_subset hz)
        have hcy : extChartAt I x (c.symm z) = z := c.right_inv (interior_subset hz)
        obtain ⟨K, hKc, hyK, hKsub⟩ := exists_compact_subset
          (isOpen_extChartAt_preimage' x isOpen_interior)
          ⟨hy, by rw [mem_preimage, hcy]; exact hz⟩
        have hznhds : c '' K ∈ 𝓝 z := Filter.mem_of_superset (Filter.inter_mem
          (isOpen_interior.mem_nhds hz) (hcy ▸
            (continuousAt_extChartAt_symm' hy).preimage_mem_nhds ((c.left_inv hy).symm ▸
              mem_interior_iff_mem_nhds.mp hyK)))
          fun w hw => ⟨c.symm w, hw.2, c.right_inv (interior_subset hw.1)⟩
        obtain ⟨r, hr₀, hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hznhds
        exact .of_isCompact_closedBall ℝ hr₀ ((hKc.image_of_continuousOn
          ((continuousOn_extChartAt x).mono (hKsub.trans inter_subset_left))).of_isClosed_subset
          Metric.isClosed_closedBall hr)
      let := s.isCombinatorialManifold.realizationChartedSpace
      (restrictToVerticesRealizationHomeomorph
        (K := s.K) (manifoldBoundary_le (K := s.K.toPreAbstractSimplicialComplex))).trans
        ((Homeomorph.setCongr s.isCombinatorialManifold.boundary_realizationChartedSpace.symm).trans
          (s.e.boundaryHomeomorph (𝓡∂ (n + 1)) I))
    else
      have hEm : IsEmpty M := not_nonempty_iff.mp hM
      have : IsEmpty (I.boundary M) := ⟨fun x => hEm.false x.val⟩
      have : IsEmpty
          (Realization (manifoldBoundary s.K.toPreAbstractSimplicialComplex).restrictToVertices) :=
        ⟨fun y => hEm.false (s.e (restrictToVerticesRealizationHomeomorph (K := s.K)
          (manifoldBoundary_le (K := s.K.toPreAbstractSimplicialComplex)) y).val)⟩
      { toEquiv := Equiv.equivOfIsEmpty _ _
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }

/-- The vertex type of `s.boundary I` consists of the boundary vertices of `s.K`. -/
@[simp]
theorem boundary_ι :
    (s.boundary I).ι =
      {v : s.ι // ({v} : Finset s.ι) ∈ manifoldBoundary s.K.toPreAbstractSimplicialComplex} :=
  (rfl)

/-- The triangulating complex of `s.boundary I` is the vertex restriction of the combinatorial
boundary of `s.K`. -/
@[simp]
theorem boundary_K :
    (s.boundary I).K =
      (manifoldBoundary s.K.toPreAbstractSimplicialComplex).restrictToVertices :=
  (rfl)

private theorem coe_boundary_e_aux
    (s : PLStructure M (n + 1)) {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
    [FiniteDimensional ℝ E]
    (y : Realization (manifoldBoundary s.K.toPreAbstractSimplicialComplex).restrictToVertices) :
    let := s.isCombinatorialManifold.realizationChartedSpace
    (((restrictToVerticesRealizationHomeomorph
        (K := s.K) (manifoldBoundary_le (K := s.K.toPreAbstractSimplicialComplex))).trans
        ((Homeomorph.setCongr s.isCombinatorialManifold.boundary_realizationChartedSpace.symm).trans
          (s.e.boundaryHomeomorph (𝓡∂ (n + 1)) I)) y : I.boundary M) : M) =
      s.e ⟨Finsupp.mapDomain Subtype.val y.val,
        mapDomain_mem_realization_of_restrictToVertices manifoldBoundary_le y⟩ := by
  dsimp only
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.coe_boundaryHomeomorph_apply]
  congr 1
  apply Subtype.ext
  exact restrictToVerticesRealizationHomeomorph_val
    (manifoldBoundary_le (K := s.K.toPreAbstractSimplicialComplex)) y

/-- On underlying points of `M`, the triangulation homeomorphism of `s.boundary I` pushes
barycentric coordinates forward along `Subtype.val` and applies `s.e`. -/
@[simp]
theorem coe_boundary_e (y : Realization (s.boundary I).K) :
    ((s.boundary I).e y : M) =
      s.e ⟨Finsupp.mapDomain Subtype.val y.val,
        mapDomain_mem_realization_of_restrictToVertices manifoldBoundary_le y⟩ := by
  have hM : Nonempty M := ⟨((s.boundary I).e y : M)⟩
  have : FiniteDimensional ℝ E := finiteDimensional_of_plStructure s I
  let := s.isCombinatorialManifold.realizationChartedSpace
  dsimp only [boundary]
  rw [dite_eq_left hM]
  exact coe_boundary_e_aux s I y

/-- The induced PL structure on the boundary `I.boundary M` is itself boundaryless: its
combinatorial boundary is `⊥`. -/
theorem manifoldBoundary_boundary_eq_bot :
    manifoldBoundary (s.boundary I).K.toPreAbstractSimplicialComplex = ⊥ := by
  let B := (manifoldBoundary s.K.toPreAbstractSimplicialComplex).restrictToVertices
  have hmb :
      manifoldBoundary (s.boundary I).K.toPreAbstractSimplicialComplex =
        @manifoldBoundary _ Subtype.instDecidableEq B.toPreAbstractSimplicialComplex :=
    manifoldBoundary_congr_decidableEq
      (K := B.toPreAbstractSimplicialComplex) (Classical.decEq _) Subtype.instDecidableEq
  have hbot :
      @manifoldBoundary _ Subtype.instDecidableEq B.toPreAbstractSimplicialComplex = ⊥ := by
    apply map_injective Subtype.val_injective
    dsimp only
    rw [map_manifoldBoundary _ Subtype.val_injective, map_val_restrictToVertices,
      PreAbstractSimplicialComplex.map_bot]
    exact s.isCombinatorialManifold.manifoldBoundary_manifoldBoundary
  exact hmb.trans hbot

end ChartedBoundary

section HomeomorphInvariance

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] {n : ℕ}
  (s : PLStructure M (n + 1)) (t : PLStructure N (n + 1))

/-- Any homeomorphism `f : M ≃ₜ N` between spaces carrying `(n + 1)`-dimensional PL structures
carries the combinatorial boundary subpolyhedron of `s` onto that of `t`, without assuming any
charted-space instances on `M` or `N`. -/
theorem image_manifoldBoundary_of_homeomorph (f : M ≃ₜ N) :
    (t.e.symm ∘ f ∘ s.e) ''
        {x : Realization s.K |
          x.val.support ∈ manifoldBoundary s.K.toPreAbstractSimplicialComplex} =
      {y : Realization t.K |
        y.val.support ∈ manifoldBoundary t.K.toPreAbstractSimplicialComplex} := by
  let := s.isCombinatorialManifold.realizationChartedSpace
  let := t.isCombinatorialManifold.realizationChartedSpace
  let g : Realization s.K ≃ₜ Realization t.K := s.e.trans (f.trans t.e.symm)
  have hg := g.image_boundary (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
  rw [s.isCombinatorialManifold.boundary_realizationChartedSpace,
    t.isCombinatorialManifold.boundary_realizationChartedSpace] at hg
  exact hg

/-- Being boundaryless combinatorially (`manifoldBoundary = ⊥`) is invariant under homeomorphism
between spaces carrying `(n + 1)`-dimensional PL structures. -/
theorem manifoldBoundary_eq_bot_iff_of_homeomorph (f : M ≃ₜ N) :
    manifoldBoundary s.K.toPreAbstractSimplicialComplex = ⊥ ↔
      manifoldBoundary t.K.toPreAbstractSimplicialComplex = ⊥ := by
  let := s.isCombinatorialManifold.realizationChartedSpace
  let := t.isCombinatorialManifold.realizationChartedSpace
  let g : Realization s.K ≃ₜ Realization t.K := s.e.trans (f.trans t.e.symm)
  have hbe : (𝓡∂ (n + 1)).boundary (Realization s.K) = ∅ ↔
      (𝓡∂ (n + 1)).boundary (Realization t.K) = ∅ :=
    g.boundary_eq_empty_iff (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
  rw [s.isCombinatorialManifold.boundary_realizationChartedSpace,
    t.isCombinatorialManifold.boundary_realizationChartedSpace,
    eq_empty_iff_forall_notMem, eq_empty_iff_forall_notMem] at hbe
  simp only [Set.mem_ofPred_eq,
    AbstractSimplicialComplex.forall_support_notMem_iff_eq_bot manifoldBoundary_le] at hbe
  exact hbe

end HomeomorphInvariance

end TauCeti.PLStructure
