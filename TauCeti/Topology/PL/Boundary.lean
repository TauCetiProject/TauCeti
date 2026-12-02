/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PL.Structure
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.HalfSpaceBoundary
public import TauCeti.Geometry.Manifold.Boundary.Invariance
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
import TauCeti.Geometry.Manifold.InvarianceOfDomain

/-!
# Topological invariance of the boundary of a PL manifold

Using the boundary characterization on the realization of a positive-dimensional combinatorial
manifold (`HalfSpaceBoundary`) and homeomorphism invariance of manifold boundary and interior
(`Geometry.Manifold.Boundary.Invariance`), we show that for any `n`-dimensional PL structure
`s : PLStructure M n`:

* Relative to any model with corners `I` on `M`, the manifold boundary `I.boundary M`
  corresponds under `s.e` to the points of `Realization s.K` whose support belongs to
  `manifoldBoundary s.K.toPreAbstractSimplicialComplex`, and `M` is boundaryless iff
  `manifoldBoundary s.K.toPreAbstractSimplicialComplex = ⊥`. (Compactness of `M` forces any
  chart model space of a nonempty `M` to be finite-dimensional.)
* For positive dimension `n + 1`, restricting `manifoldBoundary s.K.toPreAbstractSimplicialComplex`
  to its boundary vertices endows `I.boundary M` with a canonical `n`-dimensional PL structure
  `PLStructure.boundary` whose own combinatorial boundary is empty (`⊥`).
* Even without any `ChartedSpace` instance on `M` or `N`, any homeomorphism `M ≃ₜ N` carrying
  `s : PLStructure M m` and `t : PLStructure N n` respects the combinatorial boundary
  subpolyhedra and preserves emptiness of the combinatorial boundary.

## Main definitions

* `TauCeti.PLStructure.boundary`: the induced `n`-dimensional PL structure on `I.boundary M`
  obtained from an `(n + 1)`-dimensional PL structure on `M`.

## Main results

* `TauCeti.PLStructure.finiteDimensional_of_nonempty`: compactness of `M` forces the chart model
  space of a nonempty PL-structured space to be finite-dimensional.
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

private noncomputable def discreteChartAtZero {M : Type*} [TopologicalSpace M]
    [DiscreteTopology M] (x : M) :
    OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 0)) where
  toFun _ := 0
  invFun _ := x
  source := {x}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' _ _ := Set.mem_singleton x
  left_inv' _ hy := hy.symm
  right_inv' _ _ := Subsingleton.elim _ _
  open_source := isOpen_discrete _
  open_target := isOpen_univ
  continuousOn_toFun := continuous_const.continuousOn
  continuousOn_invFun := continuous_const.continuousOn

@[instance_reducible]
private noncomputable def discreteChartedSpaceZero (M : Type*) [TopologicalSpace M]
    [DiscreteTopology M] : ChartedSpace (EuclideanSpace ℝ (Fin 0)) M where
  atlas := Set.range discreteChartAtZero
  chartAt := discreteChartAtZero
  mem_chart_source _ := Set.mem_singleton _
  chart_mem_atlas := Set.mem_range_self

private theorem discreteTopology_of_plStructure_zero {M : Type u} [TopologicalSpace M]
    (s : PLStructure M 0) : DiscreteTopology M := by
  have hKbot : s.K = ⊥ :=
    AbstractSimplicialComplex.isCombinatorialManifold_zero_iff_eq_bot.mp s.isCombinatorialManifold
  have : DiscreteTopology (Realization s.K) := hKbot ▸ realizationBotDiscreteTopology
  exact s.e.discreteTopology

/-- Any charted-space model of a nonempty space carrying a PL structure is finite-dimensional. -/
theorem finiteDimensional_of_nonempty {M : Type u} [TopologicalSpace M] {n : ℕ}
    (s : PLStructure M n) {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) [ChartedSpace H M] [Nonempty M] :
    FiniteDimensional 𝕜 E :=
  letI := s.compactSpace
  letI := s.t2Space
  FiniteDimensional.of_locallyCompact_manifold M I

private theorem not_isBoundaryPoint_of_plStructure_zero {M : Type u} [TopologicalSpace M]
    (s : PLStructure M 0) {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
    [FiniteDimensional ℝ E] (x : M) : ¬ I.IsBoundaryPoint x := by
  have := discreteTopology_of_plStructure_zero s
  let := discreteChartedSpaceZero M
  intro hx
  have hx' : x ∈ (𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).boundary M :=
    ((Homeomorph.refl M).isBoundaryPoint_iff (𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) I x).mp hx
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx'
  exact hx'

section ChartedBoundary

variable {M : Type u} [TopologicalSpace M] {n : ℕ} (s : PLStructure M n)
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

/-- For any `n`-dimensional PL structure on a charted space `M`, a point lies on the manifold
boundary iff its barycentric support lies in `manifoldBoundary`. -/
theorem isBoundaryPoint_iff (x : M) :
    I.IsBoundaryPoint x ↔
      (s.e.symm x).val.support ∈ manifoldBoundary s.K.toPreAbstractSimplicialComplex := by
  cases n with
  | zero =>
    have : Nonempty M := ⟨x⟩
    have : FiniteDimensional ℝ E := s.finiteDimensional_of_nonempty I
    have hbot := s.isCombinatorialManifold.manifoldBoundary_eq_bot_of_zero
    exact iff_of_false (not_isBoundaryPoint_of_plStructure_zero s I x) (by simp [hbot])
  | succ n =>
    have : Nonempty M := ⟨x⟩
    have : FiniteDimensional ℝ E := s.finiteDimensional_of_nonempty I
    let := s.isCombinatorialManifold.realizationChartedSpace
    rw [← s.e.symm.isBoundaryPoint_iff I (𝓡∂ (n + 1)) x]
    exact s.isCombinatorialManifold.isBoundaryPoint_realizationChartedSpace_iff (s.e.symm x)

/-- For any `n`-dimensional PL structure on a charted space `M`, a point lies in the manifold
interior iff its barycentric support avoids `manifoldBoundary`. -/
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
  cases n with
  | zero =>
    have hbot := s.isCombinatorialManifold.manifoldBoundary_eq_bot_of_zero
    ext y
    simp only [mem_preimage, mem_ofPred_eq, hbot, PreAbstractSimplicialComplex.notMem_bot,
      iff_false]
    have : Nonempty M := ⟨s.e y⟩
    have : FiniteDimensional ℝ E := s.finiteDimensional_of_nonempty I
    exact not_isBoundaryPoint_of_plStructure_zero s I (s.e y)
  | succ n =>
    by_cases hM : Nonempty M
    · have : FiniteDimensional ℝ E := s.finiteDimensional_of_nonempty I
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
  refine (s.e.eq_preimage_iff_image_eq _ _).1 ?_
  rw [← I.compl_boundary, Set.preimage_compl, Homeomorph.coe_toEquiv,
    s.preimage_boundary I, Set.compl_ofPred]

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

end ChartedBoundary

section InducedBoundary

variable {M : Type u} [TopologicalSpace M] {n : ℕ} (s : PLStructure M (n + 1))
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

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
      have : FiniteDimensional ℝ E := s.finiteDimensional_of_nonempty I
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

/-- On underlying points of `M`, the triangulation homeomorphism of `s.boundary I` pushes
barycentric coordinates forward along `Subtype.val` and applies `s.e`. -/
@[simp]
theorem coe_boundary_e (y : Realization (s.boundary I).K) :
    ((s.boundary I).e y : M) =
      s.e ⟨Finsupp.mapDomain Subtype.val y.val,
        mapDomain_mem_realization_of_restrictToVertices manifoldBoundary_le y⟩ := by
  have hM : Nonempty M := ⟨((s.boundary I).e y : M)⟩
  have : FiniteDimensional ℝ E := s.finiteDimensional_of_nonempty I
  let := s.isCombinatorialManifold.realizationChartedSpace
  dsimp only [boundary]
  rw [dite_eq_left hM]
  erw [Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.coe_boundaryHomeomorph_apply]
  congr 1
  apply Subtype.ext
  exact restrictToVerticesRealizationHomeomorph_val
    (manifoldBoundary_le (K := s.K.toPreAbstractSimplicialComplex)) y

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

end InducedBoundary

section HomeomorphInvariance

private theorem isEmpty_of_plStructure_zero_succ {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {l : ℕ}
    (s : PLStructure M 0) (t : PLStructure N (l + 1)) (f : M ≃ₜ N) : IsEmpty M := by
  rw [← not_nonempty_iff]
  rintro ⟨x⟩
  have := discreteTopology_of_plStructure_zero s
  have : DiscreteTopology (Realization s.K) := s.e.symm.discreteTopology
  have : Nonempty (Realization s.K) := ⟨s.e.symm x⟩
  let := discreteChartedSpaceZero (Realization s.K)
  let := t.isCombinatorialManifold.realizationChartedSpace
  have hdim := (s.e.trans (f.trans t.e.symm)).finrank_eq_of_chartedSpace
    (𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) (𝓡∂ (l + 1))
  simp at hdim

private theorem manifoldBoundary_eq_bot_of_isEmpty {M : Type u} [TopologicalSpace M] {n : ℕ}
    (s : PLStructure M n) [IsEmpty M] :
    manifoldBoundary s.K.toPreAbstractSimplicialComplex = ⊥ := by
  refine eq_bot_iff.mpr fun σ hσ => ?_
  obtain ⟨y, -⟩ := AbstractSimplicialComplex.exists_support_eq
    (PreAbstractSimplicialComplex.manifoldBoundary_le hσ)
  exact IsEmpty.false (s.e y)

private theorem manifoldBoundary_eq_bot_of_zero_dim {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {m n : ℕ}
    (s : PLStructure M m) (t : PLStructure N n) (f : M ≃ₜ N) (hmn : m = 0 ∨ n = 0) :
    manifoldBoundary s.K.toPreAbstractSimplicialComplex = ⊥ ∧
      manifoldBoundary t.K.toPreAbstractSimplicialComplex = ⊥ := by
  rcases m with _ | k <;> rcases n with _ | l
  · exact ⟨s.isCombinatorialManifold.manifoldBoundary_eq_bot_of_zero,
      t.isCombinatorialManifold.manifoldBoundary_eq_bot_of_zero⟩
  · have : IsEmpty M := isEmpty_of_plStructure_zero_succ s t f
    have : IsEmpty N := f.symm.isEmpty
    exact ⟨s.isCombinatorialManifold.manifoldBoundary_eq_bot_of_zero,
      manifoldBoundary_eq_bot_of_isEmpty t⟩
  · have : IsEmpty N := isEmpty_of_plStructure_zero_succ t s f.symm
    have : IsEmpty M := f.isEmpty
    exact ⟨manifoldBoundary_eq_bot_of_isEmpty s,
      t.isCombinatorialManifold.manifoldBoundary_eq_bot_of_zero⟩
  · omega

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] {m n : ℕ}
  (s : PLStructure M m) (t : PLStructure N n)

/-- Any homeomorphism `f : M ≃ₜ N` between spaces carrying PL structures carries the
combinatorial boundary subpolyhedron of `s` onto that of `t`, without assuming any charted-space
instances on `M` or `N` or equal dimensions. -/
theorem image_manifoldBoundary_of_homeomorph (f : M ≃ₜ N) :
    (t.e.symm ∘ f ∘ s.e) ''
        {x : Realization s.K |
          x.val.support ∈ manifoldBoundary s.K.toPreAbstractSimplicialComplex} =
      {y : Realization t.K |
        y.val.support ∈ manifoldBoundary t.K.toPreAbstractSimplicialComplex} := by
  rcases m with _ | k
  · obtain ⟨hs, ht⟩ := manifoldBoundary_eq_bot_of_zero_dim s t f (Or.inl rfl)
    simp [hs, ht]
  · rcases n with _ | l
    · obtain ⟨hs, ht⟩ := manifoldBoundary_eq_bot_of_zero_dim s t f (Or.inr rfl)
      simp [hs, ht]
    · let := s.isCombinatorialManifold.realizationChartedSpace
      let := t.isCombinatorialManifold.realizationChartedSpace
      let g : Realization s.K ≃ₜ Realization t.K := s.e.trans (f.trans t.e.symm)
      have hg := g.image_boundary (𝓡∂ (k + 1)) (𝓡∂ (l + 1))
      rw [s.isCombinatorialManifold.boundary_realizationChartedSpace,
        t.isCombinatorialManifold.boundary_realizationChartedSpace] at hg
      exact hg

/-- Being boundaryless combinatorially (`manifoldBoundary = ⊥`) is invariant under homeomorphism
between spaces carrying PL structures. -/
theorem manifoldBoundary_eq_bot_iff_of_homeomorph (f : M ≃ₜ N) :
    manifoldBoundary s.K.toPreAbstractSimplicialComplex = ⊥ ↔
      manifoldBoundary t.K.toPreAbstractSimplicialComplex = ⊥ := by
  rcases m with _ | k
  · obtain ⟨hs, ht⟩ := manifoldBoundary_eq_bot_of_zero_dim s t f (Or.inl rfl)
    simp [hs, ht]
  · rcases n with _ | l
    · obtain ⟨hs, ht⟩ := manifoldBoundary_eq_bot_of_zero_dim s t f (Or.inr rfl)
      simp [hs, ht]
    · let := s.isCombinatorialManifold.realizationChartedSpace
      let := t.isCombinatorialManifold.realizationChartedSpace
      let g : Realization s.K ≃ₜ Realization t.K := s.e.trans (f.trans t.e.symm)
      have hbe : (𝓡∂ (k + 1)).boundary (Realization s.K) = ∅ ↔
          (𝓡∂ (l + 1)).boundary (Realization t.K) = ∅ :=
        g.boundary_eq_empty_iff (𝓡∂ (k + 1)) (𝓡∂ (l + 1))
      rw [s.isCombinatorialManifold.boundary_realizationChartedSpace,
        t.isCombinatorialManifold.boundary_realizationChartedSpace,
        eq_empty_iff_forall_notMem, eq_empty_iff_forall_notMem] at hbe
      simp only [Set.mem_ofPred_eq,
        AbstractSimplicialComplex.forall_support_notMem_iff_eq_bot manifoldBoundary_le] at hbe
      exact hbe

end HomeomorphInvariance

end TauCeti.PLStructure
