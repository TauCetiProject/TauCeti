/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Degree

/-!
# Local indices in coordinates of a complex line bundle

A complex-linear coordinate on a model fibre identifies the section's index with the local
index of its scalar coordinate in a holomorphic base chart. This applies to any
one-dimensional model fibre, including the `Fin 1 → ℂ` model of finite-rank cores.
-/

public section

noncomputable section

open Bundle Module Set Complex Filter
open scoped Manifold Topology

namespace TauCeti.VectorBundleOrientation

private theorem complexHomologicalOrientation_zero :
    complexHomologicalOrientation ℂ 0 =
      Complex.orientation.localOrientation finrank_real_complex := by
  rw [complexHomologicalOrientation_apply]
  exact (Complex.orientation.localOrientation_eq_localOrientationOfOrientedChart_refl
    finrank_real_complex).symm

variable {M F : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F] {E : M → Type}
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℂ F E]

local instance : VectorBundle ℝ F E := VectorBundle.restrictScalars ℝ ℂ F E

/-- The canonical orientation of the model fibre, with its real dimension reindexed as two. -/
private def lineOrientation (h : 2 * finrank ℂ F = 2) : Orientation ℝ F (Fin 2) :=
  Orientation.reindex ℝ F (finCongr h) (complexOrientation F)

private theorem localIndex_lineCoordinate {L : F ≃L[ℂ] ℂ} [FiniteDimensional ℝ F]
    {O : HomologicalOrientation F F 2} {h : 2 * finrank ℂ F = 2} (hF : finrank ℝ F = 2)
    (hO : O 0 = (lineOrientation h).localOrientation hF) :
    O.localIndex (complexHomologicalOrientation ℂ) ⟨L, L.continuous⟩ 0 = 1 := by
  let Lr := (L.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv
  have hω : (lineOrientation h).map _ Lr.toLinearEquiv = Complex.orientation := by
    change (lineOrientation h).map _ (L.toLinearEquiv.restrictScalars ℝ) = Complex.orientation
    rw [lineOrientation, Orientation.map_reindex, LinearEquiv.map_complexOrientation,
      ← Orientation.reindex_trans, ← reindex_complexOrientation_complex]
    congr
  let l : C(F, ℂ) := (Lr : F →L[ℝ] ℂ)
  have hmaps : (⟨L, L.continuous⟩ : C(F, ℂ)) = l := ContinuousMap.ext fun _ ↦ rfl
  have hsub : l ⁻¹' {(0 : ℂ)} ⊆ {(0 : F)} :=
    fun _ (hx : Lr _ = 0) ↦ Lr.injective (hx.trans (map_zero Lr).symm)
  rw [hmaps]
  refine (O.localIndex_eq_iff_of_preimage_subset _ finrank_real_complex l (map_zero Lr) hsub).2 ?_
  rw [hO, one_zsmul, complexHomologicalOrientation_zero, ← hω,
    Orientation.localOrientation_map Lr _ hF finrank_real_complex, LocalOrientation.coe_map,
    ContinuousLinearEquiv.complZeroPairIso_hom, localHomologyMap_def]

/-- The scalar germ of a section at a zero, in a holomorphic base chart and a complex-linear
fibre chart, has a continuous extension whose local index is the section index. -/
theorem exists_eventuallyEq_and_sectionIndex_complex_eq_localIndex {s : ∀ x, E x}
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) {z : M} (hsz : s z = 0)
    {e : Trivialization F (π F E)} [MemTrivializationAtlas e] (hze : z ∈ e.baseSet)
    {φ : OpenPartialHomeomorph M ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 M)
    (hzφ : z ∈ φ.source) (L : F ≃L[ℂ] ℂ) (h : 2 * finrank ℂ F = 2)
    {g : ℂ → ℂ} (hg : ∀ᶠ x in 𝓝 z, g (φ x) = L (e (TotalSpace.mk' F x (s x))).2) :
    ∃ G : C(ℂ, ℂ), G =ᶠ[𝓝 (φ z)] g ∧
      (reindex (finCongr h) (complex F E)).sectionIndex
          (by rwa [finrank_real_eq_two_mul_finrank_complex])
          (complexHomologicalOrientation M) hs z =
        (complexHomologicalOrientation ℂ).localIndex (complexHomologicalOrientation ℂ) G (φ z) := by
  let : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  let U : TopologicalSpace.Opens M :=
    ⟨e.baseSet ∩ φ.source, e.open_baseSet.inter φ.open_source⟩
  have hz : z ∈ U := ⟨hze, hzφ⟩
  have hUe : (U : Set M) ⊆ e.baseSet := inter_subset_left
  have hUφ : (U : Set M) ⊆ φ.source := inter_subset_right
  have hj := φ.isOpenEmbedding_comp U.isOpenEmbedding' (by simpa using hUφ)
  let O := complexHomologicalOrientation ℂ
  have hsource : O.comap hj =
      (complexHomologicalOrientation M).comap U.isOpenEmbedding' :=
    (comap_complexHomologicalOrientation_of_mem_maximalAtlas hφ hUφ).trans
      (comap_subtypeVal_complexHomologicalOrientation U.isOpenEmbedding').symm
  let O' : HomologicalOrientation F F 2 :=
    .ofSimplyConnectedSpace 0 ((lineOrientation h).localOrientation
      (by rwa [finrank_real_eq_two_mul_finrank_complex]))
  have hO' : O' 0 = (lineOrientation h).localOrientation
      (by rwa [finrank_real_eq_two_mul_finrank_complex]) :=
    HomologicalOrientation.ofSimplyConnectedSpace_apply_self _ _
  let f := fiberCoord hs e hUe
  let l : C(F, ℂ) := ⟨L, L.continuous⟩
  let x : U := ⟨z, hz⟩
  have hfx : f x = 0 := (fiberCoord_eq_zero_iff hs e hUe x).2 hsz
  have hliso : ∀ᶠ w in 𝓝[≠] f x, l w ≠ l (f x) :=
    Eventually.mono self_mem_nhdsWithin fun _ hw h ↦ hw (L.injective h)
  have hL : (O.comap hj).localIndex O (l.comp f) x = (O.comap hj).localIndex O' f x := by
    rw [(O.comap hj).localIndex_comp O' O finrank_real_complex hliso, hfx,
      localIndex_lineCoordinate (by rwa [finrank_real_eq_two_mul_finrank_complex]) hO', one_mul]
  have hread : ∀ᶠ y : U in 𝓝 x, g (φ y) = id ((l.comp f) y) := by
    filter_upwards [(continuous_subtypeVal.tendsto x).eventually hg] with y hy
    change g (φ y) = L (fiberCoord hs e hUe y)
    simpa only [fiberCoord_apply] using hy
  obtain ⟨G, hG, hindex⟩ := O.exists_eventuallyEq_and_localIndex_comap_eq O
    finrank_real_complex hj Topology.IsOpenEmbedding.id (f := l.comp f) (x := x) hread
  refine ⟨G, hG, ?_⟩
  rw [sectionIndex_eq_localIndex_fiberCoord _ _ _ _ e U hz hsz hUe
      (Eventually.of_forall fun _ hx ↦ mapOrientation_reindex_complex F E _ e hx)
      O' hO', ← hsource, ← hL]
  change (O.comap hj).localIndex O (l.comp f) x = O.localIndex O G (φ (x : M))
  simpa only [HomologicalOrientation.comap_id, Function.comp_apply] using
    hindex

/-- In a holomorphic base chart and a complex-linear fibre chart, the section index at a zero
agrees with the local index of any continuous scalar map that represents its coordinate germ. -/
theorem sectionIndex_complex_eq_localIndex {s : ∀ x, E x}
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) {z : M} (hsz : s z = 0)
    {e : Trivialization F (π F E)} [MemTrivializationAtlas e] (hze : z ∈ e.baseSet)
    {φ : OpenPartialHomeomorph M ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 M)
    (hzφ : z ∈ φ.source) (L : F ≃L[ℂ] ℂ) (h : 2 * finrank ℂ F = 2)
    (g : C(ℂ, ℂ)) (hg : ∀ᶠ x in 𝓝 z, g (φ x) = L (e (TotalSpace.mk' F x (s x))).2) :
    (reindex (finCongr h) (complex F E)).sectionIndex
        (by rwa [finrank_real_eq_two_mul_finrank_complex]) (complexHomologicalOrientation M) hs z =
      (complexHomologicalOrientation ℂ).localIndex (complexHomologicalOrientation ℂ) g (φ z) := by
  obtain ⟨G, hG, hindex⟩ := exists_eventuallyEq_and_sectionIndex_complex_eq_localIndex
    hs hsz hze hφ hzφ L h hg
  exact hindex.trans ((complexHomologicalOrientation ℂ).localIndex_congr _
    finrank_real_complex hG)

end TauCeti.VectorBundleOrientation
