/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.Topology.VectorBundle.FiniteRank.Pullback

import TauCeti.Topology.VectorBundle.Extension

/-!
# Extending morphisms of constant-rank bundles from a closed subspace

Let `i : Y → X` be a closed embedding into a paracompact normal space, and let `A` and `D` be real
or complex bundles of constant rank over `X`. A morphism `i* A ⟶ i* D` is a section over `i(Y)` of
the bundle of homomorphisms from `A` to `D`, so it extends to a morphism `A ⟶ D` by the extension
theorem for sections (`TauCeti.exists_continuous_section_extension`). In other words, pullback along
`i` is full (`TauCeti.FiniteRankBundleCore.full_pullbackFunctor_of_isClosedEmbedding`).

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter I, §1.4.
-/

public section

open Bundle CategoryTheory Topology

namespace TauCeti

universe u v

/-- Pullback of real or complex bundles of constant rank along a closed embedding `i : Y → X` into a
paracompact normal space is full: a morphism `i* A ⟶ i* D` is a section over `i(Y)` of the bundle of
homomorphisms from `A` to `D`, and extends to a section over `X`. -/
theorem FiniteRankBundleCore.full_pullbackFunctor_of_isClosedEmbedding {𝕜 : Type v} [RCLike 𝕜]
    {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [NormalSpace X] {Y : Type*}
    [TopologicalSpace Y] {i : C(Y, X)} (hi : IsClosedEmbedding i) :
    (pullbackFunctor (𝕜 := 𝕜) i).Full where
  map_surjective {A D} c := by
    let σ : X → (Fin A.rank → 𝕜) →L[𝕜] (Fin D.rank → 𝕜) := Function.extend i c.fiberMap 0
    have hσi (y : Y) : σ (i y) = c.fiberMap y := hi.injective.extend_apply _ _ y
    have hσ : ContinuousOn (fun x ↦ TotalSpace.mk' ((Fin A.rank → 𝕜) →L[𝕜] (Fin D.rank → 𝕜))
        (E := fun x ↦ A.core.Fiber x →L[𝕜] D.core.Fiber x) x (σ x)) (Set.range i) := by
      rintro _ ⟨y, rfl⟩
      refine (continuousWithinAt_hom_bundle _ _).2 ⟨continuousWithinAt_id, ?_⟩
      -- In the charts centred at `i y`, the section is read by the chart expression of `c`.
      have hU := (((A.pullback i).core.isOpen_baseSet y).inter
        ((D.pullback i).core.isOpen_baseSet y)).mem_nhds
          ⟨(A.pullback i).mem_baseSet_self y, (D.pullback i).mem_baseSet_self y⟩
      have hc := (VectorBundleCore.continuousOn_inChartCoordinates (i := y) (j := y)
        (VectorBundleCore.CoordinateHom.continuous_fiberMap c).continuousOn).continuousAt hU
      rw [ContinuousWithinAt, ← hi.isInducing.map_nhds_eq, Filter.tendsto_map'_iff]
      refine hc.congr ?_
      filter_upwards [hU] with z hz
      have hA : i z ∈ A.core.baseSet (A.core.indexAt (i y)) := by
        rw [A.indexAt_eq]
        exact mem_baseSet_pullback.1 hz.1
      have hD : i z ∈ D.core.baseSet (D.core.indexAt (i y)) := by
        rw [D.indexAt_eq]
        exact mem_baseSet_pullback.1 hz.2
      rw [inChartCoordinates_pullback, VectorBundleCore.inChartCoordinates_def, ← hσi]
      refine Eq.trans ?_ (A.core.inCoordinates_eq D.core (σ (i z)) hA hD).symm
      rw [A.indexAt_eq (i y), D.indexAt_eq (i y)]
    obtain ⟨τ, hτ, hτσ⟩ := exists_continuous_section_extension 𝕜 hi.isClosed_range hσ
    refine ⟨.ofContinuous τ hτ, hom_ext fun y ↦ ?_⟩
    exact (fiberMap_pullbackMap _ i y).trans <|
      (congrFun (VectorBundleCore.CoordinateHom.fiberMap_ofContinuous τ hτ) (i y)).trans <|
        (hτσ _ ⟨y, rfl⟩).trans (hσi y)

end TauCeti
