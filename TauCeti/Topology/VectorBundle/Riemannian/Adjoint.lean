/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Topology.VectorBundle.BundleMap
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import TauCeti.Topology.VectorBundle.BundleMap.Hom
import TauCeti.Topology.VectorBundle.GramSchmidt
import TauCeti.Topology.VectorBundle.Section.Basic

/-!
# Adjoints of bundle maps

Let `E` and `E'` be vector bundles over the same base whose fibres are inner product spaces with a
continuous norm (`TauCeti.ContinuousFiberNorm`), for instance Hermitian vector bundles, and let
`A x : E x →L[𝕜] E' x` be a bundle map. The fibrewise adjoints `(A x)† : E' x →L[𝕜] E x` form a
bundle map in the other direction, and this file shows that it is continuous in charts when `A` is
and `E` has finite rank. In a continuous local orthonormal frame `d` of `E`, the coefficients of
`(A x)† w` are the inner products `⟪A x (d x i), w⟫`, which depend continuously on `x` since the
fibre norm of `E'` is continuous (`Continuous.inner_bundle_of_continuousFiberNorm`).

## Main results

* `TauCeti.IsContinuousBundleMap.adjoint`: the adjoint of a bundle map continuous in charts, out of
  a bundle of finite rank, is continuous in charts.
-/

public section

open Bundle Set
open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 M F F' : Type*} [RCLike 𝕜] [TopologicalSpace M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : M → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)] [∀ x, CompleteSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {E' : M → Type*} [TopologicalSpace (TotalSpace F' E')]
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace 𝕜 (E' x)] [∀ x, CompleteSpace (E' x)]
  [FiberBundle F' E'] [VectorBundle 𝕜 F' E'] [ContinuousFiberNorm F' E']

/-- **The adjoint of a bundle map.** Let `A x : E x →L[𝕜] E' x` be a bundle map between vector
bundles over the same base whose fibres are complete inner product spaces with a continuous norm. If
`E` has finite rank and `A` is continuous in charts, so are the fibrewise adjoints
`(A x)† : E' x →L[𝕜] E x`. -/
theorem IsContinuousBundleMap.adjoint [FiniteDimensional 𝕜 F] {A : ∀ x, E x →L[𝕜] E' x}
    (hA : IsContinuousBundleMap 𝕜 F F' id A) :
    IsContinuousBundleMap 𝕜 F' F id fun x ↦ ContinuousLinearMap.adjoint (A x) := by
  -- In the charts `e` of `E'` and `e'` of `E`, the chart expression applied to `u` is
  -- `x ↦ e' ((A x)† (e.symm x u))`. Expand it in the orthonormal frame `d` of `E` over the chart.
  refine isContinuousBundleMap_iff.2 fun e _ e' _ u ↦ continuousOn_iff_continuous_domRestrict.2 ?_
  let d := e'.orthonormalBasis (Module.finBasis 𝕜 F)
  let ι : ↥(id ⁻¹' e.baseSet ∩ e'.baseSet) → e'.baseSet := fun x ↦ ⟨x, x.property.2⟩
  have hι : Continuous ι := continuous_subtypeVal.subtype_mk _
  have hd (i) : Continuous fun x ↦ TotalSpace.mk' F (ι x : M) (d (ι x) i) :=
    (e'.continuous_orthonormalBasis (Module.finBasis 𝕜 F) i).comp hι
  have hu : Continuous fun x : ↥(id ⁻¹' e.baseSet ∩ e'.baseSet) ↦
      TotalSpace.mk' F' (x : M) (e.symmL 𝕜 x u) :=
    ((e.continuousOn_mk_symmL u).mono inter_subset_left).comp_continuous
      continuous_subtypeVal fun x ↦ x.property
  have hAd (i) : Continuous fun x ↦ TotalSpace.mk' F' (ι x : M) (A (ι x) (d (ι x) i)) :=
    (isContinuousBundleMap_id_iff_continuous.1 hA).comp (hd i)
  have hdc (i) : Continuous fun x ↦ e'.continuousLinearMapAt 𝕜 (ι x : M) (d (ι x) i) :=
    (e'.continuousOn_toFun.comp_continuous (hd i) fun x ↦ e'.mem_source.2 (ι x).property).snd.congr
      fun x ↦ (e'.continuousLinearMapAt_apply_of_mem 𝕜 (ι x).property _).symm
  refine (continuous_finsetSum Finset.univ fun i _ ↦
    ((hAd i).inner_bundle_of_continuousFiberNorm (𝕜 := 𝕜) hu).smul (hdc i)).congr fun x ↦ ?_
  rw [domRestrict_apply, ← (d (ι x)).sum_repr' (ContinuousLinearMap.adjoint (A x) _)]
  simp [ContinuousLinearMap.adjoint_inner_right, ι]

end TauCeti
