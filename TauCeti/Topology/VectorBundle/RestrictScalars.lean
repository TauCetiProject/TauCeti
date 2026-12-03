/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Scalar restriction and linearity upgrades of topological vector bundles

Along a normed field extension `𝕜' ⊆ 𝕜`, scalar restriction `(G →L[𝕜] G) → (G →L[𝕜'] G)` is an
isometry. Consequently, any `VectorBundle 𝕜 G W` restricts to a `VectorBundle 𝕜' G W` sharing the
exact same total-space topology and trivialization atlas (`VectorBundle.restrictScalars`), and
conversely any `VectorBundle 𝕜' G W` whose atlas trivializations are `𝕜`-linear upgrades to a
`VectorBundle 𝕜 G W` (`VectorBundle.ofLinear`).

The inverse fibre map of a trivialization over `𝕜'` is the scalar restriction of the one over `𝕜`
(`Bundle.Trivialization.restrictScalars_symmL`), hence it is `𝕜`-linear
(`Bundle.Trivialization.symmL_smul_of_tower`).
-/

public section

noncomputable section

open Bundle FiberBundle

namespace VectorBundle

variable {B : Type*} [TopologicalSpace B] (𝕜' 𝕜 : Type*)
  [NontriviallyNormedField 𝕜'] [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜' 𝕜]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace 𝕜' G] [NormedSpace 𝕜 G] [IsScalarTower 𝕜' 𝕜 G]
  (W : B → Type*) [∀ x, AddCommMonoid (W x)] [∀ x, Module 𝕜' (W x)] [∀ x, Module 𝕜 (W x)]
  [TopologicalSpace (TotalSpace G W)] [∀ x, TopologicalSpace (W x)] [FiberBundle G W]

/-- Restrict a `VectorBundle 𝕜 G W` to a `VectorBundle 𝕜' G W` along a normed field extension
`𝕜' ⊆ 𝕜`, keeping the exact same total-space topology and trivialization atlas. -/
theorem restrictScalars [∀ x, IsScalarTower 𝕜' 𝕜 (W x)] [VectorBundle 𝕜 G W] :
    VectorBundle 𝕜' G W where
  trivialization_linear' e _ := Trivialization.isLinear_restrictScalars 𝕜' 𝕜 e
  continuousOn_coordChange' e e' _ _ := by
    let : e.IsLinear 𝕜' := Trivialization.isLinear_restrictScalars 𝕜' 𝕜 e
    let : e'.IsLinear 𝕜' := Trivialization.isLinear_restrictScalars 𝕜' 𝕜 e'
    refine ((ContinuousLinearMap.restrictScalarsIsometry 𝕜 G G 𝕜' ℤ).isometry.continuous
      |>.comp_continuousOn (continuousOn_coordChange 𝕜 e e')).congr fun b _ ↦
      (Trivialization.restrictScalars_coordChangeL 𝕜' 𝕜 e e').symm

/-- Upgrade a `VectorBundle 𝕜' G W` to `VectorBundle 𝕜 G W` along a normed field extension
`𝕜' ⊆ 𝕜` once every trivialization in the atlas is `𝕜`-linear. -/
theorem ofLinear [VectorBundle 𝕜' G W]
    (hlin : ∀ e : Trivialization G (π G W), MemTrivializationAtlas e → e.IsLinear 𝕜) :
    VectorBundle 𝕜 G W where
  trivialization_linear' e he := hlin e he
  continuousOn_coordChange' e e' he he' := by
    let : e.IsLinear 𝕜 := hlin e he
    let : e'.IsLinear 𝕜 := hlin e' he'
    rw [(ContinuousLinearMap.restrictScalarsIsometry 𝕜 G G 𝕜' ℤ
      ).isometry.isUniformEmbedding.isInducing.continuousOn_iff]
    exact (continuousOn_coordChange 𝕜' e e').congr fun b _ ↦
      Trivialization.restrictScalars_coordChangeL 𝕜' 𝕜 e e'

end VectorBundle

namespace Bundle.Trivialization

variable {B : Type*} [TopologicalSpace B] (𝕜' 𝕜 : Type*)
  [NontriviallyNormedField 𝕜'] [NontriviallyNormedField 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜' F] [NormedSpace 𝕜 F]
  {V : B → Type*} [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜' (V x)] [∀ x, Module 𝕜 (V x)]
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  (e : Trivialization F (π F V)) [e.IsLinear 𝕜'] [e.IsLinear 𝕜]
  (x : B) [LinearMap.CompatibleSMul F (V x) 𝕜' 𝕜]

/-- The inverse fibre map over the smaller field is the restriction of the inverse fibre map
over the larger field, including its value off the base set. -/
@[simp]
theorem restrictScalars_symmL :
    (e.symmL 𝕜 x).restrictScalars 𝕜' = e.symmL 𝕜' x := by
  ext v
  rw [ContinuousLinearMap.coe_restrictScalars']
  by_cases hx : x ∈ e.baseSet
  · rw [e.symmL_apply hx, e.symmL_apply hx]
  · rw [e.symmL_apply_of_notMem hx, e.symmL_apply_of_notMem hx]

/-- The inverse fibre map over the smaller field is still linear over the larger field. -/
theorem symmL_smul_of_tower (a : 𝕜) (v : F) :
    e.symmL 𝕜' x (a • v) = a • e.symmL 𝕜' x v := by
  simp only [← e.restrictScalars_symmL 𝕜' 𝕜 x, ContinuousLinearMap.coe_restrictScalars', map_smul]

end Bundle.Trivialization

end
