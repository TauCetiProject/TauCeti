/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Topology.VectorBundle.Trivialization
public import TauCeti.Topology.VectorBundle.Coordinates
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Scalar restriction and linearity upgrades of topological vector bundles

Along a normed field extension `𝕜' ⊆ 𝕜`, scalar restriction `(G →L[𝕜] G) → (G →L[𝕜'] G)` is an
isometry. Consequently, any `VectorBundle 𝕜 G W` restricts to a `VectorBundle 𝕜' G W` sharing the
exact same total-space topology and trivialization atlas (`VectorBundle.restrictScalars`), and
conversely any `VectorBundle 𝕜' G W` whose atlas trivializations are `𝕜`-linear upgrades to a
`VectorBundle 𝕜 G W` (`VectorBundle.ofLinear`). On a bundle that is both a real and a complex
vector bundle, the real scalar multiplication of every fibre is the restriction of the complex one
(`VectorBundle.moduleReal_eq_complexToReal`).

For a vector-bundle core `Z` over `𝕜'`, the restricted structure has the same fibres and atlas
(`VectorBundleCore.vectorBundleRestrictScalars`, with the opt-in fibre action
`VectorBundleCore.moduleFiberRestrictScalars`), and its atlas transitions are the scalar
restrictions of the core transitions (`VectorBundleCore.localTriv_coordChangeL_restrictScalars`).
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

/-- **The real structure of a complex vector bundle.** If `W` is both a real and a complex
topological vector bundle with model fibre `G`, the real scalar multiplication of every fibre is the
restriction of the complex one, since both are continuous and the fibres are Hausdorff. -/
theorem moduleReal_eq_complexToReal {B : Type*} [TopologicalSpace B] (G : Type*)
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] (W : B → Type*)
    [∀ x, AddCommGroup (W x)] [mW : ∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace G W)] [∀ x, TopologicalSpace (W x)] [FiberBundle G W]
    [VectorBundle ℝ G W] [VectorBundle ℂ G W] :
    mW = fun x ↦ Module.complexToReal (W x) := by
  funext x
  have := VectorBundle.isTopologicalAddGroup ℝ G W x
  have := VectorBundle.continuousSMul ℝ G W x
  have := VectorBundle.continuousSMul ℂ G W x
  have := FiberBundle.t2Space G W x
  exact Module.ext_of_isScalarTower (S := ℂ) _ _ (ContinuousSMul.isScalarTower_real ℂ (W x))
    inferInstance

end VectorBundle

namespace VectorBundleCore

variable (𝕜 : Type*) {𝕜' B F ι : Type*}
  [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜' F] [NormedSpace 𝕜 F] [IsScalarTower 𝕜 𝕜' F]
  (Z : VectorBundleCore 𝕜' B F ι)

/-- The restricted scalar action on a core fibre is the action on the model fibre. -/
abbrev moduleFiberRestrictScalars (x : B) : Module 𝕜 (Z.Fiber x) :=
  inferInstanceAs (Module 𝕜 F)

-- Leave the original core's action and bundle instance preferred over the opt-in restriction.
attribute [local instance low] moduleFiberRestrictScalars

/-- The restricted action on each core fibre is compatible with its original scalar action. -/
theorem scalarTowerFiberRestrictScalars (x : B) : IsScalarTower 𝕜 𝕜' (Z.Fiber x) :=
  inferInstanceAs (IsScalarTower 𝕜 𝕜' F)

attribute [local instance] scalarTowerFiberRestrictScalars

/-- The vector bundle obtained from a core by restricting scalars has its original fibres and
atlas. -/
theorem vectorBundleRestrictScalars : VectorBundle 𝕜 F Z.Fiber :=
  VectorBundle.restrictScalars 𝕜 𝕜' F Z.Fiber

attribute [local instance low] vectorBundleRestrictScalars

/-- On the overlap, the native atlas transition of the restricted bundle is the scalar
restriction of the original core transition. -/
theorem localTriv_coordChangeL_restrictScalars {i j : ι} {x : B}
    (hx : x ∈ (Z.localTriv i).baseSet ∩ (Z.localTriv j).baseSet) :
    ((Z.localTriv i).coordChangeL 𝕜 (Z.localTriv j) x : F →L[𝕜] F) =
      (Z.coordChange i j x).restrictScalars 𝕜 := by
  rw [← Trivialization.restrictScalars_coordChangeL 𝕜 𝕜'
    (Z.localTriv i) (Z.localTriv j) (b := x), Z.localTriv_coordChangeL hx]

end VectorBundleCore

end
