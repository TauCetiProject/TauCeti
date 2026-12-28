/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Basic

/-!
# Evaluating the coordinate expression of a fibre map

Let `ϕ : V x → W y` be a continuous (semi)linear map between fibres of two vector bundles, read in
the preferred trivializations at `x₀` and `y₀` as `ContinuousLinearMap.inCoordinates`. Over the
base sets of these trivializations, the coordinate expression sends the coordinates of a fibre
vector to the coordinates of its image: `ϕ (e.symm x v)` is the fibre vector with coordinates
`inCoordinates … ϕ v` (`ContinuousLinearMap.symm_inCoordinates_apply`). For the linear inverse
`Trivialization.symmL`, which is zero off the base set, only the target point has to lie in the
base set (`ContinuousLinearMap.symmL_inCoordinates_apply`). This is the one-variable analogue of
Mathlib's `ContinuousLinearMap.inCoordinates_apply_eq₂`, in the form used to move a fibre map past
the inverse trivialization.
-/

public section

open Bundle

namespace ContinuousLinearMap

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  {σ : 𝕜 →+* 𝕜'} {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜' F']
  {V : B → Type*} [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {W : B' → Type*} [∀ x, AddCommMonoid (W x)] [∀ x, Module 𝕜' (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace F' W)]
  [FiberBundle F' W] [VectorBundle 𝕜' F' W]

/-- Over the base set of the trivialization at `y₀`, the coordinate expression of `ϕ` followed by
the inverse trivialization at `y₀` is `ϕ` after the inverse trivialization at `x₀`. No condition on
`x` is needed: off the base set at `x₀` both sides are zero. -/
theorem symmL_inCoordinates_apply {x₀ x : B} {y₀ y : B'}
    (hy : y ∈ (trivializationAt F' W y₀).baseSet) (ϕ : V x →SL[σ] W y) (v : F) :
    (trivializationAt F' W y₀).symmL 𝕜' y (inCoordinates F V F' W x₀ x y₀ y ϕ v) =
      ϕ ((trivializationAt F V x₀).symmL 𝕜 x v) := by
  simp only [inCoordinates, comp_apply]
  exact (trivializationAt F' W y₀).symmL_continuousLinearMapAt hy _

/-- Over the base sets of the trivializations at `x₀` and `y₀`, the fibre vector whose coordinates
are the coordinate expression of `ϕ` applied to `v` is the image under `ϕ` of the fibre vector
with coordinates `v`. -/
theorem symm_inCoordinates_apply {x₀ x : B} {y₀ y : B'}
    (hx : x ∈ (trivializationAt F V x₀).baseSet) (hy : y ∈ (trivializationAt F' W y₀).baseSet)
    (ϕ : V x →SL[σ] W y) (v : F) :
    (trivializationAt F' W y₀).symm y (inCoordinates F V F' W x₀ x y₀ y ϕ v) =
      ϕ ((trivializationAt F V x₀).symm x v) := by
  rw [← (trivializationAt F' W y₀).symmL_apply (R := 𝕜') hy,
    ← (trivializationAt F V x₀).symmL_apply (R := 𝕜) hx, symmL_inCoordinates_apply hy]

end ContinuousLinearMap
