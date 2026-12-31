/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.Hom

/-!
# Evaluating the coordinate expression of a fibre map

Let `ϕ : V x → W y` be a continuous (semi)linear map between fibres of two vector bundles, read in
the preferred trivializations at `x₀` and `y₀` as `ContinuousLinearMap.inCoordinates`. Over the
base sets of these trivializations, the coordinate expression sends the coordinates of a fibre
vector to the coordinates of its image
(`ContinuousLinearMap.inCoordinates_apply_continuousLinearMapAt`); equivalently, `ϕ (e.symm x v)` is
the fibre vector with coordinates `inCoordinates … ϕ v`
(`ContinuousLinearMap.symm_inCoordinates_apply`). For the linear inverse
`Trivialization.symmL`, which is zero off the base set, only the target point has to lie in the
base set (`ContinuousLinearMap.symmL_inCoordinates_apply`). This is the one-variable analogue of
Mathlib's `ContinuousLinearMap.inCoordinates_apply_eq₂`, in the form used to move a fibre map past
the inverse trivialization.

For a bilinear fibre map `ϕ : V₁ x → V₂ x → G` with values in a fixed space, the coordinate
expression pairs two model vectors as `ϕ` pairs the fibre vectors with these coordinates
(`ContinuousLinearMap.inCoordinates_apply_apply`). This is `inCoordinates_apply_eq₂` for the trivial
target bundle, whose trivialization does not appear in the result. For a field of such maps it holds
near the centre of the trivializations
(`ContinuousLinearMap.inCoordinates_apply_apply_eventuallyEq`), so that regularity of the field at
a point can be tested on local sections with constant coordinates.
-/

public section

open Bundle
open scoped Topology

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

/-- Over the base set of the trivialization at `x₀`, the coordinate expression of a fibre map `ϕ`,
evaluated on the coordinates of a fibre vector `v`, gives the coordinates of `ϕ v`. The two bundles
may have different bases. No condition on `y` is needed: off the base set at `y₀` both sides are
zero. -/
theorem inCoordinates_apply_continuousLinearMapAt {x₀ x : B} {y₀ y : B'}
    (hx : x ∈ (trivializationAt F V x₀).baseSet) (ϕ : V x →SL[σ] W y) (v : V x) :
    inCoordinates F V F' W x₀ x y₀ y ϕ
        ((trivializationAt F V x₀).continuousLinearMapAt 𝕜 x v) =
      (trivializationAt F' W y₀).continuousLinearMapAt 𝕜' y (ϕ v) := by
  rw [inCoordinates, comp_apply, comp_apply, Trivialization.symmL_continuousLinearMapAt _ hx]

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

section Bilinear

variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {V₁ : B → Type*} [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [TopologicalSpace (TotalSpace F₁ V₁)]
  [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {V₂ : B → Type*} [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [TopologicalSpace (TotalSpace F₂ V₂)]
  [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Over the base sets of the trivializations at `x₀`, the coordinate expression of a bilinear fibre
map `ϕ` with values in a fixed space pairs two model vectors as `ϕ` pairs the fibre vectors with
these coordinates. -/
theorem inCoordinates_apply_apply {x₀ x : B} (hx : x ∈ (trivializationAt F₁ V₁ x₀).baseSet)
    (hx' : x ∈ (trivializationAt F₂ V₂ x₀).baseSet) (ϕ : V₁ x →L[𝕜] V₂ x →L[𝕜] G) (v : F₁)
    (w : F₂) :
    inCoordinates F₁ V₁ (F₂ →L[𝕜] G) (fun y ↦ V₂ y →L[𝕜] G) x₀ x x₀ x ϕ v w =
      ϕ ((trivializationAt F₁ V₁ x₀).symm x v) ((trivializationAt F₂ V₂ x₀).symm x w) := by
  rw [inCoordinates_apply_eq₂ (E₃ := Bundle.Trivial B G) hx hx' (by simp)]
  simp

/-- Near `x₀`, the coordinates of a field `β` of bilinear fibre maps on two fixed model vectors are
the pairing by `β` of the sections given by these vectors in the trivializations at `x₀`. -/
theorem inCoordinates_apply_apply_eventuallyEq (β : ∀ x, V₁ x →L[𝕜] V₂ x →L[𝕜] G) (x₀ : B)
    (v : F₁) (w : F₂) :
    (fun x ↦ inCoordinates F₁ V₁ (F₂ →L[𝕜] G) (fun y ↦ V₂ y →L[𝕜] G) x₀ x x₀ x (β x) v w)
      =ᶠ[𝓝 x₀] fun x ↦
        β x ((trivializationAt F₁ V₁ x₀).symm x v) ((trivializationAt F₂ V₂ x₀).symm x w) := by
  filter_upwards [(trivializationAt F₁ V₁ x₀).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt F₁ V₁ x₀),
    (trivializationAt F₂ V₂ x₀).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt F₂ V₂ x₀)] with x hx hx'
  exact inCoordinates_apply_apply hx hx' (β x) v w

end Bilinear

end ContinuousLinearMap
