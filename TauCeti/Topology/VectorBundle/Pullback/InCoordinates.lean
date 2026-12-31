/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Pullback

/-!
# Hom coordinates when one of the two bundles is a pullback

The hom coordinates `ContinuousLinearMap.inCoordinates` of a map from a fibre of a pullback
`f *ᵖ V` to a fibre of `W` are its coordinates as a map from a fibre of `V`
(`ContinuousLinearMap.inCoordinates_pullback_left`), and those of a map from a fibre of `V` to a
fibre of a pullback `g *ᵖ W` are its coordinates as a map to a fibre of `W`
(`ContinuousLinearMap.inCoordinates_pullback_right`), at the image points in both cases. Here the
bundle which is not pulled back may live over a different base. These are the one-sided versions of
`ContinuousLinearMap.inCoordinates_pullback`, where both bundles are pullbacks to the same base.
-/

public section

open Bundle

namespace ContinuousLinearMap

variable {𝕜 B C X F G K L : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace X]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {V : B → Type*} {W : C → Type*}
  [∀ b, AddCommGroup (V b)] [∀ b, Module 𝕜 (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ c, AddCommGroup (W c)] [∀ c, Module 𝕜 (W c)] [∀ c, TopologicalSpace (W c)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle 𝕜 G W]
  [FunLike K X B] [ContinuousMapClass K X B]
  [FunLike L X C] [ContinuousMapClass L X C]

/-- The hom-bundle coordinates of a map from a fibre of a pullback `f *ᵖ V` to a fibre of a bundle
`W` are the original coordinates at the image point in the source. No point needs to lie in a base
set. -/
theorem inCoordinates_pullback_left (f : K) (x₀ x : X) (y₀ y : C) (A : V (f x) →L[𝕜] W y) :
    inCoordinates F ((f : X → B) *ᵖ V) G W x₀ x y₀ y A =
      inCoordinates F V G W (f x₀) (f x) y₀ y A := by
  ext v
  simp only [inCoordinates, trivializationAt, FiberBundle.pullback_trivializationAt', comp_apply]
  -- `A` is applied at the pullback fibre `(f *ᵖ V) x`, which is `V (f x)` only after unfolding, so
  -- the inverse charts are compared as a term.
  exact congrArg (fun w ↦ (trivializationAt G W y₀).continuousLinearMapAt 𝕜 y (A w))
    (Trivialization.pullback_symmL_apply _ f x v)

/-- The hom-bundle coordinates of a map from a fibre of a bundle `V` to a fibre of a pullback
`g *ᵖ W` are the original coordinates at the image point in the target. No point needs to lie in a
base set. -/
theorem inCoordinates_pullback_right (g : L) (b₀ b : B) (y₀ y : X) (A : V b →L[𝕜] W (g y)) :
    inCoordinates F V G ((g : X → C) *ᵖ W) b₀ b y₀ y A =
      inCoordinates F V G W b₀ b (g y₀) (g y) A := by
  -- `A` is composed at the pullback fibre `(g *ᵖ W) y`, which is `W (g y)` only after unfolding, so
  -- the charts are compared as a term.
  exact congrArg (fun e : W (g y) →L[𝕜] G ↦ e ∘L A ∘L (trivializationAt F V b₀).symmL 𝕜 b)
    (Trivialization.continuousLinearMapAt_pullback (trivializationAt G W (g y₀)) g y)

end ContinuousLinearMap
