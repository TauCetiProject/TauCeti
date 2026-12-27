/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Pullback

/-!
# Hom coordinates between pullback bundles at independent base points

For continuous maps `f : X → B` and `g : X → C` and vector bundles `V` over `B` and `W` over `C`,
a continuous linear map `A : V (f x) →L W (g y)` between fibres of the pullbacks `f *ᵖ V` and
`g *ᵖ W` has the same coordinates in the preferred trivializations of the pullbacks at `x₀` and
`y₀` as in those of `V` and `W` at `f x₀` and `g y₀`
(`ContinuousLinearMap.inCoordinates_pullback`). No point needs to lie in a base set: off the base
sets both sides vanish, since the pulled-back trivializations are the original ones at the image
points, extended by zero in the same way.

The source and target base points are independent, as for a family of linear maps from the fibre
over the source of an arrow to the fibre over its target, which is how the action of a groupoid on
a pullback bundle is read in coordinates.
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

/-- The hom-bundle coordinates between two pullbacks `f *ᵖ V` and `g *ᵖ W`, at independent source
and target base points, are the original coordinates at the image points. -/
@[simp]
theorem inCoordinates_pullback (f : K) (g : L) (x₀ x y₀ y : X) (A : V (f x) →L[𝕜] W (g y)) :
    inCoordinates F ((f : X → B) *ᵖ V) G ((g : X → C) *ᵖ W) x₀ x y₀ y A =
      inCoordinates F V G W (f x₀) (f x) (g y₀) (g y) A := by
  ext v
  -- The preferred trivialization of a pullback is the pulled-back trivialization at the image
  -- point, whose linear charts are the original ones there.
  simp only [inCoordinates, trivializationAt, FiberBundle.pullback_trivializationAt',
    Trivialization.continuousLinearMapAt_pullback, comp_apply]
  -- The composite on the left is applied at the pullback fibre `(f *ᵖ V) x`, which is `V (f x)`
  -- only after unfolding, so `comp_apply` does not fire there; the inverse charts are compared
  -- as a term instead.
  exact congrArg (fun w ↦ (trivializationAt G W (g y₀)).continuousLinearMapAt 𝕜 (g y) (A w))
    (Trivialization.pullback_symmL_apply _ f x v)

end ContinuousLinearMap
