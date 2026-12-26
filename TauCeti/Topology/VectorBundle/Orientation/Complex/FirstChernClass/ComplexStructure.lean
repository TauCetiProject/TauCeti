/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.Pullback
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass

/-!
# The first Chern class of a pulled-back complex structure

Let `J` be a continuous complex structure on a real vector bundle `V` over `B`, and let
`f : X → B` be continuous. The pulled-back structure `x ↦ J (f x)` on `f *ᵖ V`
(`TauCeti.Bundle.ContinuousComplexStructure.pullback`) gives a complex vector bundle over `X`. Its
charts are not those of the pullback of the complex vector bundle `(V, J)`, but the identity of the
fibres is a complex linear isomorphism between the two, so `c₁(f^* V, f^* J) = f^* c₁(V, J)`.

## Main results

* `TauCeti.Bundle.ContinuousComplexStructure.firstChernClass_pullback_fiber`:
  `c₁(f^* V, f^* J) = f^* c₁(V, J)`.
-/

public section

open Bundle Module

namespace TauCeti.Bundle.ContinuousComplexStructure

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {K : Type*} [FunLike K X B] [ContinuousMapClass K X B]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ F = 2 * finrank ℂ G)]
  (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ F = 2 * finrank ℂ G')]

/-- **Naturality of the first Chern class for complex structures**: the first Chern class of the
bundle `f *ᵖ V` with the pulled-back structure `x ↦ J (f x)` is the pullback of the first Chern
class of `(V, J)`, for any complex model fibres `G` and `G'` of the two bundles. -/
theorem firstChernClass_pullback_fiber (J : ContinuousComplexStructure F V) (f : K) :
    firstChernClass G (J.pullback f).Fiber =
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, map_continuous f⟩) 2
        (firstChernClass G' J.Fiber) :=
  firstChernClass_eq_singularCohomologyMap_of_fiberwise (g := ⟨f, map_continuous f⟩)
    ((J.pullback f).continuous_fiberEquivOfIntertwines G J
      (fun x ↦ ContinuousLinearEquiv.refl ℝ (V (f x)))
      (fun x v ↦ congrArg (fun T : V (f x) →L[ℝ] V (f x) ↦ T v) (J.pullback_apply f x)) G'
      (Pullback.continuous_lift F V f))

end TauCeti.Bundle.ContinuousComplexStructure
