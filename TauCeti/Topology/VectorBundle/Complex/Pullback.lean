/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.Structure
public import TauCeti.Topology.VectorBundle.Pullback.Hom

/-!
# Pulling back a complex structure on a vector bundle

A continuous complex structure `J` on a real vector bundle `V` over `B`
(`TauCeti.Bundle.ContinuousComplexStructure`) pulls back along a continuous map `f : X → B` to the
continuous complex structure `x ↦ J (f x)` on the pullback bundle `f *ᵖ V`
(`TauCeti.Bundle.ContinuousComplexStructure.pullback`). Its fibres are those of `J.Fiber` at the
image points, with the same multiplication by `i`. The main example is the pullback of the tangent
bundle of an almost complex manifold along a curve, the complex vector bundle on which the
linearized Cauchy–Riemann operator of a pseudoholomorphic curve acts.
-/

public section

open Bundle

namespace TauCeti.Bundle.ContinuousComplexStructure

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {K : Type*} [FunLike K X B] [ContinuousMapClass K X B]

/-- The **pullback of a continuous complex structure** `J` on `V` along a continuous map `f`: the
continuous complex structure `x ↦ J (f x)` on the pullback bundle `f *ᵖ V`. -/
def pullback (J : ContinuousComplexStructure F V) (f : K) :
    ContinuousComplexStructure F ((f : X → B) *ᵖ V) where
  toFun x := J (f x)
  comp_self x := J.comp_self (f x)
  continuous := (Bundle.Pullback.continuous_hom_section_iff f fun x ↦ J (f x)).2
    (J.continuous.comp (map_continuous f))

@[simp]
theorem pullback_apply (J : ContinuousComplexStructure F V) (f : K) (x : X) :
    J.pullback f x = J (f x) :=
  (rfl)

end TauCeti.Bundle.ContinuousComplexStructure
