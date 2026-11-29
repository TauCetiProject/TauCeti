/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.ULift
public import TauCeti.Topology.VectorBundle.Transfer

/-!
# Universe lifting for topological vector bundles (`ULift`)

Provides the `VectorBundle` instance for universe-lifted (`ULift`) fibre families
(`instVectorBundleULift`) over the `FiberBundle` instance in `TauCeti.Topology.FiberBundle.ULift`,
together with the preferred-chart identification `continuousLinearEquivAt_ulift`.
-/

public section
open Bundle
namespace TauCeti
universe u v w w'
variable {B : Type u} (F : Type v) (E : B → Type w) [TopologicalSpace (TotalSpace F E)]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- Transport a `VectorBundle` structure to the universe-lifted fibre family `ULift (E ·)`. -/
instance instVectorBundleULift : VectorBundle 𝕜 F (fun b ↦ ULift.{w'} (E b)) :=
  VectorBundle.ofHomeomorph_of_eq F
    (fun b ↦ (ULift.moduleEquiv : ULift.{w'} (E b) ≃ₗ[𝕜] E b))
    (fun _ ↦ Homeomorph.ulift)
    (isInducing_totalSpaceInduced F (fun _ ↦ Equiv.ulift))
    (fun _ _ ↦ rfl)

/-- On the universe-lifted vector bundle, the preferred chart equivalence at `b` factors through
`ContinuousLinearEquiv.ulift`. -/
@[simp] theorem continuousLinearEquivAt_ulift (b : B) :
    VectorBundle.continuousLinearEquivAt 𝕜 F (fun x ↦ ULift.{w'} (E x)) b =
      (ContinuousLinearEquiv.ulift : ULift.{w'} (E b) ≃L[𝕜] E b).trans
        (VectorBundle.continuousLinearEquivAt 𝕜 F E b) :=
  DFunLike.ext _ _ fun v ↦
    VectorBundle.continuousLinearEquivAt_ofHomeomorph_of_eq F
      (fun b ↦ (ULift.moduleEquiv : ULift.{w'} (E b) ≃ₗ[𝕜] E b))
      (fun _ ↦ Homeomorph.ulift)
      (isInducing_totalSpaceInduced F (fun _ ↦ Equiv.ulift))
      (fun _ _ ↦ rfl) b v

end TauCeti
