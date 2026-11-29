/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.TransferInstance
public import TauCeti.Topology.FiberBundle.Shrink
public import TauCeti.Topology.VectorBundle.Transfer

/-!
# Shrinking fibre universes for topological vector bundles (`Shrink`)

Provides the `VectorBundle` instance for shrunk (`Shrink`) fibre families
(`instVectorBundleShrink`) over the `FiberBundle` instance in `TauCeti.Topology.FiberBundle.Shrink`,
together with the preferred-chart identification `continuousLinearEquivAt_shrink`.
-/

public section
open Bundle
namespace TauCeti
universe u v w w'
variable {B : Type u} (F : Type v) (E : B → Type w) [TopologicalSpace (TotalSpace F E)]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- Transport a `VectorBundle` structure to the shrunk fibre family `Shrink (E ·)`. -/
instance instVectorBundleShrink [∀ b, Small.{w'} (E b)] :
    VectorBundle 𝕜 F (fun b ↦ Shrink.{w'} (E b)) :=
  VectorBundle.ofHomeomorph_of_eq F
    (fun b ↦ Shrink.linearEquiv 𝕜 (E b))
    (fun b ↦ (Shrink.homeomorph (E b)).symm)
    (isInducing_totalSpaceInduced F (fun b ↦ (equivShrink (E b)).symm))
    (fun _ _ ↦ rfl)

/-- On the shrunk vector bundle, the preferred chart equivalence at `b` factors through
`Shrink.continuousLinearEquiv`. -/
@[simp] theorem continuousLinearEquivAt_shrink [∀ b, Small.{w'} (E b)] (b : B) :
    VectorBundle.continuousLinearEquivAt 𝕜 F (fun x ↦ Shrink.{w'} (E x)) b =
      (Shrink.continuousLinearEquiv 𝕜 (E b)).trans
        (VectorBundle.continuousLinearEquivAt 𝕜 F E b) :=
  DFunLike.ext _ _ fun v ↦
    VectorBundle.continuousLinearEquivAt_ofHomeomorph_of_eq F
      (fun b ↦ Shrink.linearEquiv 𝕜 (E b))
      (fun b ↦ (Shrink.homeomorph (E b)).symm)
      (isInducing_totalSpaceInduced F (fun b ↦ (equivShrink (E b)).symm))
      (fun _ _ ↦ rfl) b v

end TauCeti
