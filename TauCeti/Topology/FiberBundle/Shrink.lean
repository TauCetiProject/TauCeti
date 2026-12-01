/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Shrink
public import TauCeti.Topology.FiberBundle.Transfer

/-!
# Shrinking fibre universes for fibre bundles (`Shrink`)

Specializes `TauCeti.totalSpaceInduced`, `TauCeti.totalSpaceHomeomorphOfEquiv`, and
`FiberBundle.ofHomeomorph` to `Shrink` on the fibres of a fibre bundle:
`instTopologicalSpaceTotalSpaceShrink`, `shrinkTotalSpaceHomeomorph`, and `instFiberBundleShrink`.
-/

public section
open Bundle
namespace TauCeti
universe u v w w'
variable {B : Type u} (F : Type v) (E : B → Type w) [TopologicalSpace (TotalSpace F E)]
  [∀ b, Small.{w'} (E b)]

/-- Equip the total space of `fun b ↦ Shrink.{w'} (E b)` with the topology induced by
`(equivShrink (E b)).symm` on fibres. -/
@[instance_reducible]
noncomputable instance instTopologicalSpaceTotalSpaceShrink :
    TopologicalSpace (TotalSpace F (fun b ↦ Shrink.{w'} (E b))) :=
  totalSpaceInduced F (fun b ↦ (equivShrink (E b)).symm)

/-- The total space of `fun b ↦ Shrink.{w'} (E b)` is homeomorphic to `TotalSpace F E` over `B`. -/
noncomputable def shrinkTotalSpaceHomeomorph :
    TotalSpace F (fun b ↦ Shrink.{w'} (E b)) ≃ₜ TotalSpace F E :=
  totalSpaceHomeomorphOfEquiv F (fun b ↦ (equivShrink (E b)).symm)
    (isInducing_totalSpaceInduced F (fun b ↦ (equivShrink (E b)).symm))

@[simp] theorem shrinkTotalSpaceHomeomorph_apply (p : TotalSpace F (fun b ↦ Shrink.{w'} (E b))) :
    shrinkTotalSpaceHomeomorph F E p = ⟨p.proj, (equivShrink (E p.proj)).symm p.snd⟩ :=
  totalSpaceHomeomorphOfEquiv_apply F (fun b ↦ (equivShrink (E b)).symm) _ p

@[simp] theorem shrinkTotalSpaceHomeomorph_symm_apply (p : TotalSpace F E) :
    (shrinkTotalSpaceHomeomorph.{u, v, w, w'} F E).symm p =
      ⟨p.proj, equivShrink (E p.proj) p.snd⟩ :=
  totalSpaceHomeomorphOfEquiv_symm_apply F (fun b ↦ (equivShrink (E b)).symm) _ p

section ShrinkFiberBundle
variable [TopologicalSpace B] [TopologicalSpace F] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- Transport a `FiberBundle` structure to the shrunk fibre family `Shrink (E ·)`. -/
@[instance_reducible]
noncomputable instance instFiberBundleShrink : FiberBundle F (fun b ↦ Shrink.{w'} (E b)) :=
  FiberBundle.ofHomeomorph F (fun b ↦ (Shrink.homeomorph (E b)).symm)
    (isInducing_totalSpaceInduced F (fun b ↦ (equivShrink (E b)).symm))
end ShrinkFiberBundle

end TauCeti
