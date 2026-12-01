/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Transfer

/-!
# Universe lifting for fibre bundles (`ULift`)

Specializes `TauCeti.totalSpaceInduced`, `TauCeti.totalSpaceHomeomorphOfEquiv`, and
`FiberBundle.ofHomeomorph` to `ULift` on the fibres of a fibre bundle:
`instTopologicalSpaceTotalSpaceULift`, `uliftTotalSpaceHomeomorph`, and `instFiberBundleULift`.
-/

public section
open Bundle
namespace TauCeti
universe u v w w'
variable {B : Type u} (F : Type v) (E : B → Type w) [TopologicalSpace (TotalSpace F E)]

/-- Equip the total space of `fun b ↦ ULift.{w'} (E b)` with the topology induced by `ULift.down`
on fibres. -/
@[instance_reducible]
instance instTopologicalSpaceTotalSpaceULift :
    TopologicalSpace (TotalSpace F (fun b ↦ ULift.{w'} (E b))) :=
  totalSpaceInduced F (fun _ ↦ Equiv.ulift)

/-- The total space of `fun b ↦ ULift.{w'} (E b)` is homeomorphic to `TotalSpace F E` over `B`. -/
def uliftTotalSpaceHomeomorph : TotalSpace F (fun b ↦ ULift.{w'} (E b)) ≃ₜ TotalSpace F E :=
  totalSpaceHomeomorphOfEquiv F (fun _ ↦ Equiv.ulift)
    (isInducing_totalSpaceInduced F (fun _ ↦ Equiv.ulift))

@[simp] theorem uliftTotalSpaceHomeomorph_apply (p : TotalSpace F (fun b ↦ ULift.{w'} (E b))) :
    uliftTotalSpaceHomeomorph F E p = ⟨p.proj, p.snd.down⟩ :=
  totalSpaceHomeomorphOfEquiv_apply F (fun _ ↦ Equiv.ulift) _ p

@[simp] theorem uliftTotalSpaceHomeomorph_symm_apply (p : TotalSpace F E) :
    (uliftTotalSpaceHomeomorph.{u, v, w, w'} F E).symm p = ⟨p.proj, ULift.up p.snd⟩ :=
  totalSpaceHomeomorphOfEquiv_symm_apply F (fun _ ↦ Equiv.ulift) _ p

section ULiftFiberBundle
variable [TopologicalSpace B] [TopologicalSpace F] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- Transport a `FiberBundle` structure to the universe-lifted fibre family `ULift (E ·)`. -/
@[instance_reducible]
noncomputable instance instFiberBundleULift : FiberBundle F (fun b ↦ ULift.{w'} (E b)) :=
  FiberBundle.ofHomeomorph F (fun _ ↦ Homeomorph.ulift)
    (isInducing_totalSpaceInduced F (fun _ ↦ Equiv.ulift))
end ULiftFiberBundle

end TauCeti
