/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer

/-!
# Homeomorphisms preserving a marked set

The stabilizer of a marked set acts on the marked points and restricts to
homeomorphisms of their complement.
-/

public section

open Set
open scoped Pointwise

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {P : Set X}

/-- Self-homeomorphisms act on the ambient space by evaluation. -/
local instance homeomorphEvalMulAction : MulAction (X ≃ₜ X) X where
  smul f x := f x
  one_smul := Homeomorph.one_apply
  mul_smul := Homeomorph.mul_apply

/-- The subgroup of ambient homeomorphisms preserving the marked set. -/
def homeomorphPreservingSet (P : Set X) : Subgroup (X ≃ₜ X) :=
  MulAction.stabilizer (X ≃ₜ X) P

@[simp]
theorem mem_homeomorphPreservingSet {f : X ≃ₜ X} :
    f ∈ homeomorphPreservingSet P ↔ f '' P = P := by
  rw [homeomorphPreservingSet, MulAction.mem_stabilizer_iff, ← Set.image_smul]
  rfl

private theorem preimage_eq_of_mem_homeomorphPreservingSet (f : homeomorphPreservingSet P) :
    (f.val : X → X) ⁻¹' P = P := by
  calc
    _ = f.val ⁻¹' (f.val '' P) :=
      congrArg (preimage f.val) (mem_homeomorphPreservingSet.1 f.property).symm
    _ = _ := f.val.preimage_image P

/-- Restrict a homeomorphism preserving the marked set to its complement. -/
def restrictComplHomeomorph (P : Set X) :
    homeomorphPreservingSet P →* ((Pᶜ : Set X) ≃ₜ (Pᶜ : Set X)) where
  toFun f := f.val.sets (by rw [preimage_compl, preimage_eq_of_mem_homeomorphPreservingSet])
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp]
theorem coe_restrictComplHomeomorph_apply (f : homeomorphPreservingSet P) (x : (Pᶜ : Set X)) :
    ((restrictComplHomeomorph P f x : (Pᶜ : Set X)) : X) = (f.val : X → X) x := by
  unfold restrictComplHomeomorph
  rfl

private theorem homeomorphPreservingSet_eq_stabilizer (P : Set X) :
    homeomorphPreservingSet P = MulAction.stabilizer (X ≃ₜ X) P := by
  rw [homeomorphPreservingSet]

/-- Restrict the marked-set stabilizer to its action on the marked set. -/
def markedSetPerm (P : Set X) : homeomorphPreservingSet P →* Equiv.Perm P :=
  (MulAction.toPermHom (MulAction.stabilizer (X ≃ₜ X) P) P).comp
    (MulEquiv.subgroupCongr (homeomorphPreservingSet_eq_stabilizer P)).toMonoidHom

@[simp]
theorem coe_markedSetPerm_apply (f : homeomorphPreservingSet P) (x : P) :
    (markedSetPerm P f x : X) = (f.val : X → X) x := by
  rw [markedSetPerm, MonoidHom.comp_apply, MulAction.toPermHom_apply, MulAction.toPerm_apply,
    SMul.smul_stabilizer_def, MulEquiv.coe_toMonoidHom, MulEquiv.subgroupCongr_apply]
  rfl

end TauCeti
