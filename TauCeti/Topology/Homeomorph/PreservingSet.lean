/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Homeomorphisms preserving a marked set

The stabilizer of a marked set acts on the marked points and restricts to
homeomorphisms of their complement.
-/

public section

open Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {P : Set X}

/-- The subgroup of ambient homeomorphisms preserving the marked set. -/
def homeomorphPreservingSet (P : Set X) : Subgroup (X ≃ₜ X) where
  carrier := {f | f '' P = P}
  one_mem' := image_id P
  mul_mem' := by
    intro f g hf hg
    have himage : (f * g) '' P = f '' (g '' P) := by
      rw [image_image]
      rfl
    have hf' : f '' P = P := hf
    have hg' : g '' P = P := hg
    exact himage.trans ((congrArg (image f) hg').trans hf')
  inv_mem' := by
    intro f hf
    have hinv : ((f⁻¹ : X ≃ₜ X) '' P) = f.symm '' P := rfl
    calc
      (f⁻¹ : X ≃ₜ X) '' P = f.symm '' P := hinv
      _ = f.symm '' (f '' P) := congrArg (image f.symm) hf.symm
      _ = _ := by rw [f.image_symm, f.preimage_image]

@[simp]
theorem mem_homeomorphPreservingSet {f : X ≃ₜ X} :
    f ∈ homeomorphPreservingSet P ↔ f '' P = P := Iff.rfl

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

/-- Restrict the marked-set stabilizer to its action on the marked set. -/
def markedSetPerm (P : Set X) : homeomorphPreservingSet P →* Equiv.Perm P where
  toFun f := (f.val.sets (preimage_eq_of_mem_homeomorphPreservingSet f).symm).toEquiv
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp]
theorem coe_markedSetPerm_apply (f : homeomorphPreservingSet P) (x : P) :
    (markedSetPerm P f x : X) = (f.val : X → X) x := by
  unfold markedSetPerm
  rfl

end TauCeti
