/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Homeomorphisms preserving a marked set

The stabilizer of a marked set acts on the marked points and restricts to
homeomorphisms of their complement.

## Main declarations

* `TauCeti.homeomorphPreservingSet`: the subgroup of homeomorphisms preserving a marked set.
* `TauCeti.restrictComplHomeomorph`: the restriction to the complement of the marked set.
* `TauCeti.markedSetPerm`: the induced permutation of the marked set.
* `Homeomorph.restrictComplFixedPoints`: the restriction of a homeomorphism to the complement of its
  own fixed locus.

## Main results

* `TauCeti.mem_homeomorphPreservingSet_of_apply_eq`, `TauCeti.markedSetPerm_eq_of_apply_eq`: a
  homeomorphism acting on the marked set as a permutation `σ` of it preserves the marked set and
  induces `σ`.
-/

public section

open Set
open scoped Pointwise

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {P : Set X}

/-- The subgroup of ambient homeomorphisms preserving the marked set. -/
abbrev homeomorphPreservingSet (P : Set X) : Subgroup (X ≃ₜ X) :=
  MulAction.stabilizer (X ≃ₜ X) P

/-- A self-homeomorphism acts on a set by taking its image. -/
@[simp]
theorem _root_.Homeomorph.smul_set_eq_image (f : X ≃ₜ X) (s : Set X) :
    f • s = f '' s := by
  simp only [← Set.image_smul, Homeomorph.smul_def]

/-- Membership in the marked-set stabilizer means sending the marked set onto itself. -/
theorem mem_homeomorphPreservingSet {f : X ≃ₜ X} :
    f ∈ homeomorphPreservingSet P ↔ f '' P = P := by
  simp only [homeomorphPreservingSet, MulAction.mem_stabilizer_iff, Homeomorph.smul_set_eq_image]

/-- A homeomorphism preserving the marked set pulls it back to itself. -/
theorem preimage_eq_of_mem_homeomorphPreservingSet (f : homeomorphPreservingSet P) :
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

/-- Homeomorphisms preserving the marks and fixing a specified subset of the complement. -/
def markedHomeomorphFixingSubgroup (P : Set X) (C : Set (Pᶜ : Set X)) :
    Subgroup (homeomorphPreservingSet P) :=
  (fixingSubgroup ((Pᶜ : Set X) ≃ₜ (Pᶜ : Set X)) C).comap (restrictComplHomeomorph P)

/-- Fixing a subset of the complement is equivalent to fixing its image in the ambient space. -/
theorem mem_markedHomeomorphFixingSubgroup_iff {C : Set (Pᶜ : Set X)}
    {f : homeomorphPreservingSet P} :
    f ∈ markedHomeomorphFixingSubgroup P C ↔ EqOn f.val id (Subtype.val '' C) := by
  rw [markedHomeomorphFixingSubgroup, Subgroup.mem_comap, mem_fixingSubgroup_iff]
  constructor
  · rintro hf _ ⟨x, hx, rfl⟩
    simpa only [Homeomorph.smul_def, coe_restrictComplHomeomorph_apply, id_eq] using
      congrArg Subtype.val (hf x hx)
  · intro hf x hx
    apply Subtype.ext
    rw [Homeomorph.smul_def, coe_restrictComplHomeomorph_apply]
    exact hf (mem_image_of_mem _ hx)

/-- Restrict a marked homeomorphism fixing the specified subset to the punctured space. -/
def restrictComplHomeomorphFixing (P : Set X) (C : Set (Pᶜ : Set X)) :
    markedHomeomorphFixingSubgroup P C →*
      fixingSubgroup ((Pᶜ : Set X) ≃ₜ (Pᶜ : Set X)) C :=
  (restrictComplHomeomorph P).subgroupComap _

/-- Restriction relative to a fixed subset acts by the usual puncture restriction. -/
@[simp]
theorem restrictComplHomeomorphFixing_val {C : Set (Pᶜ : Set X)}
    (f : markedHomeomorphFixingSubgroup P C) :
    (restrictComplHomeomorphFixing P C f).val = restrictComplHomeomorph P f.val :=
  (rfl)

/-- Bijective puncture restriction stays bijective when both groups fix the same subset. -/
theorem restrictComplHomeomorphFixing_bijective (C : Set (Pᶜ : Set X))
    (h : Function.Bijective (restrictComplHomeomorph P)) :
    Function.Bijective (restrictComplHomeomorphFixing P C) :=
  ⟨MonoidHom.subgroupComap_injective _ _ h.injective,
    MonoidHom.subgroupComap_surjective _ _ h.surjective⟩

/-- Restrict the marked-set stabilizer to its action on the marked set. -/
def markedSetPerm (P : Set X) : homeomorphPreservingSet P →* Equiv.Perm P :=
  MulAction.toPermHom (MulAction.stabilizer (X ≃ₜ X) P) P

@[simp]
theorem coe_markedSetPerm_apply (f : homeomorphPreservingSet P) (x : P) :
    (markedSetPerm P f x : X) = (f.val : X → X) x := by
  simp only [markedSetPerm, MulAction.toPermHom_apply, MulAction.toPerm_apply,
    SMul.smul_stabilizer_def, Homeomorph.smul_def]

/-- A homeomorphism acting on the marked set as a permutation `σ` of it preserves the marked
set. -/
theorem mem_homeomorphPreservingSet_of_apply_eq {f : X ≃ₜ X} {σ : Equiv.Perm P}
    (hf : ∀ p : P, f p = σ p) : f ∈ homeomorphPreservingSet P := by
  rw [mem_homeomorphPreservingSet]
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [hf ⟨p, hp⟩]
    exact (σ ⟨p, hp⟩).property
  · intro hx
    refine ⟨σ.symm ⟨x, hx⟩, (σ.symm ⟨x, hx⟩).property, ?_⟩
    rw [hf, Equiv.apply_symm_apply]

/-- A marked homeomorphism acting on the marked set as a permutation `σ` of it induces `σ`. -/
theorem markedSetPerm_eq_of_apply_eq {f : homeomorphPreservingSet P} {σ : Equiv.Perm P}
    (hf : ∀ p : P, f.val p = σ p) : markedSetPerm P f = σ := by
  ext p
  rw [coe_markedSetPerm_apply, hf]

/-- A marked homeomorphism induces the identity permutation exactly when it fixes each mark. -/
@[simp]
theorem markedSetPerm_eq_one_iff (f : homeomorphPreservingSet P) :
    markedSetPerm P f = 1 ↔ ∀ x ∈ P, f.val x = x := by
  simp only [Equiv.ext_iff, Equiv.Perm.one_apply, ← Subtype.coe_inj, coe_markedSetPerm_apply,
    Subtype.forall]

end TauCeti

namespace Homeomorph

open Function TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- The restriction of a self-homeomorphism to the complement of its fixed locus. -/
def restrictComplFixedPoints (f : X ≃ₜ X) :
    ((fixedPoints f)ᶜ : Set X) ≃ₜ ((fixedPoints f)ᶜ : Set X) :=
  restrictComplHomeomorph (fixedPoints f)
    ⟨f, mem_homeomorphPreservingSet_of_apply_eq (σ := 1) fun x ↦ by
      rw [Equiv.Perm.one_apply, mem_fixedPoints_iff.1 x.property]⟩

@[simp]
theorem coe_restrictComplFixedPoints_apply (f : X ≃ₜ X) (x : ((fixedPoints f)ᶜ : Set X)) :
    (f.restrictComplFixedPoints x : X) = f x := by
  rw [restrictComplFixedPoints, coe_restrictComplHomeomorph_apply]

@[simp]
theorem coe_restrictComplFixedPoints_symm_apply (f : X ≃ₜ X) (x : ((fixedPoints f)ᶜ : Set X)) :
    (f.restrictComplFixedPoints.symm x : X) = f.symm x := by
  rw [eq_comm, symm_apply_eq, ← coe_restrictComplFixedPoints_apply, apply_symm_apply]

@[simp]
theorem coe_restrictComplFixedPoints_iterate_apply (f : X ≃ₜ X) (n : ℕ)
    (x : ((fixedPoints f)ᶜ : Set X)) :
    (f.restrictComplFixedPoints^[n] x : X) = f^[n] x :=
  Semiconj.iterate_right (f := Subtype.val) (coe_restrictComplFixedPoints_apply f) n x

@[simp]
theorem coe_restrictComplFixedPoints_zpow_apply (f : X ≃ₜ X) (n : ℤ)
    (x : ((fixedPoints f)ᶜ : Set X)) :
    ((f.restrictComplFixedPoints ^ n) x : X) = (f ^ n) x := by
  rw [restrictComplFixedPoints, ← map_zpow, coe_restrictComplHomeomorph_apply,
    SubgroupClass.coe_zpow]

end Homeomorph
