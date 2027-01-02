/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Ring.Int.Units
public import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Algebra.GroupAction.CleanNeighbourhood

/-!
# Local lifts through free orbits

A finite group action on a Hausdorff space admits local sections of the orbit projection
through points with trivial stabilizer. For a sign action this means that the involution
moves the chosen representative.
-/

public section

open Set Topology MulAction

variable {G M X : Type*} [TopologicalSpace M]

/-- A sign orbit is free precisely when the involution moves its representative. -/
theorem TauCeti.MulAction.stabilizer_intUnits_eq_bot_iff [MulAction ℤˣ X] {x : X} :
    stabilizer ℤˣ x = ⊥ ↔ (-1 : ℤˣ) • x ≠ x := by
  constructor
  · intro h he
    have hm : (-1 : ℤˣ) ∈ stabilizer ℤˣ x := he
    rw [h, Subgroup.mem_bot] at hm
    exact (by decide : (-1 : ℤˣ) ≠ 1) hm
  · intro h
    refine bot_unique fun g hg ↦ Subgroup.mem_bot.mpr ?_
    rcases Int.units_eq_one_or g with rfl | rfl
    · rfl
    · exact (h hg).elim

variable [TopologicalSpace X] [T2Space X]

/-- A continuous map to a finite group quotient lifts locally through any chosen
representative with trivial stabilizer. -/
theorem Continuous.exists_continuousOn_lift_of_stabilizer_eq_bot [Group G] [Finite G]
    [MulAction G X] [ContinuousConstSMul G X] {v : M → orbitRel.Quotient G X}
    (hv : Continuous v) {p : M} {x : X} (hp : v p = ⟦x⟧) (hx : stabilizer G x = ⊥) :
    ∃ U ∈ 𝓝 p, ∃ f : M → X, f p = x ∧ ContinuousOn f U ∧ ∀ y ∈ U, v y = ⟦f y⟧ := by
  obtain ⟨S, -, hs⟩ := TauCeti.MulAction.exists_isGClean (G := G) x univ Filter.univ_mem
  have hi := TauCeti.MulAction.injOn_quotientMk_of_disjoint_smul (U := S) fun (g : G) hg ↦
    (hs.disjoint_smul g fun he ↦ hg (Subgroup.mem_bot.mp (hx ▸
      (show g ∈ stabilizer G x from he)))).symm
  let e := hs.isOpen.quotientMkOn hi
  have ht : v p ∈ e.target := by
    rw [hp, IsOpen.quotientMkOn_target]
    exact mem_image_of_mem _ hs.mem
  refine ⟨v ⁻¹' e.target, (e.open_target.preimage hv).mem_nhds ht, e.symm ∘ v,
    ?_, e.continuousOn_invFun.comp hv.continuousOn (mapsTo_preimage _ _), ?_⟩
  · rw [Function.comp_apply, hp]
    exact hs.isOpen.quotientMkOn_symm_apply_mk hi hs.mem
  · intro y hy
    simpa only [e, IsOpen.coe_quotientMkOn, Function.comp_apply] using (e.right_inv hy).symm

/-- A continuous map into a sign quotient lifts locally through either representative
of a two-element orbit. -/
theorem Continuous.exists_continuousOn_lift_of_neg_one_smul_ne
    [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X]
    {v : M → orbitRel.Quotient ℤˣ X} (hv : Continuous v) {p : M} {x : X}
    (hp : v p = ⟦x⟧) (hx : (-1 : ℤˣ) • x ≠ x) :
    ∃ U ∈ 𝓝 p, ∃ f : M → X, f p = x ∧ ContinuousOn f U ∧ ∀ y ∈ U, v y = ⟦f y⟧ :=
  hv.exists_continuousOn_lift_of_stabilizer_eq_bot hp
    (TauCeti.MulAction.stabilizer_intUnits_eq_bot_iff.mpr hx)
