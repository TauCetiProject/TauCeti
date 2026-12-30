/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Connected
public import Mathlib.Topology.Baire.Lemmas

/-!
# Subgroup inclusion from inclusion of orbits

Suppose the stabilizer of a point is countable. If its orbit under a connected
Baire subgroup lies in the orbit under a closed subgroup, the connected subgroup
lies in the closed one. This lets us compare subgroups using a single orbit.

A countable stabilizer gives a countable closed cover. The Baire property supplies
a set with interior. Connectedness then gives the inclusion.
-/

public section

open Set Topology

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K : Subgroup G}

/-- Suppose the stabilizer of `x` is countable, `H` is a connected Baire subgroup and
`K` is a closed subgroup. If the `H`-orbit of `x` is a subset of its `K`-orbit, then `H ≤ K`. -/
theorem le_of_orbit_subset (H : Subgroup G) {X : Type*} [MulAction G X] {x : X}
    [Countable (MulAction.stabilizer G x)] [BaireSpace H]
    [ConnectedSpace H] (hK : IsClosed (K : Set G))
    (h : MulAction.orbit H x ⊆ MulAction.orbit K x) : H ≤ K := by
  let A (γ : MulAction.stabilizer G x) := {a : H | a.val * γ.val ∈ K}
  have hc (γ) : IsClosed (A γ) :=
    hK.preimage (continuous_subtypeVal.mul continuous_const)
  have hu : ⋃ γ, A γ = univ := by
    apply eq_univ_of_forall
    intro a
    obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.mp (h (MulAction.mem_orbit x a))
    rw [Subgroup.smul_def, Subgroup.smul_def] at hb
    have hγ : a.val⁻¹ * b.val ∈ MulAction.stabilizer G x := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, hb, inv_smul_smul]
    refine mem_iUnion.mpr ⟨⟨_, hγ⟩, ?_⟩
    simp only [A, mem_ofPred_eq]
    rw [mul_inv_cancel_left]
    exact b.property
  obtain ⟨γ, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  have h₁ : A γ ∈ 𝓝 a := mem_interior_iff_mem_nhds.mp ha
  have h₂ : (K.subgroupOf H : Set H) ∈ 𝓝 1 := by
    have ht := (show Continuous (fun b : H ↦ b * a) by fun_prop).tendsto 1
    rw [one_mul] at ht
    have hnb : (fun b : H ↦ b * a) ⁻¹' A γ ∈ 𝓝 1 := ht h₁
    apply Filter.mem_of_superset hnb
    intro b hb
    have ha' : a ∈ A γ := interior_subset ha
    simp only [mem_preimage, A, mem_ofPred_eq, Subgroup.coe_mul] at hb ha'
    have hm := K.mul_mem hb (K.inv_mem ha')
    rw [SetLike.mem_coe, Subgroup.mem_subgroupOf]
    simpa [mul_assoc] using hm
  apply Subgroup.subgroupOf_eq_top.mp
  simpa using Subgroup.closure_eq_top_of_mem_nhds_one h₂

end Subgroup
