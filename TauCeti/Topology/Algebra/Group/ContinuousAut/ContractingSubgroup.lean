/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic

/-!
# Contraction groups of continuous automorphisms

The contraction group of `D` consists of the elements whose forward
orbits converge to the identity. The automorphism preserves this subgroup.
For conjugation by `s`, the element `s` therefore normalizes the contraction group.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §9.
-/

public section

open Set Filter TauCeti.ContinuousAut
open scoped Topology

namespace ContinuousMulEquiv

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The contraction group of a continuous automorphism. -/
def contractingSubgroup (D : G ≃ₜ* G) : Subgroup G where
  carrier := {g | Tendsto (fun n ↦ D^[n] g) atTop (𝓝 1)}
  one_mem' := by
    simp only [mem_ofPred_eq, iterate_map_one, tendsto_const_nhds]
  mul_mem' := by
    intro x y hx hy
    simp only [mem_ofPred_eq] at hx hy ⊢
    simpa only [iterate_map_mul, one_mul] using hx.mul hy
  inv_mem' := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    simpa only [iterate_map_inv, inv_one] using hx.inv

@[simp] theorem mem_contractingSubgroup {D : G ≃ₜ* G} {g : G} :
    g ∈ contractingSubgroup D ↔ Tendsto (fun n ↦ D^[n] g) atTop (𝓝 1) :=
  Iff.rfl

/-- An automorphism preserves membership in its contraction group. -/
theorem map_mem_contractingSubgroup_iff (D : G ≃ₜ* G) (g : G) :
    D g ∈ contractingSubgroup D ↔ g ∈ contractingSubgroup D := by
  rw [mem_contractingSubgroup, mem_contractingSubgroup]
  simpa only [Function.iterate_succ_apply] using
    (tendsto_add_atTop_iff_nat (f := fun n ↦ D^[n] g) (l := 𝓝 1) 1)

/-- An element normalizes the contraction group of conjugation by that element. -/
theorem _root_.TauCeti.ContinuousAut.mem_normalizer_contractingSubgroup (s : G) :
    s ∈ Subgroup.normalizer (contractingSubgroup (conj s) : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro g
  rw [← conj_apply]
  exact (map_mem_contractingSubgroup_iff (conj s) g).symm

end ContinuousMulEquiv
