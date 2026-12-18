/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.SplitCoordinates.Growth
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic

/-!
# Contraction groups of continuous automorphisms

The contraction group of `D` consists of the elements whose forward
orbits converge to the identity. In split coordinates, it is the common
zero set of the neutral and expanding coordinates.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §9.
-/

public section

open Set Filter TauCeti.ContinuousAut
open scoped Topology

namespace TauCeti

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

theorem mem_contractingSubgroup_conj_iff (s g : G) :
    g ∈ contractingSubgroup (conj s) ↔
      Tendsto (fun n : ℕ ↦ s ^ n * g * (s ^ n)⁻¹) atTop (𝓝 1) := by
  simp only [mem_contractingSubgroup, iterate_conj]

/-- An automorphism preserves membership in its contraction group. -/
theorem map_mem_contractingSubgroup_iff (D : G ≃ₜ* G) (g : G) :
    D g ∈ contractingSubgroup D ↔ g ∈ contractingSubgroup D := by
  rw [mem_contractingSubgroup, mem_contractingSubgroup]
  simpa only [Function.iterate_succ_apply] using
    (tendsto_add_atTop_iff_nat (f := fun n ↦ D^[n] g) (l := 𝓝 1) 1)

theorem mem_normalizer_contractingSubgroup (s : G) :
    s ∈ Subgroup.normalizer (contractingSubgroup (conj s) : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro g
  rw [← conj_apply]
  exact (map_mem_contractingSubgroup_iff (conj s) g).symm

variable {E ι : Type*} [NormedRing E] [NormedAlgebra ℝ E] [Fintype ι] {D : G ≃ₜ* G}
  (C : SplitCoordinates D E ι)

include C in
/-- Split contraction groups are closed. -/
theorem isClosed_contractingSubgroup : IsClosed (contractingSubgroup D : Set G) := by
  have he : (contractingSubgroup D : Set G) =
      ⋂ i : ι, ⋂ (_ : 1 ≤ C.scale i), {g | C.coord g i = 0} := by
    ext g
    simp only [SetLike.mem_coe, mem_contractingSubgroup, mem_iInter, mem_ofPred_eq]
    exact C.tendsto_iterate_nhds_one_iff_coord_eq_zero g
  rw [he]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_eq ((continuous_apply i).comp C.continuous_coord) continuous_const

end TauCeti
