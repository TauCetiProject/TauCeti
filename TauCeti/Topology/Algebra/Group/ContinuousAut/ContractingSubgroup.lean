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
orbits converge to the identity. A continuous homomorphism that intertwines
two automorphisms maps the first contraction group into the second.
For conjugation by `s`, the whole
centralizer of `s` normalizes the contraction group. In particular, `s` does.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §9.
-/

public section

open Set Filter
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

/-- A continuous homomorphism that intertwines two automorphisms maps the
contraction group of the first into the contraction group of the second. -/
theorem map_mem_contractingSubgroup_of_semiconj {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {D : G ≃ₜ* G} {E : H ≃ₜ* H} {f : G →* H}
    (hf : Continuous f) (h : Function.Semiconj f D E) {x : G} (hx : x ∈ contractingSubgroup D) :
    f x ∈ contractingSubgroup E := by
  rw [mem_contractingSubgroup] at hx ⊢
  have ht := (hf.tendsto 1).comp hx
  rw [map_one] at ht
  exact ht.congr (fun n ↦ h.iterate_right n x)

/-- An automorphism preserves membership in its contraction group. -/
theorem map_mem_contractingSubgroup_iff (D : G ≃ₜ* G) (g : G) :
    D g ∈ contractingSubgroup D ↔ g ∈ contractingSubgroup D := by
  constructor
  · intro hx
    have h : D.symm (D g) ∈ contractingSubgroup D :=
      map_mem_contractingSubgroup_of_semiconj (f := D.symm.toMulEquiv.toMonoidHom)
        (map_continuous D.symm)
        (fun x ↦ (D.symm_apply_apply x).trans (D.apply_symm_apply x).symm) hx
    rwa [D.symm_apply_apply] at h
  · intro hx
    exact map_mem_contractingSubgroup_of_semiconj (D := D) (f := D.toMulEquiv.toMonoidHom)
      (map_continuous D) (fun _ ↦ rfl) hx

end ContinuousMulEquiv

open ContinuousMulEquiv (contractingSubgroup map_mem_contractingSubgroup_of_semiconj)

namespace TauCeti.ContinuousAut

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every element that commutes with `s` normalizes its contraction group. -/
theorem centralizer_le_normalizer_contractingSubgroup (s : G) :
    Subgroup.centralizer {s} ≤ Subgroup.normalizer (contractingSubgroup (conj s) : Set G) := by
  rw [Subgroup.le_normalizer_iff]
  intro g hg x hx
  have hh := (Subgroup.mem_centralizer_singleton_iff.mp hg).map conj
  have hc : Function.Commute (conj g) (conj s) := by
    intro y
    rw [← mul_apply, hh.eq, mul_apply]
  rw [← conj_apply]
  exact map_mem_contractingSubgroup_of_semiconj (f := (conj g).toMulEquiv.toMonoidHom)
    (map_continuous (conj g)) hc hx

/-- An element normalizes the contraction group of conjugation by that element. -/
theorem mem_normalizer_contractingSubgroup (s : G) :
    s ∈ Subgroup.normalizer (contractingSubgroup (conj s) : Set G) :=
  centralizer_le_normalizer_contractingSubgroup s
    (Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl s))

end TauCeti.ContinuousAut
