/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Compactification.OnePoint.Stabilizer
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine.Involution
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.GroupTheory.GroupAction.Stabilizer.Normalizer

/-!
# Split Cartans on the projective line

The pointwise stabilizer of two distinct points is the projective image of the split
Cartan attached to the corresponding lines. Except over the two-element field it fixes
precisely these points, so its normalizer is the setwise stabilizer of the pair.

Over a finite field of order `q` the pointwise stabilizer is cyclic of order `q - 1`.
The setwise stabilizer is dihedral even when `q = 2`, when the pointwise stabilizer is
trivial and its normalizer is the full projective group. These descriptions distinguish
the split case of the Cartan normalizer alternative (Serre 1972, §§2.1–2.2).
-/

public section

open Matrix MulAction
open scoped MatrixGroups OnePoint Pointwise

namespace OnePoint

variable {K : Type*} [Field K] [DecidableEq K] (x : OnePoint K) {y : OnePoint K}

/-- The normalizer of a nontrivial projective split Cartan preserves the unordered pair. -/
theorem normalizer_fixingSubgroup_pgl_pair (hxy : x ≠ y) (hK : Nat.card K ≠ 2) :
    Subgroup.normalizer (fixingSubgroup PGL(2, K) {x, y}) =
      stabilizer PGL(2, K) ({x, y} : Set (OnePoint K)) := by
  have hf := x.fixedPoints_fixingSubgroup_pgl_pair hxy hK
  simpa only [hf] using
    (fixingSubgroup PGL(2, K) {x, y}).normalizer_eq_stabilizer_fixedPoints
      (X := OnePoint K) (by rw [hf])

/-- The pointwise stabilizer has index two in the setwise stabilizer over any field. -/
theorem relIndex_fixingSubgroup_pgl_pair_stabilizer (hxy : x ≠ y) :
    (fixingSubgroup PGL(2, K) {x, y}).relIndex
      (stabilizer PGL(2, K) ({x, y} : Set (OnePoint K))) = 2 := by
  obtain ⟨g, hsx, hsy⟩ := is_two_pretransitive_iff.mp instIsMultiplyPretransitiveGL hxy hxy.symm
  rw [← pglMk_smul] at hsx hsy
  exact hxy.relIndex_fixingSubgroup_pair_stabilizer ⟨ProjGenLinGroup.mk g, hsx, hsy⟩

/-- Over a finite field the stabilizer of an unordered pair of distinct points is dihedral. -/
theorem nonempty_dihedralGroup_mulEquiv_stabilizer_pgl_pair [Finite K] (hxy : x ≠ y) :
    Nonempty (DihedralGroup (Nat.card K - 1) ≃*
      stabilizer PGL(2, K) ({x, y} : Set (OnePoint K))) := by
  let H := fixingSubgroup PGL(2, K) {x, y}
  let N := stabilizer PGL(2, K) ({x, y} : Set (OnePoint K))
  let e := Subgroup.subgroupOfEquivOfLe (fixingSubgroup_le_stabilizer PGL(2, K) {x, y})
  have : IsCyclic H := x.isCyclic_fixingSubgroup_pgl_pair hxy
  have : IsCyclic (H.subgroupOf N) := isCyclic_of_surjective e.symm e.symm.surjective
  rw [← x.natCard_fixingSubgroup_pgl_pair hxy, ← Nat.card_congr e.toEquiv]
  apply Subgroup.nonempty_dihedralGroup_mulEquiv_of_index_eq_two (H.subgroupOf N)
    (x.relIndex_fixingSubgroup_pgl_pair_stabilizer hxy)
  intro g hg
  have h := g.property
  rw [mem_stabilizer_iff, Set.smul_set_insert, Set.smul_set_singleton, Set.pair_eq_pair_iff] at h
  rw [Subgroup.mem_subgroupOf] at hg
  simp only [H, mem_fixingSubgroup_iff, Set.forall_mem_insert, Set.forall_mem_singleton] at hg
  obtain ⟨hx, hy⟩ := h.resolve_left hg
  apply Subtype.ext
  rw [Subgroup.coe_pow, Subgroup.coe_one]
  exact ProjGenLinGroup.sq_eq_one_of_ne_of_smul_eq_of_smul_eq hxy hx hy

/-- An element of the split Cartan normalizer fixes both lines or interchanges them,
and conversely, provided the field has more than two elements. -/
theorem mem_normalizer_fixingSubgroup_gl_pair_iff (hxy : x ≠ y) (hK : Nat.card K ≠ 2)
    {g : GL (Fin 2) K} :
    g ∈ Subgroup.normalizer (fixingSubgroup (GL (Fin 2) K) {x, y}) ↔
      (g • x = x ∧ g • y = y) ∨ (g • x = y ∧ g • y = x) := by
  rw [← Set.comap_mk_fixingSubgroup, ← Subgroup.comap_normalizer_eq_of_surjective _
    ProjGenLinGroup.mk_surjective, x.normalizer_fixingSubgroup_pgl_pair hxy hK]
  simp only [Subgroup.mem_comap, mem_stabilizer_iff, Set.smul_set_insert,
    Set.smul_set_singleton, pglMk_smul, Set.pair_eq_pair_iff]

/-- The split Cartan in `GL₂` has index two in its normalizer away from the two-element field. -/
theorem relIndex_fixingSubgroup_gl_pair_normalizer (hxy : x ≠ y) (hK : Nat.card K ≠ 2) :
    (fixingSubgroup (GL (Fin 2) K) {x, y}).relIndex
      (Subgroup.normalizer (fixingSubgroup (GL (Fin 2) K) {x, y})) = 2 := by
  nth_rw 1 [← Set.comap_mk_fixingSubgroup]
  rw [Subgroup.relIndex_comap, Set.map_mk_normalizer_fixingSubgroup,
    x.normalizer_fixingSubgroup_pgl_pair hxy hK, x.relIndex_fixingSubgroup_pgl_pair_stabilizer hxy]

end OnePoint
