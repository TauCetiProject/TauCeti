/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Compactification.OnePoint.Stabilizer
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.IndexTwo
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine.Involution
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfFixingSubgroup
import Mathlib.FieldTheory.Finite.Basic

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

variable {K : Type*} [Field K] [DecidableEq K] {x y : OnePoint K}

/-- The projective split Cartan is isomorphic to the multiplicative group of the field. -/
theorem nonempty_fixingSubgroup_pgl_pair_mulEquiv_units (hxy : x ≠ y) :
    Nonempty (fixingSubgroup PGL(2, K) {x, y} ≃* Kˣ) := by
  obtain ⟨g, -, hx, hy⟩ := exists_smul_zero_infty_eq hxy
  have h : ProjGenLinGroup.mk g • ({((0 : K) : OnePoint K), ∞} : Set (OnePoint K)) =
      {x, y} := by rw [Set.smul_set_insert, Set.smul_set_singleton, pglMk_smul, pglMk_smul, hx, hy]
  exact ⟨(SubMulAction.fixingSubgroupEquivFixingSubgroup h).symm.trans pglFixingZeroInftyEquiv⟩

/-- The order of the projective split Cartan, with both sides zero for infinite fields. -/
theorem natCard_fixingSubgroup_pgl_pair (hxy : x ≠ y) :
    Nat.card (fixingSubgroup PGL(2, K) {x, y}) = Nat.card K - 1 := by
  obtain ⟨e⟩ := nonempty_fixingSubgroup_pgl_pair_mulEquiv_units hxy
  rw [Nat.card_congr e.toEquiv, Nat.card_units]

/-- The projective split Cartan over a finite field is cyclic. -/
theorem isCyclic_fixingSubgroup_pgl_pair [Finite K] (hxy : x ≠ y) :
    IsCyclic (fixingSubgroup PGL(2, K) {x, y}) := by
  obtain ⟨e⟩ := nonempty_fixingSubgroup_pgl_pair_mulEquiv_units hxy
  exact isCyclic_of_surjective e.symm e.symm.surjective

/-- The projective split Cartan is trivial exactly over the two-element field. -/
theorem fixingSubgroup_pgl_pair_eq_bot_iff (hxy : x ≠ y) :
    fixingSubgroup PGL(2, K) {x, y} = ⊥ ↔ Nat.card K = 2 := by
  rw [Subgroup.eq_bot_iff_card, natCard_fixingSubgroup_pgl_pair hxy]
  omega

/-- Away from the two-element field the projective split Cartan recovers its pair of points. -/
theorem fixedPoints_fixingSubgroup_pgl_pair (hxy : x ≠ y) (hK : Nat.card K ≠ 2) :
    fixedPoints (fixingSubgroup PGL(2, K) {x, y}) (OnePoint K) = {x, y} := by
  ext z
  rw [mem_fixedPoints_iff_le_stabilizer]
  constructor
  · intro hz
    by_contra h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    apply hK
    apply (fixingSubgroup_pgl_pair_eq_bot_iff hxy).mp
    apply le_bot_iff.mp
    rw [← fixingSubgroup_pgl_eq_bot hxy (Ne.symm h.1) (Ne.symm h.2)]
    intro g hg
    have gz := mem_stabilizer_iff.mp (hz hg)
    simp only [mem_fixingSubgroup_iff, Set.forall_mem_insert, Set.forall_mem_singleton] at hg ⊢
    exact ⟨hg.1, hg.2, gz⟩
  · exact fun hz _ hg ↦ mem_stabilizer_iff.mpr ((mem_fixingSubgroup_iff _).mp hg z hz)

/-- The normalizer of a nontrivial projective split Cartan preserves the unordered pair. -/
theorem normalizer_fixingSubgroup_pgl_pair (hxy : x ≠ y) (hK : Nat.card K ≠ 2) :
    Subgroup.normalizer (fixingSubgroup PGL(2, K) {x, y}) =
      stabilizer PGL(2, K) ({x, y} : Set (OnePoint K)) := by
  ext g
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, mem_stabilizer_iff]
  -- The conjugation lemmas use the coercion and the explicit projection to monoid homs.
  erw [← SubMulAction.fixingSubgroup_smul_eq_fixingSubgroup_map_conj]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rw [Set.smul_set_insert, Set.smul_set_singleton] at h ⊢
  have hne := (MulAction.injective g).ne hxy
  rw [← fixedPoints_fixingSubgroup_pgl_pair hne hK, h, fixedPoints_fixingSubgroup_pgl_pair hxy hK]

/-- The pointwise stabilizer has index two in the setwise stabilizer over any field. -/
theorem relIndex_fixingSubgroup_pgl_pair_stabilizer (hxy : x ≠ y) :
    (fixingSubgroup PGL(2, K) {x, y}).relIndex
      (stabilizer PGL(2, K) ({x, y} : Set (OnePoint K))) = 2 := by
  obtain ⟨g, hsx, hsy⟩ := is_two_pretransitive_iff.mp instIsMultiplyPretransitiveGL hxy hxy.symm
  rw [← pglMk_smul] at hsx hsy
  refine Subgroup.relIndex_eq_two_iff_exists_notMem_and.mpr ⟨ProjGenLinGroup.mk g, ?_, ?_, ?_⟩
  · rw [mem_stabilizer_iff, Set.smul_set_insert, Set.smul_set_singleton, hsx, hsy, Set.pair_comm]
  · intro h
    exact hxy ((mem_fixingSubgroup_iff _).mp h x (by simp) |>.symm.trans hsx)
  · intro b hb
    rw [mem_stabilizer_iff, Set.smul_set_insert, Set.smul_set_singleton, Set.pair_eq_pair_iff] at hb
    simp only [mem_fixingSubgroup_iff, Set.forall_mem_insert, Set.forall_mem_singleton,
      mul_smul, hsx, hsy]
    exact hb.elim Or.inr fun h ↦ Or.inl h.symm

/-- Over a finite field the stabilizer of an unordered pair of distinct points is dihedral. -/
theorem nonempty_dihedralGroup_mulEquiv_stabilizer_pgl_pair [Finite K] (hxy : x ≠ y) :
    Nonempty (DihedralGroup (Nat.card K - 1) ≃*
      stabilizer PGL(2, K) ({x, y} : Set (OnePoint K))) := by
  let H := fixingSubgroup PGL(2, K) {x, y}
  let N := stabilizer PGL(2, K) ({x, y} : Set (OnePoint K))
  let e := Subgroup.subgroupOfEquivOfLe (fixingSubgroup_le_stabilizer PGL(2, K) {x, y})
  have : IsCyclic H := isCyclic_fixingSubgroup_pgl_pair hxy
  have : IsCyclic (H.subgroupOf N) := isCyclic_of_surjective e.symm e.symm.surjective
  rw [← natCard_fixingSubgroup_pgl_pair hxy, ← Nat.card_congr e.toEquiv]
  apply Subgroup.nonempty_dihedralGroup_mulEquiv_of_index_eq_two (H.subgroupOf N)
    (relIndex_fixingSubgroup_pgl_pair_stabilizer hxy)
  intro g hg
  have h := g.property
  rw [mem_stabilizer_iff, Set.smul_set_insert, Set.smul_set_singleton, Set.pair_eq_pair_iff] at h
  rw [Subgroup.mem_subgroupOf] at hg
  simp only [H, mem_fixingSubgroup_iff, Set.forall_mem_insert, Set.forall_mem_singleton] at hg
  obtain ⟨hx, hy⟩ := h.resolve_left hg
  apply Subtype.ext
  rw [Subgroup.coe_pow, Subgroup.coe_one]
  exact ProjGenLinGroup.sq_eq_one_of_ne_of_smul_eq_of_smul_eq hxy hx hy

/-- The preimage of a projective pointwise stabilizer fixes the same lines. -/
@[simp]
theorem comap_mk_fixingSubgroup (s : Set (OnePoint K)) :
    (fixingSubgroup PGL(2, K) s).comap ProjGenLinGroup.mk =
      fixingSubgroup (GL (Fin 2) K) s := by
  ext g
  simp [mem_fixingSubgroup_iff, pglMk_smul]

/-- Projectivization takes a pointwise stabilizer onto the projective pointwise stabilizer. -/
@[simp]
theorem map_mk_fixingSubgroup (s : Set (OnePoint K)) :
    (fixingSubgroup (GL (Fin 2) K) s).map ProjGenLinGroup.mk =
      fixingSubgroup PGL(2, K) s := by
  rw [← comap_mk_fixingSubgroup, Subgroup.map_comap_eq_self_of_surjective
    ProjGenLinGroup.mk_surjective]

/-- In particular, the image of a split Cartan normalizer is the normalizer of its image. -/
@[simp]
theorem map_mk_normalizer_fixingSubgroup (s : Set (OnePoint K)) :
    (Subgroup.normalizer (fixingSubgroup (GL (Fin 2) K) s)).map ProjGenLinGroup.mk =
      Subgroup.normalizer (fixingSubgroup PGL(2, K) s : Set PGL(2, K)) := by
  rw [← comap_mk_fixingSubgroup, ← Subgroup.comap_normalizer_eq_of_surjective _
    ProjGenLinGroup.mk_surjective, Subgroup.map_comap_eq_self_of_surjective
    ProjGenLinGroup.mk_surjective]

/-- An element of the split Cartan normalizer fixes both lines or interchanges them,
and conversely, provided the field has more than two elements. -/
theorem mem_normalizer_fixingSubgroup_gl_pair_iff (hxy : x ≠ y) (hK : Nat.card K ≠ 2)
    {g : GL (Fin 2) K} :
    g ∈ Subgroup.normalizer (fixingSubgroup (GL (Fin 2) K) {x, y}) ↔
      (g • x = x ∧ g • y = y) ∨ (g • x = y ∧ g • y = x) := by
  rw [← comap_mk_fixingSubgroup, ← Subgroup.comap_normalizer_eq_of_surjective _
    ProjGenLinGroup.mk_surjective, normalizer_fixingSubgroup_pgl_pair hxy hK]
  simp only [Subgroup.mem_comap, mem_stabilizer_iff, Set.smul_set_insert,
    Set.smul_set_singleton, pglMk_smul, Set.pair_eq_pair_iff]

/-- The split Cartan in `GL₂` has index two in its normalizer away from the two-element field. -/
theorem relIndex_fixingSubgroup_gl_pair_normalizer (hxy : x ≠ y) (hK : Nat.card K ≠ 2) :
    (fixingSubgroup (GL (Fin 2) K) {x, y}).relIndex
      (Subgroup.normalizer (fixingSubgroup (GL (Fin 2) K) {x, y})) = 2 := by
  nth_rw 1 [← comap_mk_fixingSubgroup]
  rw [Subgroup.relIndex_comap, map_mk_normalizer_fixingSubgroup,
    normalizer_fixingSubgroup_pgl_pair hxy hK, relIndex_fixingSubgroup_pgl_pair_stabilizer hxy]

end OnePoint
