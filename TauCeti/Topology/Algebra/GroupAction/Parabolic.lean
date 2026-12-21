/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Parabolic points of group actions

A loxodromic element has infinite order and exactly two fixed points. A point is parabolic in
the sense of Blayac and Viaggi if its stabilizer is infinite and acts properly discontinuously on
the complement of the point.

Such a stabilizer contains no loxodromic element: an element of infinite order fixing a second
point would belong to a finite stabilizer for the action on the complement. Parabolic points
are invariant under group actions by homeomorphisms.
-/

@[expose] public section

namespace TauCeti

open MulAction

variable {G Y : Type*} [Group G] [MulAction G Y]

/-- An element is loxodromic if it has infinite order and exactly two fixed points. -/
def IsLoxodromic (Y : Type*) [MulAction G Y] (g : G) : Prop :=
  orderOf g = 0 ∧ ∃ a b : Y, a ≠ b ∧ fixedBy Y g = {a, b}

variable [TopologicalSpace Y]

/-- A point is parabolic if its stabilizer is infinite and acts properly discontinuously on its
complement. -/
def IsParabolicPoint (G : Type*) [Group G] [MulAction G Y] (p : Y) : Prop :=
  (stabilizer G p : Set G).Infinite ∧ ProperlyDiscontinuousSMul (stabilizer G p)
    (SubMulAction.ofStabilizer G p)

/-- If the stabilizer of `p` acts properly discontinuously on the complement of `p`, every
infinite-order element of that stabilizer has `p` as its unique fixed point. -/
theorem fixedBy_eq_singleton_of_properlyDiscontinuousSMul {p : Y}
    [ProperlyDiscontinuousSMul (stabilizer G p) (SubMulAction.ofStabilizer G p)]
    {g : G} (hg : g ∈ stabilizer G p) (ho : orderOf g = 0) : fixedBy Y g = {p} := by
  ext q
  simp only [mem_fixedBy, Set.mem_singleton_iff]
  constructor
  · intro hq
    by_contra hne
    let q' : SubMulAction.ofStabilizer G p := ⟨q, (SubMulAction.mem_ofStabilizer_iff G p).2 hne⟩
    have hmem : (⟨g, hg⟩ : stabilizer G p) ∈ stabilizer (stabilizer G p) q' := by
      rw [mem_stabilizer_iff, ← Subtype.coe_inj, SubMulAction.val_smul, Subgroup.smul_def]
      exact hq
    have hpos := orderOf_pos (⟨⟨g, hg⟩, hmem⟩ : stabilizer (stabilizer G p) q')
    simp only [Subgroup.orderOf_mk, ho, lt_self_iff_false] at hpos
  · rintro rfl
    exact hg

/-- The stabilizer of a parabolic point contains no loxodromic element. -/
theorem IsParabolicPoint.not_isLoxodromic {p : Y} (hp : IsParabolicPoint G p)
    {g : G} (hg : g ∈ stabilizer G p) : ¬ IsLoxodromic Y g := by
  rintro ⟨ho, a, b, hab, hpair⟩
  have := hp.2
  have hfixed := fixedBy_eq_singleton_of_properlyDiscontinuousSMul hg ho
  have hsub : ({a, b} : Set Y).Subsingleton := by
    rw [← hpair, hfixed]
    exact Set.subsingleton_singleton
  exact hab (hsub (by simp) (by simp))

/-- A translate of a parabolic point is parabolic if the inverse translation is continuous. -/
theorem IsParabolicPoint.smul_of_continuous {p : Y} (hp : IsParabolicPoint G p)
    {g : G} (hg : Continuous (fun y : Y ↦ g⁻¹ • y)) : IsParabolicPoint G (g • p) := by
  have : Infinite (stabilizer G p) := Set.infinite_coe_iff.mpr hp.1
  have := hp.2
  have hgp : p = g⁻¹ • (g • p) := (inv_smul_smul g p).symm
  let e := stabilizerEquivStabilizer hgp
  let f := SubMulAction.ofStabilizer.conjMap hgp
  refine ⟨Set.infinite_coe_iff.mp (Infinite.of_injective e.symm e.symm.injective),
    f.properlyDiscontinuousSMul e.injective ?_⟩
  exact (hg.comp continuous_subtypeVal).subtype_mk _

/-- Parabolicity is invariant under translations by an action by homeomorphisms. -/
@[simp]
theorem isParabolicPoint_smul_iff [ContinuousConstSMul G Y] (g : G) (p : Y) :
    IsParabolicPoint G (g • p) ↔ IsParabolicPoint G p :=
  ⟨fun h ↦ inv_smul_smul g p ▸ h.smul_of_continuous
      (by simpa only [inv_inv] using continuous_const_smul g),
    fun h ↦ h.smul_of_continuous (continuous_const_smul g⁻¹)⟩

end TauCeti
