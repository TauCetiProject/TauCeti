/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
public import TauCeti.GroupTheory.GroupAction.Loxodromic
public import Mathlib.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Parabolic points of group actions

A loxodromic element has infinite order and exactly two fixed points. A point is parabolic if
its stabilizer is infinite and acts properly discontinuously on the complement of the point,
as in P.-L. Blayac and G. Viaggi, *Divisible convex sets with properly embedded cones*,
Publ. Math. IHÉS 141 (2025), arXiv:2302.07177, Definition 6.7.

Such a stabilizer satisfies Bowditch's criterion for a parabolic subgroup
(*Relatively hyperbolic groups*, §6). It contains no loxodromic element: an element of infinite
order fixing a second point would belong to a finite stabilizer for the action on the complement.
Parabolic points are invariant under group actions by homeomorphisms.
-/

public section

namespace TauCeti

open MulAction

variable {G Y : Type*} [Group G] [MulAction G Y]

variable [TopologicalSpace Y]

/-- A point is parabolic if its stabilizer is infinite and acts properly discontinuously on its
complement. -/
def IsParabolicPoint (G : Type*) [Group G] [MulAction G Y] (p : Y) : Prop :=
  (stabilizer G p : Set G).Infinite ∧ ProperlyDiscontinuousSMul (stabilizer G p)
    (SubMulAction.ofStabilizer G p)

/-- The defining characterization of a parabolic point. -/
theorem isParabolicPoint_def (p : Y) : IsParabolicPoint G p ↔
    (stabilizer G p : Set G).Infinite ∧ ProperlyDiscontinuousSMul (stabilizer G p)
      (SubMulAction.ofStabilizer G p) := Iff.rfl

/-- The stabilizer of a parabolic point is infinite. -/
theorem IsParabolicPoint.infinite_stabilizer {p : Y} (hp : IsParabolicPoint G p) :
    (stabilizer G p : Set G).Infinite :=
  (isParabolicPoint_def p).1 hp |>.1

/-- The stabilizer of a parabolic point acts properly discontinuously on its complement. -/
theorem IsParabolicPoint.properlyDiscontinuousSMul {p : Y} (hp : IsParabolicPoint G p) :
    ProperlyDiscontinuousSMul (stabilizer G p) (SubMulAction.ofStabilizer G p) :=
  (isParabolicPoint_def p).1 hp |>.2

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
      rwa [SubMulAction.stabilizer_of_subMul q', mem_stabilizer_iff, Subgroup.mk_smul]
    have hpos := orderOf_pos (⟨⟨g, hg⟩, hmem⟩ : stabilizer (stabilizer G p) q')
    simp only [Subgroup.orderOf_mk, ho, lt_self_iff_false] at hpos
  · rintro rfl
    exact mem_stabilizer_iff.1 hg

/-- The stabilizer of a parabolic point contains no loxodromic element. -/
theorem IsParabolicPoint.not_isLoxodromic {p : Y} (hp : IsParabolicPoint G p)
    {g : G} (hg : g ∈ stabilizer G p) : ¬ IsLoxodromic Y g := by
  intro hl
  obtain ⟨a, b, hab, hpair⟩ := hl.exists_fixedBy_eq_pair
  have := hp.properlyDiscontinuousSMul
  have hfixed := fixedBy_eq_singleton_of_properlyDiscontinuousSMul hg hl.orderOf_eq_zero
  exact (Set.nontrivial_pair hab).ne_singleton (hpair.symm.trans hfixed)

/-- A translate of a parabolic point is parabolic if the inverse translation is continuous. -/
theorem IsParabolicPoint.smul_of_continuous {p : Y} (hp : IsParabolicPoint G p)
    {g : G} (hg : Continuous (fun y : Y ↦ g⁻¹ • y)) : IsParabolicPoint G (g • p) := by
  have : Infinite (stabilizer G p) := Set.infinite_coe_iff.mpr hp.infinite_stabilizer
  have := hp.properlyDiscontinuousSMul
  have hgp : p = g⁻¹ • (g • p) := (inv_smul_smul g p).symm
  let e := stabilizerEquivStabilizer hgp
  let f := SubMulAction.ofStabilizer.conjMap hgp
  refine (isParabolicPoint_def (g • p)).2
    ⟨Set.infinite_coe_iff.mp (Infinite.of_injective e.symm e.symm.injective),
      f.properlyDiscontinuousSMul e.injective ?_⟩
  apply continuous_induced_rng.2
  exact (hg.comp continuous_subtypeVal).congr fun x ↦
    (SubMulAction.ofStabilizer.conjMap_apply hgp x).symm

/-- Parabolicity is invariant under translations by an action by homeomorphisms. -/
@[simp]
theorem isParabolicPoint_smul_iff [ContinuousConstSMul G Y] (g : G) (p : Y) :
    IsParabolicPoint G (g • p) ↔ IsParabolicPoint G p :=
  ⟨fun h ↦ inv_smul_smul g p ▸ h.smul_of_continuous
      (by simpa only [inv_inv] using continuous_const_smul g),
    fun h ↦ h.smul_of_continuous (continuous_const_smul g⁻¹)⟩

end TauCeti
