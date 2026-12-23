/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
public import TauCeti.Topology.Algebra.GroupAction.Quotient
public import TauCeti.Topology.Algebra.ProperAction.Orbit
public import TauCeti.Topology.Covering.Quotient
import TauCeti.GroupTheory.DoubleCoset.Fiber

/-!
# Coverings between the orbit spaces of a proper action

Let a group `G` act properly on a space `X`, and let `H ≤ K` be subgroups of `G`. This file gives
conditions under which the projection `X ⧸ H → X ⧸ K` of orbit spaces is a covering map. The
condition on the action is that `H` contains the stabilizers in `K` of all points of `X`; it holds
for all `H` when `G` acts freely (`IsCancelSMul.stabilizer_eq_bot`).

If `N` is an open normal subgroup of `G`, of any index, which contains all stabilizers, then `X ⧸ N`
is a torsor over `X ⧸ G` for the group `G ⧸ N`. The step from normal to general subgroups goes
through the normal core `N` of `H` in `G`: the space `X ⧸ N` is a torsor over `X ⧸ G` for `G ⧸ N`,
of which `X ⧸ H` is an intermediate quotient.

The condition on stabilizers cannot be dropped. For the sign action of `{1, -1}` on `ℝ` and the
trivial subgroup, the projection `ℝ → ℝ ⧸ {1, -1}` is not a covering map at the fixed point `0`.

## Main results

* `TauCeti.isQuotientCoveringMap_map_of_le_orbitRel_subgroup_le`: for a proper action of `G` and an
  open normal subgroup `N` containing all stabilizers, `X ⧸ N → X ⧸ G` is a torsor for `G ⧸ N`.
* `TauCeti.isCoveringMap_map_of_le_orbitRel_subgroup_le`: for a proper action of `G` and a subgroup
  `H` with open normal core containing all stabilizers, `X ⧸ H → X ⧸ G` is a covering map.
* `TauCeti.isFiniteCover_map_of_le_orbitRel`: the version for subgroups `H ≤ K` of `G`, with `H`
  open and of finite index in `K`.
-/

public section

open MulAction Topology
open scoped Pointwise

namespace TauCeti

section Subgroup

variable {G : Type*} (X : Type*) [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [TopologicalSpace X] [MulAction G X] [ProperSMul G X]

/-- **The quotient by a normal subgroup is a torsor over the full quotient.** Let `G` act properly
on `X`, and let `N` be an open normal subgroup containing the stabilizers of all points. Then the
projection `X ⧸ N → X ⧸ G` is a quotient covering map for the residual action of `G ⧸ N`. The index
of `N` may be infinite. -/
theorem isQuotientCoveringMap_map_of_le_orbitRel_subgroup_le {N : Subgroup G} [N.Normal]
    (hN : IsOpen (N : Set G)) (hstab : ∀ x : X, stabilizer G x ≤ N) :
    IsQuotientCoveringMap (Setoid.map_of_le (orbitRel_subgroup_le (α := X) N)) (G ⧸ N) where
  toIsQuotientMap := .of_comp continuous_quot_mk (continuous_map_of_le _) isQuotientMap_quot_mk
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit {p q} := by
    induction p using Quotient.inductionOn with | h x => ?_
    induction q using Quotient.inductionOn with | h y => ?_
    -- `[g] • [y]` is the orbit of `g • y` by definition (`MulAction.orbitRel.Quotient.mk_smul_mk`).
    refine Quotient.eq.trans ⟨fun ⟨g, hg⟩ ↦ ⟨g, congrArg (Quotient.mk _) hg⟩, fun ⟨γ, hγ⟩ ↦ ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective γ
    obtain ⟨n, hn⟩ := Quotient.exact hγ
    exact ⟨(n : G)⁻¹ * g, by
      simpa [mul_smul, inv_smul_eq_iff, Subgroup.smul_def] using hn.symm⟩
  disjoint q := by
    induction q using Quotient.inductionOn with | h x => ?_
    obtain ⟨W, hW, hWN⟩ := ProperSMul.mem_nhdsSet_stabilizer_iff.1 (hN.mem_nhdsSet.2 (hstab x))
    refine ⟨_, MulAction.isOpenQuotientMap_quotientMk.isOpenMap.image_mem_nhds hW, fun γ hγ ↦ ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective γ
    obtain ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, w', hw', hww'⟩ := hγ
    obtain ⟨n, hn⟩ := Quotient.exact hww'
    have hng : (n : G) * g ∈ N := hWN ⟨w', ⟨w, hw, (mul_smul _ _ _).trans hn⟩, hw'⟩
    exact (QuotientGroup.eq_one_iff g).2 ((N.mul_mem_cancel_left n.property).1 hng)

/-- **The quotient by a subgroup covers the full quotient.** Let `G` act properly on `X`, and let
`H` be a subgroup containing the stabilizers of all points, whose normal core is open; for instance
an open subgroup of finite index (`OpenSubgroup.isOpen_normalCore`). Then the projection
`X ⧸ H → X ⧸ G` is a covering map. -/
theorem isCoveringMap_map_of_le_orbitRel_subgroup_le {H : Subgroup G}
    (hH : IsOpen (H.normalCore : Set G)) (hstab : ∀ x : X, stabilizer G x ≤ H) :
    IsCoveringMap (Setoid.map_of_le (orbitRel_subgroup_le (α := X) H)) := by
  have hcore := MulAction.forall_stabilizer_le_normalCore_iff.2 hstab
  let q := Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le (X := X) H.normalCore_le)
  refine (isQuotientCoveringMap_map_of_le_orbitRel_subgroup_le X hH hcore).isCoveringMap_of_comp
    (H := H.map (QuotientGroup.mk' H.normalCore)) (qH := q)
    (.subgroup (isQuotientCoveringMap_map_of_le_orbitRel_subgroup_le X hH hcore)
      (.of_comp continuous_quot_mk (continuous_map_of_le _) isQuotientMap_quot_mk)
      fun {p₁ p₂} ↦ ?_) ?_
  · induction p₁ using Quotient.inductionOn with | h x => ?_
    induction p₂ using Quotient.inductionOn with | h y => ?_
    -- Again `[h] • [y]` is the orbit of `h • y` by definition.
    refine Quotient.eq.trans ⟨fun ⟨h, hh⟩ ↦ ⟨⟨h, h, h.property, rfl⟩, congrArg _ hh⟩, ?_⟩
    rintro ⟨⟨_, h, hh, rfl⟩, hγ⟩
    obtain ⟨n, hn⟩ := Quotient.exact hγ
    refine ⟨⟨(n : G)⁻¹ * h, H.mul_mem (H.inv_mem (H.normalCore_le n.property)) hh⟩, ?_⟩
    simpa [Subgroup.smul_def, mul_smul, inv_smul_eq_iff] using hn.symm
  · refine Quotient.mk_surjective.injective_comp_right ?_
    simp only [q, Function.comp_assoc, Setoid.map_of_le_comp_mk]

end Subgroup

section Levels

variable {G X : Type*} [Group G] [MulAction G X] {H K : Subgroup G}

/-- **The projection between two levels is a finite cover.** Let `H ≤ K` be subgroups of `G`, with
`H` open and of finite index in `K`. If `K` acts properly on `X` and `H` contains the stabilizers in
`K` of all points, then the projection `X ⧸ H → X ⧸ K` is a finite cover. -/
theorem isFiniteCover_map_of_le_orbitRel [TopologicalSpace G] [SeparatelyContinuousMul G]
    [TopologicalSpace X] [ProperSMul K X] [H.IsFiniteRelIndex K] (hHK : H ≤ K)
    (hH : IsOpen (H : Set G)) (hstab : ∀ x : X, stabilizer K x ≤ H.subgroupOf K) :
    IsFiniteCover (Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le (X := X) hHK)) where
  isCoveringMap := by
    have := K.toSubmonoid.separatelyContinuousMul
    have hcover := isCoveringMap_map_of_le_orbitRel_subgroup_le X
      (OpenSubgroup.isOpen_normalCore ⟨H.subgroupOf K, Subgroup.subgroupOf_isOpen K H hH⟩) hstab
    -- The groups `H` and `H.subgroupOf K` have the same orbits.
    have horbit : orbitRel (H.subgroupOf K) X = orbitRel H X := by
      rw [orbitRel_subgroupOf, inf_eq_left.2 hHK]
    have key (s : Setoid X) (hs : s ≤ orbitRel K X) (h : orbitRel (H.subgroupOf K) X = s) :
        IsCoveringMap (Setoid.map_of_le hs) := by
      subst h
      exact hcover
    exact key _ _ horbit
  surjective := Setoid.map_of_le_surjective _
  finite_fiber q := Set.finite_coe_iff.mp (finite_fiber_orbitRel_map_of_isFiniteRelIndex hHK q)

end Levels

end TauCeti
