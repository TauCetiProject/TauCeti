/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
is a torsor over `X ⧸ G` for the group `G ⧸ N`. The step from normal to general subgroups `H` of `G`
goes through the normal core `N` of `H`, which has to be open: then `X ⧸ N` is a torsor over `X ⧸ G`
for `G ⧸ N`, of which `X ⧸ H` is an intermediate quotient. The normal core is open when `H` is open
and of finite index (`ProperSMul.isOpen_normalCore_of_stabilizer_le`). The multiplication of `G` is
not assumed to be continuous.

Properness only serves to find, for every point of `X`, a neighbourhood `W` such that `g W` meets
`W` only for `g ∈ N`. Both results are first shown under this condition, for an action by
homeomorphisms of a group without topology.

For subgroups `H ≤ K` of `G` only the action of `K` matters, and openness, normality and finite
index are those of `H` in `K`: the orbit spaces of `H` and of `H.subgroupOf K` are the same
(`TauCeti.MulAction.orbitRelQuotientSubgroupOfHomeomorph`).

The condition on stabilizers cannot be dropped. For the sign action of `{1, -1}` on `ℝ` and the
trivial subgroup, the projection `ℝ → ℝ ⧸ {1, -1}` is not a covering map at the fixed point `0`.

## Main results

* `TauCeti.isQuotientCoveringMap_map_of_le_orbitRel_subgroup_le_of_exists_mem_nhds`,
  `TauCeti.isCoveringMap_map_of_le_orbitRel_subgroup_le_of_exists_mem_nhds`: for an action by
  homeomorphisms and neighbourhoods `W` as above, `X ⧸ N → X ⧸ G` is a torsor for `G ⧸ N` if `N` is
  normal, and `X ⧸ H → X ⧸ G` is a covering map if `N` is the normal core of `H`.
* `TauCeti.isQuotientCoveringMap_map_of_le_orbitRel_subgroup_le`: for a proper action of `G` and an
  open normal subgroup `N` containing all stabilizers, `X ⧸ N → X ⧸ G` is a torsor for `G ⧸ N`.
* `TauCeti.isCoveringMap_map_of_le_orbitRel_subgroup_le`: for a proper action of `G` and a subgroup
  `H` with open normal core containing all stabilizers, `X ⧸ H → X ⧸ G` is a covering map.
* `TauCeti.isQuotientCoveringMap_map_of_le_orbitRel`, `TauCeti.isFiniteCover_map_of_le_orbitRel`:
  the versions for subgroups `H ≤ K` of `G`: a torsor for `K ⧸ H` when `H` is open and normal in
  `K`, and a finite cover when `H` is open and of finite index in `K`.
-/

public section

open MulAction Topology
open scoped Pointwise

namespace TauCeti

section Subgroup

variable {G : Type*} (X : Type*) [Group G] [TopologicalSpace X] [MulAction G X]

section ContinuousConstSMul

variable [ContinuousConstSMul G X]

/-- **The quotient by a normal subgroup is a torsor over the full quotient.** Let `G` act on `X` by
homeomorphisms, and let `N` be a normal subgroup such that every point of `X` has a neighbourhood
which only the elements of `N` move to meet itself. Then the projection `X ⧸ N → X ⧸ G` is a
quotient covering map for the residual action of `G ⧸ N`. There is no topology on `G`. -/
theorem isQuotientCoveringMap_map_of_le_orbitRel_subgroup_le_of_exists_mem_nhds {N : Subgroup G}
    [N.Normal] (hN : ∀ x : X, ∃ W ∈ 𝓝 x, ∀ g : G, ((g • ·) '' W ∩ W).Nonempty → g ∈ N) :
    IsQuotientCoveringMap (Setoid.map_of_le (orbitRel_subgroup_le (α := X) N)) (G ⧸ N) where
  toIsQuotientMap := .of_comp continuous_quot_mk (continuous_map_of_le _) isQuotientMap_quot_mk
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit {p q} := by
    exact Subgroup.map_of_le_eq_map_of_le_iff_mem_orbit N
  disjoint q := by
    induction q using Quotient.inductionOn with | h x => ?_
    obtain ⟨W, hW, hWN⟩ := hN x
    have : ContinuousConstSMul N X := ⟨fun n ↦ continuous_const_smul (n : G)⟩
    refine ⟨_, MulAction.isOpenQuotientMap_quotientMk.isOpenMap.image_mem_nhds hW, fun γ hγ ↦ ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective γ
    obtain ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, w', hw', hww'⟩ := hγ
    obtain ⟨n, hn⟩ := Quotient.exact (hww'.trans (MulAction.orbitRel.Quotient.mk_smul_mk N g w))
    have hng : (n : G) * g ∈ N :=
      hWN _ ⟨w', ⟨w, hw, by simpa [mul_smul, Subgroup.smul_def] using hn⟩, hw'⟩
    exact (QuotientGroup.eq_one_iff g).2 ((N.mul_mem_cancel_left n.property).1 hng)

/-- **The quotient by a subgroup covers the full quotient.** Let `G` act on `X` by homeomorphisms,
and let `H` be a subgroup such that every point of `X` has a neighbourhood which only the elements
of the normal core of `H` move to meet itself. Then the projection `X ⧸ H → X ⧸ G` is a covering
map. There is no topology on `G`. -/
theorem isCoveringMap_map_of_le_orbitRel_subgroup_le_of_exists_mem_nhds {H : Subgroup G}
    (hH : ∀ x : X, ∃ W ∈ 𝓝 x, ∀ g : G, ((g • ·) '' W ∩ W).Nonempty → g ∈ H.normalCore) :
    IsCoveringMap (Setoid.map_of_le (orbitRel_subgroup_le (α := X) H)) := by
  let q := Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le (X := X) H.normalCore_le)
  have hN := isQuotientCoveringMap_map_of_le_orbitRel_subgroup_le_of_exists_mem_nhds X hH
  refine hN.isCoveringMap_of_comp (H := H.map (QuotientGroup.mk' H.normalCore)) (qH := q)
    (hN.subgroup (.of_comp continuous_quot_mk (continuous_map_of_le _) isQuotientMap_quot_mk)
      fun {p₁ p₂} ↦ ?_) ?_
  · induction p₁ using Quotient.inductionOn with | h x => ?_
    induction p₂ using Quotient.inductionOn with | h y => ?_
    simp only [q, Setoid.map_of_le_mk]
    exact Quotient.eq.trans (Subgroup.mk_mem_orbit_map_mk'_iff H.normalCore_le).symm
  · refine Quotient.mk_surjective.injective_comp_right ?_
    simp only [q, Function.comp_assoc, Setoid.map_of_le_comp_mk]

end ContinuousConstSMul

variable [TopologicalSpace G] [ProperSMul G X]

/-- **The quotient by a normal subgroup is a torsor over the full quotient.** Let `G` act properly
on `X`, and let `N` be an open normal subgroup containing the stabilizers of all points. Then the
projection `X ⧸ N → X ⧸ G` is a quotient covering map for the residual action of `G ⧸ N`. The index
of `N` may be infinite. -/
theorem isQuotientCoveringMap_map_of_le_orbitRel_subgroup_le {N : Subgroup G} [N.Normal]
    (hN : IsOpen (N : Set G)) (hstab : ∀ x : X, stabilizer G x ≤ N) :
    IsQuotientCoveringMap (Setoid.map_of_le (orbitRel_subgroup_le (α := X) N)) (G ⧸ N) :=
  isQuotientCoveringMap_map_of_le_orbitRel_subgroup_le_of_exists_mem_nhds X fun x ↦
    ProperSMul.mem_nhdsSet_stabilizer_iff.1 (hN.mem_nhdsSet.2 (hstab x))

/-- **The quotient by a subgroup covers the full quotient.** Let `G` act properly on `X`, and let
`H` be a subgroup containing the stabilizers of all points, whose normal core is open; for instance
an open subgroup of finite index (`ProperSMul.isOpen_normalCore_of_stabilizer_le`). Then the
projection `X ⧸ H → X ⧸ G` is a covering map. -/
theorem isCoveringMap_map_of_le_orbitRel_subgroup_le {H : Subgroup G}
    (hH : IsOpen (H.normalCore : Set G)) (hstab : ∀ x : X, stabilizer G x ≤ H) :
    IsCoveringMap (Setoid.map_of_le (orbitRel_subgroup_le (α := X) H)) :=
  isCoveringMap_map_of_le_orbitRel_subgroup_le_of_exists_mem_nhds X fun x ↦
    ProperSMul.mem_nhdsSet_stabilizer_iff.1 <| hH.mem_nhdsSet.2 <|
      MulAction.stabilizer_le_normalCore_iff.2 fun g ↦ hstab (g • x)

end Subgroup

section Levels

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {H K : Subgroup G}

variable [TopologicalSpace G] [ProperSMul K X]

/-- **The projection `X ⧸ H → X ⧸ K` is a `K ⧸ H`-torsor when `H` is normal in `K`.** Let `H ≤ K` be
subgroups of `G`, with `H` normal and open in `K`. If `K` acts properly on `X` and `H` contains the
stabilizers in `K` of all points, then the projection `X ⧸ H → X ⧸ K` is a quotient covering map for
the action of `K ⧸ H` which translates representatives
(`TauCeti.MulAction.orbitRelQuotientSubgroupOf_smul_mk`). The index of `H` in `K` may be
infinite. -/
theorem isQuotientCoveringMap_map_of_le_orbitRel [(H.subgroupOf K).Normal] (hHK : H ≤ K)
    (hH : IsOpen (H.subgroupOf K : Set K)) (hstab : ∀ x : X, stabilizer K x ≤ H.subgroupOf K) :
    letI := MulAction.orbitRelQuotientSubgroupOfMulAction (X := X) hHK
    IsQuotientCoveringMap
      (Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le (X := X) hHK))
      (K ⧸ H.subgroupOf K) := by
  let := MulAction.orbitRelQuotientSubgroupOfMulAction (X := X) hHK
  refine (isQuotientCoveringMap_iff_isCoveringMap_and _ _).mpr
    ⟨?_, Setoid.map_of_le_surjective _, ?_,
      MulAction.isCancelSMul_orbitRelQuotientSubgroupOf hHK hstab,
      MulAction.map_of_le_eq_map_of_le_iff_mem_orbit hHK⟩
  · rw [← MulAction.map_of_le_comp_orbitRelQuotientSubgroupOfEquiv_symm hHK,
      ← MulAction.coe_orbitRelQuotientSubgroupOfHomeomorph_symm]
    exact (isQuotientCoveringMap_map_of_le_orbitRel_subgroup_le X hH hstab).isCoveringMap
      |>.comp_homeomorph _
  · let e := MulAction.orbitRelQuotientSubgroupOfHomeomorph (X := X) hHK
    refine e.symm.isInducing.continuousConstSMul id ?_
    intro γ q
    rw [e.symm_apply_eq]
    simpa only [e, id_eq, MulAction.coe_orbitRelQuotientSubgroupOfHomeomorph,
      MulAction.coe_orbitRelQuotientSubgroupOfHomeomorph_symm, Equiv.apply_symm_apply]
      using (MulAction.orbitRelQuotientSubgroupOfEquiv_smul hHK γ (e.symm q)).symm

/-- **The projection to the orbit space of a larger subgroup is a finite cover.** Let `H ≤ K` be
subgroups of `G`, with `H` open and of finite index in `K`. If `K` acts properly on `X` and `H`
contains the stabilizers in `K` of all points, then the projection `X ⧸ H → X ⧸ K` is a finite
cover. -/
theorem isFiniteCover_map_of_le_orbitRel [H.IsFiniteRelIndex K] (hHK : H ≤ K)
    (hH : IsOpen (H.subgroupOf K : Set K)) (hstab : ∀ x : X, stabilizer K x ≤ H.subgroupOf K) :
    IsFiniteCover (Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le (X := X) hHK)) where
  isCoveringMap := by
    rcases isEmpty_or_nonempty X with _ | ⟨⟨x⟩⟩
    · exact fun q ↦ isEmptyElim q
    rw [← MulAction.map_of_le_comp_orbitRelQuotientSubgroupOfEquiv_symm hHK,
      ← MulAction.coe_orbitRelQuotientSubgroupOfHomeomorph_symm]
    exact (isCoveringMap_map_of_le_orbitRel_subgroup_le X
      (ProperSMul.isOpen_normalCore_of_stabilizer_le hH (hstab x)) hstab).comp_homeomorph _
  surjective := Setoid.map_of_le_surjective _
  finite_fiber q := Set.finite_coe_iff.mp (finite_fiber_orbitRel_map_of_isFiniteRelIndex hHK q)

end Levels

end TauCeti
