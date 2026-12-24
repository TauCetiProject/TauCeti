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
is a torsor over `X ⧸ G` for the group `G ⧸ N`. The step from normal to general subgroups `H` of `G`
goes through the normal core `N` of `H`, which has to be open: then `X ⧸ N` is a torsor over `X ⧸ G`
for `G ⧸ N`, of which `X ⧸ H` is an intermediate quotient. The normal core is open when `H` is open
and of finite index and the multiplication of `G` is separately continuous
(`OpenSubgroup.isOpen_normalCore`).

For subgroups `H ≤ K` of `G` only the action of `K` matters, and openness, normality and finite
index are those of `H` in `K`: the orbit spaces of `H` and of `H.subgroupOf K` are the same
(`TauCeti.MulAction.orbitRelQuotientSubgroupOfHomeomorph`).

The condition on stabilizers cannot be dropped. For the sign action of `{1, -1}` on `ℝ` and the
trivial subgroup, the projection `ℝ → ℝ ⧸ {1, -1}` is not a covering map at the fixed point `0`.

## Main results

* `TauCeti.isQuotientCoveringMap_map_of_le_orbitRel_subgroup_le`: for a proper action of `G` and an
  open normal subgroup `N` containing all stabilizers, `X ⧸ N → X ⧸ G` is a torsor for `G ⧸ N`.
* `TauCeti.isCoveringMap_map_of_le_orbitRel_subgroup_le`: for a proper action of `G` and a subgroup
  `H` with open normal core containing all stabilizers, `X ⧸ H → X ⧸ G` is a covering map.
* `TauCeti.isQuotientCoveringMap_map_of_le_orbitRel`, `TauCeti.isFiniteCover_map_of_le_orbitRel`:
  the versions for subgroups `H ≤ K` of `G`: a torsor for `K ⧸ H` when `H` is open and normal in
  `K`, and a finite cover when `H` is open and of finite index in `K` and the multiplication of `K`
  is separately continuous.
-/

public section

open MulAction Topology
open scoped Pointwise

namespace TauCeti

section Subgroup

variable {G : Type*} (X : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ProperSMul G X]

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
    have key (p : MulAction.orbitRel.Quotient N X) :
        Setoid.map_of_le (orbitRel_subgroup_le N) p =
          N.orbitRelQuotientEquiv (Quotient.mk'' p) := by
      induction p using Quotient.inductionOn with
      | h x => exact (Setoid.map_of_le_mk _ x).trans (N.orbitRelQuotientEquiv_mk x).symm
    rw [key, key, EmbeddingLike.apply_eq_iff_eq, Quotient.eq'', orbitRel_apply]
  disjoint q := by
    induction q using Quotient.inductionOn with | h x => ?_
    obtain ⟨W, hW, hWN⟩ := ProperSMul.mem_nhdsSet_stabilizer_iff.1 (hN.mem_nhdsSet.2 (hstab x))
    refine ⟨_, MulAction.isOpenQuotientMap_quotientMk.isOpenMap.image_mem_nhds hW, fun γ hγ ↦ ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective γ
    obtain ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, w', hw', hww'⟩ := hγ
    obtain ⟨n, hn⟩ := Quotient.exact (hww'.trans (MulAction.orbitRel.Quotient.mk_smul_mk N g w))
    have hng : (n : G) * g ∈ N :=
      hWN ⟨w', ⟨w, hw, by simpa [mul_smul, Subgroup.smul_def] using hn⟩, hw'⟩
    exact (QuotientGroup.eq_one_iff g).2 ((N.mul_mem_cancel_left n.property).1 hng)

/-- **The quotient by a subgroup covers the full quotient.** Let `G` act properly on `X`, and let
`H` be a subgroup containing the stabilizers of all points, whose normal core is open; for instance
an open subgroup of finite index, if the multiplication of `G` is separately continuous
(`OpenSubgroup.isOpen_normalCore`). Then the projection `X ⧸ H → X ⧸ G` is a covering map. -/
theorem isCoveringMap_map_of_le_orbitRel_subgroup_le {H : Subgroup G}
    (hH : IsOpen (H.normalCore : Set G)) (hstab : ∀ x : X, stabilizer G x ≤ H) :
    IsCoveringMap (Setoid.map_of_le (orbitRel_subgroup_le (α := X) H)) := by
  have hcore (x : X) : stabilizer G x ≤ H.normalCore :=
    MulAction.stabilizer_le_normalCore_iff.2 fun g ↦ hstab (g • x)
  let q := Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le (X := X) H.normalCore_le)
  refine (isQuotientCoveringMap_map_of_le_orbitRel_subgroup_le X hH hcore).isCoveringMap_of_comp
    (H := H.map (QuotientGroup.mk' H.normalCore)) (qH := q)
    (.subgroup (isQuotientCoveringMap_map_of_le_orbitRel_subgroup_le X hH hcore)
      (.of_comp continuous_quot_mk (continuous_map_of_le _) isQuotientMap_quot_mk)
      fun {p₁ p₂} ↦ ?_) ?_
  · induction p₁ using Quotient.inductionOn with | h x => ?_
    induction p₂ using Quotient.inductionOn with | h y => ?_
    simp only [q, Setoid.map_of_le_mk]
    exact Quotient.eq.trans (Subgroup.mk_mem_orbit_map_mk'_iff H.normalCore_le).symm
  · refine Quotient.mk_surjective.injective_comp_right ?_
    simp only [q, Function.comp_assoc, Setoid.map_of_le_comp_mk]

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
  let e := MulAction.orbitRelQuotientSubgroupOfHomeomorph (X := X) hHK
  -- The action of `K ⧸ H` on `X ⧸ H` is the one transported along `e` from the orbit space of
  -- `H.subgroupOf K`: both translate representatives.
  have hact : MulAction.orbitRelQuotientSubgroupOfMulAction hHK =
      e.symm.toEquiv.mulAction (K ⧸ H.subgroupOf K) := by
    ext γ q
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective γ
    induction q using Quotient.inductionOn with | h x => ?_
    refine (MulAction.orbitRelQuotientSubgroupOf_smul_mk hHK k x).trans (.symm ?_)
    refine (Equiv.smul_def e.symm.toEquiv (k : K ⧸ H.subgroupOf K) (Quotient.mk'' x)).trans ?_
    simp only [e, Homeomorph.coe_toEquiv, Homeomorph.coe_symm_toEquiv, Homeomorph.symm_symm,
      MulAction.orbitRelQuotientSubgroupOfHomeomorph_symm_mk,
      MulAction.orbitRelQuotientSubgroupOfHomeomorph_mk, MulAction.orbitRel.Quotient.mk_smul_mk]
  rw [hact, ← MulAction.map_of_le_comp_orbitRelQuotientSubgroupOfEquiv_symm hHK,
    ← MulAction.coe_orbitRelQuotientSubgroupOfHomeomorph_symm]
  exact (isQuotientCoveringMap_map_of_le_orbitRel_subgroup_le X hH hstab).comp_homeomorph e.symm

/-- **The projection to the orbit space of a larger subgroup is a finite cover.** Let `H ≤ K` be
subgroups of `G`, with `H` open and of finite index in `K`, where the multiplication of `K` is
separately continuous. If `K` acts properly on `X` and `H` contains the stabilizers in `K` of all
points, then the projection `X ⧸ H → X ⧸ K` is a finite cover. -/
theorem isFiniteCover_map_of_le_orbitRel [SeparatelyContinuousMul K] [H.IsFiniteRelIndex K]
    (hHK : H ≤ K) (hH : IsOpen (H.subgroupOf K : Set K))
    (hstab : ∀ x : X, stabilizer K x ≤ H.subgroupOf K) :
    IsFiniteCover (Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le (X := X) hHK)) where
  isCoveringMap := by
    rw [← MulAction.map_of_le_comp_orbitRelQuotientSubgroupOfEquiv_symm hHK,
      ← MulAction.coe_orbitRelQuotientSubgroupOfHomeomorph_symm]
    exact (isCoveringMap_map_of_le_orbitRel_subgroup_le X
      (OpenSubgroup.isOpen_normalCore ⟨H.subgroupOf K, hH⟩) hstab).comp_homeomorph _
  surjective := Setoid.map_of_le_surjective _
  finite_fiber q := Set.finite_coe_iff.mp (finite_fiber_orbitRel_map_of_isFiniteRelIndex hHK q)

end Levels

end TauCeti
