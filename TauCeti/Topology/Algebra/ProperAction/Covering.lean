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
import TauCeti.Topology.Covering.BalancedProduct.Basic
import TauCeti.Topology.Covering.Proper
import TauCeti.Topology.IsLocalHomeomorph.Basic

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

For subgroups `H ≤ K` of `G` only the action of `K` matters, and openness, normality and finite
index are those of `H` in `K`: the orbit spaces of `H` and of `H.subgroupOf K` are the same
(`TauCeti.MulAction.orbitRelQuotientSubgroupOfHomeomorph`).

The condition on stabilizers cannot be dropped. For the sign action of `{1, -1}` on `ℝ` and the
trivial subgroup, the projection `ℝ → ℝ ⧸ {1, -1}` is not a covering map at the fixed point `0`.

The second kind of map is the map `X ⧸ G → Y ⧸ G` induced by a `G`-equivariant map `φ : X → Y`. It
is proper when `φ` is (`MulActionHom.isProperMap_orbitRelQuotientMap`). Let `G` act on `X` by
homeomorphisms, and let `Y → Y ⧸ G` be a quotient covering map, for instance for a free properly
discontinuous action on a locally compact Hausdorff space. Then the induced map is a local
homeomorphism when `φ` is. If moreover `X` is Hausdorff, it is a covering map when `φ` is a proper
local homeomorphism.

## Main results

* `TauCeti.isQuotientCoveringMap_map_of_le_orbitRel_subgroup_le`: for a proper action of `G` and an
  open normal subgroup `N` containing all stabilizers, `X ⧸ N → X ⧸ G` is a torsor for `G ⧸ N`.
* `TauCeti.isCoveringMap_map_of_le_orbitRel_subgroup_le`: for a proper action of `G` and a subgroup
  `H` with open normal core containing all stabilizers, `X ⧸ H → X ⧸ G` is a covering map.
* `TauCeti.isQuotientCoveringMap_map_of_le_orbitRel`, `TauCeti.isFiniteCover_map_of_le_orbitRel`:
  the versions for subgroups `H ≤ K` of `G`: a torsor for `K ⧸ H` when `H` is open and normal in
  `K`, and a finite cover when `H` is open and of finite index in `K`.
* `MulActionHom.isLocalHomeomorph_orbitRelQuotientMap`,
  `MulActionHom.isCoveringMap_orbitRelQuotientMap`: if `Y → Y ⧸ G` is a quotient covering map, an
  equivariant local homeomorphism `X → Y` descends to a local homeomorphism of orbit spaces, and to a
  covering map if it is proper and `X` is Hausdorff.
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
    exact Subgroup.map_of_le_eq_map_of_le_iff_mem_orbit N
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
an open subgroup of finite index (`ProperSMul.isOpen_normalCore_of_stabilizer_le`). Then the
projection `X ⧸ H → X ⧸ G` is a covering map. -/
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

namespace MulActionHom

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y] [TopologicalSpace X]
  [TopologicalSpace Y] [ContinuousConstSMul G X]

/-- **Equivariant local homeomorphisms descend to orbit spaces.** Let `G` act on `X` by
homeomorphisms, and let the projection `Y → Y ⧸ G` be a quotient covering map, for instance for a
free properly discontinuous action on a locally compact Hausdorff space. Then a `G`-equivariant
local homeomorphism `X → Y` induces a local homeomorphism `X ⧸ G → Y ⧸ G`. -/
@[to_additive /-- **Equivariant local homeomorphisms descend to orbit spaces.** Let `G` act on `X` by
homeomorphisms, and let the projection `Y → Y ⧸ G` be a quotient covering map, for instance for a
free properly discontinuous action on a locally compact Hausdorff space. Then a `G`-equivariant
local homeomorphism `X → Y` induces a local homeomorphism `X ⧸ G → Y ⧸ G`. -/]
theorem isLocalHomeomorph_orbitRelQuotientMap (φ : X →[G] Y) (hφ : IsLocalHomeomorph φ)
    (hY : IsQuotientCoveringMap (Quotient.mk (orbitRel G Y)) G) :
    IsLocalHomeomorph φ.orbitRelQuotientMap := by
  -- The projection `X → X ⧸ G` is a covering map: neighbourhoods in `Y` which are disjoint from
  -- their translates pull back to `X`.
  have hX : IsQuotientCoveringMap (Quotient.mk (orbitRel G X)) G := by
    refine TauCeti.isQuotientCoveringMap_quotientMk_of_smul_disjoint fun x ↦ ?_
    obtain ⟨U, hU, h⟩ := hY.disjoint (φ x)
    refine ⟨φ ⁻¹' U, hφ.continuous.continuousAt hU, fun g hg ↦ h g ?_⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hgy⟩ := hg
    exact ⟨_, ⟨φ y, hy, rfl⟩, by simpa using hgy⟩
  refine .of_comp_of_surjective (f := Quotient.mk (orbitRel G X)) ?_ hX.isLocalHomeomorph
    Quotient.mk_surjective
  rw [φ.orbitRelQuotientMap_comp_mk]
  exact hY.isLocalHomeomorph.comp hφ

/-- **Proper equivariant local homeomorphisms descend to covering maps of orbit spaces.** Let `G`
act on a Hausdorff space `X` by homeomorphisms, and let the projection `Y → Y ⧸ G` be a quotient
covering map, for instance for a free properly discontinuous action on a locally compact Hausdorff
space. Then a `G`-equivariant proper local homeomorphism `X → Y` induces a covering map
`X ⧸ G → Y ⧸ G`. -/
@[to_additive /-- **Proper equivariant local homeomorphisms descend to covering maps of orbit
spaces.** Let `G` act on a Hausdorff space `X` by homeomorphisms, and let the projection
`Y → Y ⧸ G` be a quotient covering map, for instance for a free properly discontinuous action on a
locally compact Hausdorff space. Then a `G`-equivariant proper local homeomorphism `X → Y` induces a
covering map `X ⧸ G → Y ⧸ G`. -/]
theorem isCoveringMap_orbitRelQuotientMap [T2Space X] (φ : X →[G] Y) (hφ : IsLocalHomeomorph φ)
    (hφp : IsProperMap φ) (hY : IsQuotientCoveringMap (Quotient.mk (orbitRel G Y)) G) :
    IsCoveringMap φ.orbitRelQuotientMap := by
  refine Quotient.mk_surjective.forall.2 fun y ↦ ?_
  obtain ⟨V, hV, hdisj⟩ := hY.disjoint y
  obtain ⟨U, hUV, hU, hyU⟩ := mem_nhds_iff.1 hV
  have hW : IsOpen (Quotient.mk (orbitRel G Y) '' U) := hY.isOpenQuotientMap.isOpenMap U hU
  -- Over the image of `U` the orbit space of `X` is the Hausdorff space `φ⁻¹(U)`.
  have he := (hU.preimage hφ.continuous).isOpenEmbedding_quotientMk_domRestrict_of_disjoint_smul
    (G := G) fun g hg ↦ by
      by_contra h
      obtain ⟨_, ⟨x, hx, rfl⟩, hgx⟩ := Set.not_disjoint_iff_nonempty_inter.1 h
      exact hg (hdisj g ⟨_, ⟨φ x, hUV hx, rfl⟩, by simpa using hUV hgx⟩)
  have : T2Space (φ.orbitRelQuotientMap ⁻¹' (Quotient.mk (orbitRel G Y) '' U)) := by
    have hr : φ.orbitRelQuotientMap ⁻¹' (Quotient.mk (orbitRel G Y) '' U) =
        Set.range ((φ ⁻¹' U).domRestrict (Quotient.mk'' : X → orbitRel.Quotient G X)) := by
      rw [Set.range_domRestrict]
      refine Set.Subset.antisymm (Quotient.mk_surjective.forall.2 fun x ↦ ?_) ?_
      · rintro ⟨u, hu, hux⟩
        obtain ⟨g, rfl⟩ := orbitRel_apply.1 (Quotient.exact (hux.trans (φ.orbitRelQuotientMap_mk x)))
        exact ⟨g • x, by simpa using hu, orbitRel.Quotient.quotient_smul_eq⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨φ x, hx, (φ.orbitRelQuotientMap_mk x).symm⟩
    exact hr ▸ he.isEmbedding.toHomeomorph.t2Space
  have hS := hW.preimage (φ.continuous_orbitRelQuotientMap hφ.continuous)
  have hp := (φ.isProperMap_orbitRelQuotientMap hφp Function.surjective_id).restrictPreimage
    (Quotient.mk (orbitRel G Y) '' U)
  have hl : IsLocalHomeomorph
      ((Quotient.mk (orbitRel G Y) '' U).restrictPreimage φ.orbitRelQuotientMap) :=
    .of_comp (g := Subtype.val) ((φ.isLocalHomeomorph_orbitRelQuotientMap hφ hY).comp
      hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      hW.isOpenEmbedding_subtypeVal.isLocalHomeomorph hp.continuous
  exact IsCoveringMapOn.of_isCoveringMap_restrictPreimage _ hW hS (hl.isCoveringMap_of_isProperMap hp)
    _ ⟨y, hyU, rfl⟩

end MulActionHom
