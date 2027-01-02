/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.IsLocalHomeomorph
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.Pointwise
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.ProperAction.Covering
import TauCeti.Topology.Homotopy.Covering

/-!
# Coset spaces of a subgroup open in a larger subgroup

Let `G` be a topological group and `H ≤ K` subgroups of `G` such that `H` is open in `K`, for
instance the identity component of a closed subgroup `K` of a Lie group, or any subgroup of a
discrete `K`. This file shows that the projection `p : G ⧸ H → G ⧸ K`, `[g] ↦ [g]`, is a local
homeomorphism (`Subgroup.isLocalHomeomorph_quotientMapOfLE`). Choose a neighbourhood `V` of `1`
with `V⁻¹ V ∩ K ⊆ H`; then `p` is injective on the open image of `g V` in `G ⧸ H`, since two of its
points `[g v]` and `[g v']` with the same image in `G ⧸ K` differ by `v⁻¹ v' ∈ K ∩ V⁻¹ V ⊆ H`. As
`p` is moreover open and continuous, it is a local homeomorphism. Its fibres are the cosets of
`H` in `K`, which are discrete.

When `G ⧸ H` is compact and `K` is closed, both coset spaces are Hausdorff, and a local
homeomorphism from a compact Hausdorff space to a Hausdorff space is a covering map (Mathlib's
`isLocalHomeomorph_iff_isCoveringMap`), so `p` is a covering map
(`Subgroup.isCoveringMap_quotientMapOfLE`). Its typical use is the comparison of coset spaces: if
moreover `G ⧸ H` is path-connected and `G ⧸ K` is simply connected, then the covering `p` is
injective (`IsCoveringMap.injective`), so `H = K`
(`Subgroup.eq_of_isOpen_subgroupOf_of_simplyConnectedSpace`). For instance, a maximal torus `T`
of a compact connected Lie group `G` is open in its centralizer `C`, as both have the Lie algebra of
`T`, and `G ⧸ C` is a simply connected coadjoint orbit, so `T = C`.

## Main results

* `Subgroup.isLocalHomeomorph_quotientMapOfLE`: for `H ≤ K` with `H` open in `K`, the projection
  `G ⧸ H → G ⧸ K` is a local homeomorphism.
* `Subgroup.isCoveringMap_quotientMapOfLE`: if moreover `K` is closed and `G ⧸ H` is compact, it is
  a covering map.
* `Subgroup.eq_of_isOpen_subgroupOf_of_simplyConnectedSpace`: if moreover `G ⧸ H` is
  path-connected and `G ⧸ K` is simply connected, then `H = K`.
* `Subgroup.isCoveringMap_quotientMapOfLE_of_isOpen_normalCore`: for `H ≤ K`, the projection
  `G ⧸ H → G ⧸ K` is also a covering map if the normal core of `H` in `K` is open in `K`, for
  instance if `H` is open and of finite index in `K`.
* `Subgroup.exists_isOpen_inv_mul_mem`: for a subgroup `N` open in `K` there is an open `V ∋ 1` in
  `G` with `V⁻¹ V ∩ K ⊆ N`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press 2002, Section 1.3 (covering spaces
  and the lifting criterion).
-/

public section

open Topology TauCeti

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H K : Subgroup G}

/-- For an open subgroup `N` of a subgroup `K` of `G` there is an open `V ∋ 1` in `G` such that
`V⁻¹ V` meets `K` only inside `N`. -/
@[to_additive /-- For an open additive subgroup `N` of an additive subgroup `K` of `G` there is an
open `V ∋ 0` in `G` such that `-V + V` meets `K` only inside `N`. -/]
theorem exists_isOpen_inv_mul_mem {N : Subgroup K} (hN : IsOpen (N : Set K)) :
    ∃ V : Set G, IsOpen V ∧ 1 ∈ V ∧ ∀ v ∈ V, ∀ w ∈ V, ∀ hk : v⁻¹ * w ∈ K, (⟨_, hk⟩ : K) ∈ N := by
  have h1 := hN.mem_nhds N.one_mem
  rw [nhds_subtype_eq_comap] at h1
  obtain ⟨U, hU, hUN⟩ := h1
  obtain ⟨V, hVo, hV1, hVi, hVV⟩ := TauCeti.exists_open_nhds_one_inv_eq_mul_subset hU
  exact ⟨V, hVo, hV1, fun v hv w hw _ ↦
    hUN (hVV (Set.mul_mem_mul (hVi ▸ Set.inv_mem_inv.2 hv) hw))⟩

/-- **The projection to the coset space of a larger subgroup is a local homeomorphism** when the
smaller subgroup is open in the larger one: for `H ≤ K` with `H` open in `K`, the projection
`G ⧸ H → G ⧸ K`, `[g] ↦ [g]`, is a local homeomorphism. -/
@[to_additive /-- **The projection to the coset space of a larger additive subgroup is a local
homeomorphism** when the smaller subgroup is open in the larger one. -/]
theorem isLocalHomeomorph_quotientMapOfLE (h : H ≤ K)
    (hH : IsOpen (H.subgroupOf K : Set K)) : IsLocalHomeomorph (quotientMapOfLE h) := by
  obtain ⟨V, hVo, hV1, hVH⟩ := exists_isOpen_inv_mul_mem hH
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun x ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  -- The image `W` of `g V` in `G ⧸ H` is an open neighbourhood of `[g]` on which `p` is injective.
  set W : Set (G ⧸ H) := ((↑) : G → G ⧸ H) '' ((g * ·) '' V)
  have hWo : IsOpen W := QuotientGroup.isOpenMap_coe _ (isOpenMap_mul_left g _ hVo)
  have hgW : ((g : G) : G ⧸ H) ∈ W := ⟨g, ⟨1, hV1, mul_one g⟩, rfl⟩
  have hinj : W.InjOn (quotientMapOfLE h) := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ _ ⟨_, ⟨v', hv', rfl⟩, rfl⟩ he
    rw [quotientMapOfLE_apply_mk, quotientMapOfLE_apply_mk, QuotientGroup.eq] at he
    rw [QuotientGroup.eq]
    have hk : (g * v)⁻¹ * (g * v') = v⁻¹ * v' := by
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    simp only [hk] at he ⊢
    exact mem_subgroupOf.1 (hVH v hv v' hv' he)
  refine ⟨W, hWo.mem_nhds hgW, .of_continuous_injective_isOpenMap ?_ ?_ ?_⟩
  · exact (continuous_quotientMapOfLE h).comp continuous_subtypeVal
  · exact Set.injOn_iff_injective.mp hinj
  · -- `p` is open, since `p ∘ mk_H = mk_K` is open and `mk_H` is a continuous surjection.
    exact (IsOpenMap.of_comp QuotientGroup.continuous_mk QuotientGroup.mk_surjective
      (QuotientGroup.isOpenMap_coe (N := K))).domRestrict hWo

/-- **The projection to the coset space of a larger subgroup is a covering map** when the smaller
subgroup is open in the larger one, the larger one is closed and the smaller coset space is
compact: for `H ≤ K` with `H` open in the closed subgroup `K` and `G ⧸ H` compact, the projection
`G ⧸ H → G ⧸ K`, `[g] ↦ [g]`, is a covering map. -/
@[to_additive /-- **The projection to the coset space of a larger additive subgroup is a covering
map** when the smaller subgroup is open in the larger one, the larger one is closed and the smaller
coset space is compact. -/]
theorem isCoveringMap_quotientMapOfLE [CompactSpace (G ⧸ H)] (h : H ≤ K)
    (hK : IsClosed (K : Set G)) (hH : IsOpen (H.subgroupOf K : Set K)) :
    IsCoveringMap (quotientMapOfLE h) := by
  -- `H` is closed, which makes `G ⧸ H` Hausdorff (through `QuotientGroup.instT1Space`).
  have : IsClosed (H : Set G) := isClosed_of_isOpen_subgroupOf h hK hH
  exact isLocalHomeomorph_iff_isCoveringMap.mp (isLocalHomeomorph_quotientMapOfLE h hH)

/-- **The projection to the coset space of a larger subgroup is a covering map** when the normal
core of the smaller subgroup in the larger one is open in it: for `H ≤ K`, the projection
`G ⧸ H → G ⧸ K` is a covering map if `H` is open and normal in `K`, or if `H` is open and of finite
index in `K`. Neither subgroup needs to be closed. -/
theorem isCoveringMap_quotientMapOfLE_of_isOpen_normalCore (h : H ≤ K)
    (hH : IsOpen ((H.subgroupOf K).normalCore : Set K)) : IsCoveringMap (quotientMapOfLE h) := by
  obtain ⟨V, hVo, hV1, hVN⟩ := exists_isOpen_inv_mul_mem hH
  have hop : H.op ≤ K.op := op_le_op_iff.2 h
  -- `K` acts on `G` by right translations, and `k` moves `g V` to meet itself only if
  -- `k ∈ V⁻¹ V ∩ K`.
  have hcov : IsCoveringMap (Setoid.map_of_le
      (MulAction.orbitRel_subgroup_le (α := G) (H.op.subgroupOf K.op))) := by
    refine isCoveringMap_map_of_le_orbitRel_subgroup_le_of_exists_mem_nhds G fun g ↦
      ⟨(g * ·) '' V, (isOpenMap_mul_left g _ hVo).mem_nhds ⟨1, hV1, mul_one g⟩, ?_⟩
    rintro ⟨k, hk⟩ ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, w, hw, hvw⟩
    obtain rfl : k = MulOpposite.op (v⁻¹ * w) := by
      rw [eq_comm, ← MulOpposite.unop_inj, MulOpposite.unop_op, inv_mul_eq_iff_eq_mul]
      simpa [Subgroup.smul_def, mul_assoc] using hvw
    intro b
    have := hVN v hv w hw hk (⟨_, b.property⟩ : K)⁻¹
    simpa [mem_subgroupOf, mul_assoc] using this
  have hcomp := hcov.comp_homeomorph (MulAction.orbitRelQuotientSubgroupOfHomeomorph hop).symm
  rw [MulAction.coe_orbitRelQuotientSubgroupOfHomeomorph_symm,
    MulAction.map_of_le_comp_orbitRelQuotientSubgroupOfEquiv_symm hop] at hcomp
  -- By definition `G ⧸ H` is the orbit space `MulAction.orbitRel.Quotient H.op G`, and both
  -- projections send the class of `g` to the class of `g`.
  exact hcomp

/-- **The projection to the coset space of a larger additive subgroup is a covering map** when the
normal core of the smaller subgroup in the larger one is open in it, for instance when the smaller
subgroup is open and of finite index. Neither subgroup needs to be closed. -/
theorem _root_.AddSubgroup.isCoveringMap_quotientMapOfLE_of_isOpen_normalCore {G : Type*}
    [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] {H K : AddSubgroup G} (h : H ≤ K)
    (hH : IsOpen ((H.addSubgroupOf K).normalCore : Set K)) :
    IsCoveringMap (AddSubgroup.quotientMapOfLE h) :=
  Subgroup.isCoveringMap_quotientMapOfLE_of_isOpen_normalCore (G := Multiplicative G)
    (H := AddSubgroup.toSubgroup H) (K := AddSubgroup.toSubgroup K) h hH

/-- **A subgroup open in a larger subgroup with simply connected coset space is equal to it**,
when its own coset space is compact and path-connected: if `H ≤ K` with `H` open in the closed
subgroup `K`, `G ⧸ H` compact and path-connected and `G ⧸ K` simply connected, then `H = K`. The
covering map `G ⧸ H → G ⧸ K` then has a single sheet. -/
@[to_additive /-- **An additive subgroup open in a larger additive subgroup with simply connected
coset space is equal to it**, when its own coset space is compact and path-connected. -/]
theorem eq_of_isOpen_subgroupOf_of_simplyConnectedSpace [CompactSpace (G ⧸ H)]
    [PathConnectedSpace (G ⧸ H)] [SimplyConnectedSpace (G ⧸ K)] (h : H ≤ K)
    (hK : IsClosed (K : Set G)) (hH : IsOpen (H.subgroupOf K : Set K)) : H = K := by
  refine le_antisymm h fun k hk ↦ ?_
  -- The classes of `k` and `1` modulo `H` have the same image modulo `K`.
  have he : quotientMapOfLE h (k : G ⧸ H) = quotientMapOfLE h ((1 : G) : G ⧸ H) := by
    rw [quotientMapOfLE_apply_mk, quotientMapOfLE_apply_mk, QuotientGroup.eq, mul_one]
    exact K.inv_mem hk
  have := (isCoveringMap_quotientMapOfLE h hK hH).injective he
  rw [QuotientGroup.eq, mul_one] at this
  simpa using H.inv_mem this

end Subgroup
