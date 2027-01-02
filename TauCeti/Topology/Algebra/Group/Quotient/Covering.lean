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
* `Subgroup.isCoveringMap_quotientMapOfLE_of_isOpen_normalCore`: it is also a covering map if the
  normal core of `H` in `K` is open in `K`, for instance if `H` is open of finite index in `K`.
  The proof uses `Subgroup.exists_isOpen_inv_mul_mem` and
  `Subgroup.mk_mul_eq_mk_mul_iff_of_mem_normalCore`.
* `Subgroup.eq_of_isOpen_subgroupOf_of_simplyConnectedSpace`: if moreover `G ⧸ H` is
  path-connected and `G ⧸ K` is simply connected, then `H = K`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press 2002, Section 1.3 (covering spaces
  and the lifting criterion).
-/

public section

open Topology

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

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- If `v⁻¹ w` lies in the normal core of `H` in `K`, then for `k, l ∈ K` the cosets `g v k H` and
`g w l H` are equal exactly when `k H = l H`. -/
@[to_additive /-- If `-v + w` lies in the normal core of `H` in `K`, then for `k, l ∈ K` the cosets
`g + v + k + H` and `g + w + l + H` are equal exactly when `k + H = l + H`. -/]
theorem mk_mul_eq_mk_mul_iff_of_mem_normalCore (g : G) {v w : G} {hk : v⁻¹ * w ∈ K}
    (hvw : (⟨_, hk⟩ : K) ∈ (H.subgroupOf K).normalCore) {k l : K} :
    ((g * v * k : G) : G ⧸ H) = (g * w * l : G) ↔ (k : K ⧸ H.subgroupOf K) = l := by
  have hn := normalCore_le _ ((H.subgroupOf K).normalCore_normal.conj_mem _ hvw k⁻¹)
  rw [QuotientGroup.eq, QuotientGroup.eq, ← (H.subgroupOf K).mul_mem_cancel_left hn, mem_subgroupOf]
  simp [mul_assoc]

/-- **The projection to the coset space of a larger subgroup is a covering map** when the normal
core of the smaller subgroup in the larger one is open in it: for `H ≤ K`, the projection
`G ⧸ H → G ⧸ K` is a covering map if `H` is open and normal in `K`, or if `H` is open and of finite
index in `K`. Neither subgroup needs to be closed. -/
@[to_additive /-- **The projection to the coset space of a larger additive subgroup is a covering
map** when the normal core of the smaller subgroup in the larger one is open in it, for instance
when the smaller subgroup is open and of finite index. Neither subgroup needs to be closed. -/]
theorem isCoveringMap_quotientMapOfLE_of_isOpen_normalCore (h : H ≤ K)
    (hH : IsOpen ((H.subgroupOf K).normalCore : Set K)) : IsCoveringMap (quotientMapOfLE h) := by
  have hl := isLocalHomeomorph_quotientMapOfLE h (isOpen_mono (normalCore_le _) hH)
  obtain ⟨V, hVo, hV1, hVN⟩ := exists_isOpen_inv_mul_mem hH
  let _ : TopologicalSpace (K ⧸ H.subgroupOf K) := ⊥
  have : DiscreteTopology (K ⧸ H.subgroupOf K) := ⟨rfl⟩
  refine IsFiberBundle.isCoveringMap (F := K ⧸ H.subgroupOf K) <|
    QuotientGroup.mk_surjective.forall.2 fun g ↦ ?_
  have : Nonempty ((G ⧸ K) → G ⧸ H) := ⟨fun _ ↦ (g : G ⧸ H)⟩
  -- The sheets over `g V K / K` are the sets `g V k H / H`, for `k H` in `K / H`.
  have key {v w : G} (hv : v ∈ V) (hw : w ∈ V) (k l : K)
      (he : ((g * v : G) : G ⧸ K) = (g * w : G)) :
      ((g * v * k : G) : G ⧸ H) = (g * w * l : G) ↔ (k : K ⧸ H.subgroupOf K) = l := by
    rw [QuotientGroup.eq, mul_inv_rev, mul_assoc, inv_mul_cancel_left] at he
    exact mk_mul_eq_mk_mul_iff_of_mem_normalCore g (hVN v hv w hw he)
  let p (v : G) : G ⧸ K := (g * v : G)
  let s (k : K ⧸ H.subgroupOf K) (v : G) : G ⧸ H := (g * v * (k.out : G) : G)
  have hps (k v) : quotientMapOfLE h (s k v) = p v := by simp [s, p]
  have hS (k) : IsOpen (s k '' V) :=
    (QuotientGroup.isOpenMap_coe.comp ((isOpenMap_mul_right _).comp (isOpenMap_mul_left g))) _ hVo
  have hW : IsOpen (p '' V) := (QuotientGroup.isOpenMap_coe.comp (isOpenMap_mul_left g)) _ hVo
  have hsurj (k) : Set.SurjOn (quotientMapOfLE h) (s k '' V) (p '' V) := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, hps k v⟩
  refine ⟨hW.trivializationDiscrete (fun k ↦ s k '' V) _ (fun k T hT ↦ ⟨fun ho ↦
    (ho.preimage hl.continuous).inter (hS k), fun ho ↦ ?_⟩) (fun k ↦ ?_) hsurj
      (fun k l hkl ↦ Set.disjoint_left.2 ?_) ?_, ⟨1, hV1, by simp [p]⟩⟩
  · rw [← Set.inter_eq_left.2 (hT.trans (hsurj k)), ← Set.image_preimage_inter]
    exact hl.isOpenMap _ ho
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ he
    rw [hps, hps] at he
    exact (key hv hw _ _ he).2 rfl
  · rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, he⟩
    have he' := congrArg (quotientMapOfLE h) he
    rw [hps, hps] at he'
    exact hkl (by simpa using ((key hw hv _ _ he').1 he).symm)
  · refine QuotientGroup.mk_surjective.forall.2 ?_
    rintro x ⟨v, hv, he⟩
    refine Set.mem_iUnion.2 ⟨((⟨_, QuotientGroup.eq.1 he⟩ : K) : K ⧸ _), v, hv, ?_⟩
    exact ((key hv hv _ ⟨_, QuotientGroup.eq.1 he⟩ rfl).2 (QuotientGroup.out_eq' _)).trans
      (congrArg QuotientGroup.mk (mul_inv_cancel_left (g * v) x))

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
