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

/-- **The projection to the coset space of a larger subgroup is a local homeomorphism** when the
smaller subgroup is open in the larger one: for `H ≤ K` with `H` open in `K`, the projection
`G ⧸ H → G ⧸ K`, `[g] ↦ [g]`, is a local homeomorphism. -/
@[to_additive /-- **The projection to the coset space of a larger additive subgroup is a local
homeomorphism** when the smaller subgroup is open in the larger one. -/]
theorem isLocalHomeomorph_quotientMapOfLE (h : H ≤ K)
    (hH : IsOpen (H.subgroupOf K : Set K)) : IsLocalHomeomorph (quotientMapOfLE h) := by
  -- A neighbourhood `U` of `1` meets `K` only inside `H`, and `V⁻¹ V ⊆ U`.
  obtain ⟨U, hU, hUH⟩ : ∃ U ∈ 𝓝 (1 : G), ∀ k : K, (k : G) ∈ U → (k : G) ∈ H := by
    have h1 : (H.subgroupOf K : Set K) ∈ 𝓝 (1 : K) := hH.mem_nhds (H.subgroupOf K).one_mem
    rw [nhds_subtype_eq_comap] at h1
    obtain ⟨U, hU, hUH⟩ := h1
    exact ⟨U, hU, fun k hk ↦ Subgroup.mem_subgroupOf.mp (hUH hk)⟩
  obtain ⟨V, hVo, hV1, hVU⟩ : ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ ∀ v ∈ V, ∀ v' ∈ V,
      v⁻¹ * v' ∈ U := by
    have hc : Filter.Tendsto (fun p : G × G ↦ p.1⁻¹ * p.2) (𝓝 (1, 1)) (𝓝 1) :=
      (continuous_fst.inv.mul continuous_snd).tendsto' _ _ (by simp)
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (hc hU)
    obtain ⟨V, hVsub, hVo, hV1⟩ := mem_nhds_iff.mp (Filter.inter_mem hA hB)
    exact ⟨V, hVo, hV1, fun v hv v' hv' ↦ hAB (Set.mk_mem_prod (hVsub hv).1 (hVsub hv').2)⟩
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
    exact hUH ⟨_, he⟩ (hVU v hv v' hv')
  refine ⟨W, hWo.mem_nhds hgW, .of_continuous_injective_isOpenMap ?_ ?_ ?_⟩
  · exact (continuous_quotientMapOfLE h).comp continuous_subtypeVal
  · exact Set.injOn_iff_injective.mp hinj
  · -- `p` is open, since `p ∘ mk_H = mk_K` is open and `mk_H` is a continuous surjection.
    exact (IsOpenMap.of_comp QuotientGroup.continuous_mk QuotientGroup.mk_surjective
      (QuotientGroup.isOpenMap_coe (N := K))).domRestrict hWo

/-- A subgroup open in a closed subgroup is closed. -/
@[to_additive /-- An additive subgroup open in a closed additive subgroup is closed. -/]
private theorem isClosed_of_isOpen_subgroupOf (h : H ≤ K) (hK : IsClosed (K : Set G))
    (hH : IsOpen (H.subgroupOf K : Set K)) : IsClosed (H : Set G) := by
  have hc : IsClosed (H.subgroupOf K : Set K) := (H.subgroupOf K).isClosed_of_isOpen hH
  convert hK.isClosedEmbedding_subtypeVal.isClosedMap _ hc using 1
  ext g
  exact ⟨fun hg ↦ ⟨⟨g, h hg⟩, Subgroup.mem_subgroupOf.mpr hg, rfl⟩,
    fun ⟨k, hk, hkg⟩ ↦ hkg ▸ Subgroup.mem_subgroupOf.mp hk⟩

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
  have := hK
  have := isClosed_of_isOpen_subgroupOf h hK hH
  exact isLocalHomeomorph_iff_isCoveringMap.mp (isLocalHomeomorph_quotientMapOfLE h hH)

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
