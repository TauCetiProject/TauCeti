/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.GroupTheory.Coset.InvPreimage
public import TauCeti.RepresentationTheory.Induction.Mackey.Basic
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.GroupTheory.GroupAction.Quotient.Basic
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.GroupAction.LocallyClosedOrbit
import TauCeti.Topology.Algebra.Group.Quotient.RightRel

/-!
# Topology of Mackey subgroups

For subgroups `U` and `V` of a topological group `G` and `s : G`, the Mackey subgroup
`TauCeti.mackeySubgroup s U V = V ⊓ sUs⁻¹`, read inside `V`, inherits openness and compactness
from `U`. The conjugation `TauCeti.mackeyToH : V ⊓ sUs⁻¹ → U` is continuous, and so is the orbit map
`TauCeti.mackeyCoset : V ⧸ (V ⊓ sUs⁻¹) → G ⧸ U` of the coset `sU`. For `V` open the orbit maps are
open and closed embeddings, so the orbits of `V` on `G ⧸ U` are open and closed. For `V` σ-compact
and `U` closed in a locally compact group `G`, the orbit map of a locally closed orbit is an
embedding.

## Main definitions

* `Subgroup.continuousMackeyToH`: the conjugation `V ⊓ sUs⁻¹ → U` as a continuous homomorphism;
  `Subgroup.continuous_mackeyToH` states the continuity of `TauCeti.mackeyToH` itself.

## Main results

* `Subgroup.isOpen_mackeySubgroup_subgroupOf`: if `U` is open, `V ⊓ sUs⁻¹` is open in `V`.
* `Subgroup.isCompact_mackeySubgroup_subgroupOf`: if `U` is compact and `V` is closed,
  `V ⊓ sUs⁻¹` is compact in `V`.
* `TauCeti.isOpenEmbedding_mackeyCoset`, `TauCeti.isClosedEmbedding_mackeyCoset`: for `V` open, the
  orbit map `V ⧸ (V ⊓ sUs⁻¹) → G ⧸ U` is an open and a closed embedding.
* `TauCeti.finite_setOf_inter_range_mackeyCoset_nonempty`: for `V` open, a compact subset of
  `G ⧸ U` meets only finitely many orbits of `V`.
* `TauCeti.isEmbedding_mackeyCoset_of_isLocallyClosed_range`: for `V` σ-compact, the orbit map of a
  locally closed orbit is an embedding.
* `TauCeti.isOpenMap_mul_inv_mul`: if the orbit map is an embedding, `(u, v) ↦ u s⁻¹ v` is an open
  map from `U × V` onto the double coset `U s⁻¹ V`.
* `TauCeti.range_mackeyCoset_subset_closure`: the closure of an orbit is a union of orbits.
-/

public section

open Set Function Topology

namespace Subgroup

open TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] (U V : Subgroup G)

/-- For an open subgroup `U` of a topological group, every Mackey subgroup `V ⊓ sUs⁻¹` is open in
`V`. -/
theorem isOpen_mackeySubgroup_subgroupOf [SeparatelyContinuousMul G] (hU : IsOpen (U : Set G))
    (s : G) : IsOpen (((mackeySubgroup s U V).subgroupOf V : Subgroup V) : Set V) := by
  have h : (((mackeySubgroup s U V).subgroupOf V : Subgroup V) : Set V) =
      (fun x : V => s⁻¹ * (x : G) * s) ⁻¹' (U : Set G) := by
    ext x
    simp [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff]
  rw [h]
  exact hU.preimage (((continuous_mul_const s).comp (continuous_const_mul s⁻¹)).comp
    continuous_subtypeVal)

/-- For a compact subgroup `U` and a closed subgroup `V` of a topological group, every Mackey
subgroup `V ⊓ sUs⁻¹` is compact. -/
theorem isCompact_mackeySubgroup_subgroupOf [SeparatelyContinuousMul G]
    (hV : IsClosed (V : Set G)) (hU : IsCompact (U : Set G)) (s : G) :
    IsCompact (((mackeySubgroup s U V).subgroupOf V : Subgroup V) : Set V) := by
  have e : (((mackeySubgroup s U V).subgroupOf V : Subgroup V) : Set V) =
      Subtype.val ⁻¹' ((fun k ↦ s * k * s⁻¹) '' (U : Set G)) := by
    ext x
    simp only [SetLike.mem_coe, Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff,
      Set.mem_preimage, Set.mem_image]
    refine ⟨fun hx ↦ ⟨_, hx.2, by group⟩, ?_⟩
    rintro ⟨k, hk, e⟩
    refine ⟨x.property, ?_⟩
    rw [← e]
    simpa [mul_assoc] using hk
  rw [e]
  exact hV.isClosedEmbedding_subtypeVal.isCompact_preimage
    (hU.image ((continuous_mul_const _).comp (continuous_const_mul s)))

/-- The conjugation `TauCeti.mackeyToH s U V : V ⊓ sUs⁻¹ → U`, `y ↦ s⁻¹ y s`, as a continuous
homomorphism. -/
def continuousMackeyToH [SeparatelyContinuousMul G] (s : G) :
    ((mackeySubgroup s U V).subgroupOf V) →ₜ* U where
  toMonoidHom := mackeyToH s U V
  continuous_toFun := continuous_induced_rng.2 <| by
    simp only [OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, Function.comp_def,
      coe_mackeyToH_apply]
    exact ((continuous_mul_const s).comp (continuous_const_mul s⁻¹)).comp
      (continuous_subtypeVal.comp continuous_subtypeVal)

/-- `Subgroup.continuousMackeyToH` evaluates as `TauCeti.mackeyToH`. -/
@[simp]
theorem continuousMackeyToH_apply [SeparatelyContinuousMul G] (s : G)
    (y : (mackeySubgroup s U V).subgroupOf V) :
    continuousMackeyToH U V s y = mackeyToH s U V y :=
  (rfl)

/-- The homomorphism underlying `Subgroup.continuousMackeyToH` is `TauCeti.mackeyToH`. -/
@[simp]
theorem coe_continuousMackeyToH [SeparatelyContinuousMul G] (s : G) :
    (continuousMackeyToH U V s : (mackeySubgroup s U V).subgroupOf V →* U) = mackeyToH s U V :=
  (rfl)

/-- The conjugation `TauCeti.mackeyToH s U V : V ⊓ sUs⁻¹ → U`, `y ↦ s⁻¹ y s`, is continuous. -/
@[fun_prop]
theorem continuous_mackeyToH [SeparatelyContinuousMul G] (s : G) : Continuous (mackeyToH s U V) :=
  (continuousMackeyToH U V s).continuous

end Subgroup

namespace TauCeti

variable {G : Type*} [Group G]

private theorem mackeyCoset_comp_mk (s : G) (U V : Subgroup G) :
    mackeyCoset s U V ∘ QuotientGroup.mk = fun x : V ↦ ((x * s : G) : G ⧸ U) :=
  funext (mackeyCoset_mk s U V)

/-- The preimage under `g ↦ g⁻¹ U` of the orbit of `sU` under `V` is the double coset `U s⁻¹ V`. -/
theorem mem_invCosetPreimage_range_mackeyCoset_iff {s : G} {U V : Subgroup G} {x : G} :
    x ∈ U.invCosetPreimage (range (mackeyCoset s U V)) ↔ ∃ (u : U) (v : V), u * s⁻¹ * v = x := by
  rw [Subgroup.mem_invCosetPreimage]
  constructor
  · rintro ⟨w, hw⟩
    induction w using QuotientGroup.induction_on with | H w =>
    rw [mackeyCoset_mk, QuotientGroup.eq] at hw
    exact ⟨⟨_, hw⟩⁻¹, w⁻¹, by simp [mul_assoc]⟩
  · rintro ⟨u, v, rfl⟩
    exact ⟨((v⁻¹ : V) : V ⧸ _), by rw [mackeyCoset_mk, QuotientGroup.eq]; simp [mul_assoc]⟩

/-- The preimage under `g ↦ g⁻¹ U` of the orbit of `sU` under `V` contains `s⁻¹ v` for `v ∈ V`. -/
theorem inv_mul_mem_invCosetPreimage_range_mackeyCoset (s : G) (U : Subgroup G) {V : Subgroup G}
    (v : V) : s⁻¹ * (v : G) ∈ U.invCosetPreimage (range (mackeyCoset s U V)) :=
  mem_invCosetPreimage_range_mackeyCoset_iff.2 ⟨1, v, by simp⟩

variable [TopologicalSpace G]

/-- The orbit map `V ⧸ (V ⊓ sUs⁻¹) → G ⧸ U` is continuous. -/
@[fun_prop]
theorem continuous_mackeyCoset [SeparatelyContinuousMul G] (s : G) (U V : Subgroup G) :
    Continuous (mackeyCoset s U V) := by
  rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff, mackeyCoset_comp_mk]
  exact QuotientGroup.continuous_mk.comp ((continuous_mul_const s).comp continuous_subtypeVal)

variable [SeparatelyContinuousMul G] {V : Subgroup G}

/-- For an open subgroup `V`, the orbit map `V ⧸ (V ⊓ sUs⁻¹) → G ⧸ U` is open. -/
theorem isOpenMap_mackeyCoset (hV : IsOpen (V : Set G)) (s : G) (U : Subgroup G) :
    IsOpenMap (mackeyCoset s U V) := by
  have hq : IsQuotientMap (QuotientGroup.mk : V → V ⧸ (mackeySubgroup s U V).subgroupOf V) :=
    QuotientGroup.isQuotientMap_mk _
  refine IsOpenMap.of_comp hq.continuous hq.surjective ?_
  rw [mackeyCoset_comp_mk]
  exact (QuotientGroup.isOpenMap_coe.comp (isOpenMap_mul_right s)).comp hV.isOpenMap_subtypeVal

/-- For an open subgroup `V`, the orbit map `V ⧸ (V ⊓ sUs⁻¹) → G ⧸ U` is an open embedding. In
particular the orbit of `sU` is open and homeomorphic to `V ⧸ (V ⊓ sUs⁻¹)`. -/
theorem isOpenEmbedding_mackeyCoset (hV : IsOpen (V : Set G)) (s : G) (U : Subgroup G) :
    IsOpenEmbedding (mackeyCoset s U V) :=
  .of_continuous_injective_isOpenMap (continuous_mackeyCoset s U V) (mackeyCoset_injective s U V)
    (isOpenMap_mackeyCoset hV s U)

/-- For an open subgroup `V`, the orbit map `V ⧸ (V ⊓ sUs⁻¹) → G ⧸ U` is a closed embedding. In
particular the orbit of `sU` is closed; it is open by `TauCeti.isOpenEmbedding_mackeyCoset`. -/
theorem isClosedEmbedding_mackeyCoset (hV : IsOpen (V : Set G)) (s : G) (U : Subgroup G) :
    IsClosedEmbedding (mackeyCoset s U V) := by
  refine ⟨(isOpenEmbedding_mackeyCoset hV s U).isEmbedding, ?_⟩
  -- All orbits of `V` are open, so each of them is closed.
  rw [range_eq_orbit (mackeyCoset_smul s U V)]
  refine isClosed_orbit_of_forall_isOpen_orbit (fun x ↦ ?_) _
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  have h := (isOpenEmbedding_mackeyCoset hV a U).isOpen_range
  rw [range_eq_orbit (mackeyCoset_smul a U V)] at h
  simpa using h

/-- A compact subset of `G ⧸ U` meets only finitely many orbits of the open subgroup `V`. -/
theorem finite_setOf_inter_range_mackeyCoset_nonempty (hV : IsOpen (V : Set G)) (U : Subgroup G)
    (r : DoubleCoset.Quotient (V : Set G) (U : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk V U (r D) = D) {S : Set (G ⧸ U)} (hS : IsCompact S) :
    {D : DoubleCoset.Quotient (V : Set G) (U : Set G) |
      (S ∩ range (mackeyCoset (r D) U V)).Nonempty}.Finite := by
  obtain ⟨T, hT⟩ := hS.elim_finite_subcover (fun D ↦ range (mackeyCoset (r D) U V))
    (fun D ↦ (isOpenEmbedding_mackeyCoset hV (r D) U).isOpen_range) fun t _ ↦ by
      obtain ⟨⟨D, u⟩, rfl⟩ := (mackeyQuotientEquiv U V r hr).surjective t
      exact mem_iUnion.2 ⟨D, u, (mackeyQuotientEquiv_apply U V r hr ⟨D, u⟩).symm⟩
  refine T.finite_toSet.subset fun D ⟨t, htS, htD⟩ ↦ ?_
  obtain ⟨D', hD', ht⟩ := mem_iUnion₂.1 (hT htS)
  obtain rfl : D = D' := by
    simpa only [hr] using doubleCosetMk_eq_of_mem_range_mackeyCoset htD ht
  exact hD'

/-- An orbit of `V` on `G ⧸ U` that meets the closure of another one is contained in it. -/
theorem range_mackeyCoset_subset_closure {s s' : G} {U : Subgroup G}
    (h : (range (mackeyCoset s U V) ∩ closure (range (mackeyCoset s' U V))).Nonempty) :
    range (mackeyCoset s U V) ⊆ closure (range (mackeyCoset s' U V)) := by
  rw [range_eq_orbit (mackeyCoset_smul s U V), range_eq_orbit (mackeyCoset_smul s' U V)] at *
  obtain ⟨x, hx, hx'⟩ := h
  rw [← MulAction.orbit_eq_iff.2 hx]
  exact subset_closure.trans (MulAction.closure_orbit_subset_closure_orbit hx')

section Embedding

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {s : G}
  {U V : Subgroup G}

/-- **Locally closed orbits are embedded.** Let `G` be locally compact, `U` closed and `V`
σ-compact. If the orbit of `sU` under `V` is locally closed in `G ⧸ U`, the orbit map
`V ⧸ (V ⊓ sUs⁻¹) → G ⧸ U` is an embedding. -/
theorem isEmbedding_mackeyCoset_of_isLocallyClosed_range [LocallyCompactSpace G]
    [SigmaCompactSpace V] (hU : IsClosed (U : Set G))
    (h : IsLocallyClosed (range (mackeyCoset s U V))) : IsEmbedding (mackeyCoset s U V) :=
  -- `G ⧸ U` is Hausdorff because `U` is closed.
  have := hU
  isEmbedding_of_isLocallyClosed_range (mackeyCoset_injective s U V) (mackeyCoset_smul s U V) h

/-- If the orbit map `V ⧸ (V ⊓ sUs⁻¹) → G ⧸ U` is an embedding, then multiplication
`(u, v) ↦ u s⁻¹ v` is an open map from `U × V` to the double coset `U s⁻¹ V`, which is the preimage
of the orbit under `g ↦ g⁻¹ U`. -/
theorem isOpenMap_mul_inv_mul (h : IsInducing (mackeyCoset s U V)) :
    IsOpenMap fun p : U × V ↦ (⟨p.1 * s⁻¹ * p.2,
      mem_invCosetPreimage_range_mackeyCoset_iff.2 ⟨p.1, p.2, rfl⟩⟩ :
        U.invCosetPreimage (range (mackeyCoset s U V))) := by
  refine isOpenMap_iff_nhds_le.2 fun ⟨u, v⟩ T hT ↦ ?_
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (Filter.mem_map.1 hT)
  obtain ⟨A', hA', hA'A⟩ := (mem_nhds_induced _ _ _).1 hA
  have hq : Continuous fun x : G ↦ ((x⁻¹ : G) : G ⧸ U) :=
    QuotientGroup.isOpenQuotientMap_mk_inv.continuous
  -- If `x` is near `u s⁻¹ v` and `w` is near `v`, then `x (s⁻¹ w)⁻¹` is near `u`.
  have hc : Continuous fun p : G × V ↦ p.1 * (s⁻¹ * (p.2 : G))⁻¹ := by fun_prop
  obtain ⟨Y, hY, B', hB', hYB⟩ := mem_nhds_prod_iff.1 <|
    hc.continuousAt.preimage_mem_nhds (x := (u * s⁻¹ * v, v)) (t := A') <| by
      simpa [mul_assoc] using hA'
  -- The points of the orbit near `(u s⁻¹ v)⁻¹ U` are the cosets of `(s⁻¹ w)⁻¹` with `w` near `v`.
  have hB₂ : (fun w : V ↦ mackeyCoset s U V ((w⁻¹ : V) : V ⧸ _)) '' (B ∩ B') ∈
      𝓝[range (mackeyCoset s U V)] (((u * s⁻¹ * v : G)⁻¹ : G) : G ⧸ U) := by
    have e : (((u * s⁻¹ * v : G)⁻¹ : G) : G ⧸ U) = mackeyCoset s U V ((v⁻¹ : V) : V ⧸ _) := by
      rw [mackeyCoset_mk, QuotientGroup.eq]
      simp [mul_assoc]
    rw [e, ← h.map_nhds_eq, ← image_image (mackeyCoset s U V)
      (fun w : V ↦ ((w⁻¹ : V) : V ⧸ _))]
    exact Filter.image_mem_map <|
      QuotientGroup.isOpenQuotientMap_mk_inv.isOpenMap.image_mem_nhds (Filter.inter_mem hB hB')
  have hx₀ : Filter.Tendsto (fun x : U.invCosetPreimage (range (mackeyCoset s U V)) ↦
      (((x : G)⁻¹ : G) : G ⧸ U)) (𝓝 ⟨u * s⁻¹ * v, mem_invCosetPreimage_range_mackeyCoset_iff.2
        ⟨u, v, rfl⟩⟩) (𝓝[range (mackeyCoset s U V)] (((u * s⁻¹ * v : G)⁻¹ : G) : G ⧸ U)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hq.comp continuous_subtypeVal).continuousAt.tendsto,
      .of_forall fun x ↦ Subgroup.mem_invCosetPreimage.1 x.property⟩
  filter_upwards [hx₀ hB₂, continuous_subtypeVal.continuousAt.preimage_mem_nhds hY] with x hx hxY
  obtain ⟨w, ⟨hwB, hwB'⟩, hw⟩ := hx
  have hw : (((s⁻¹ * w : G)⁻¹ : G) : G ⧸ U) = (((x : G)⁻¹ : G) : G ⧸ U) := by
    rw [mul_inv_rev, inv_inv, ← Subgroup.coe_inv, ← mackeyCoset_mk s U V]
    exact hw
  have hm : (x : G) * (s⁻¹ * w)⁻¹ ∈ U := QuotientGroup.mk_inv_eq_mk_inv_iff.1 hw.symm
  have hxw : x = ⟨(⟨_, hm⟩ : U) * s⁻¹ * w, mem_invCosetPreimage_range_mackeyCoset_iff.2
      ⟨_, w, rfl⟩⟩ := Subtype.ext (by simp [mul_assoc])
  exact hxw ▸ @hAB (⟨_, hm⟩, w) ⟨hA'A (hYB (mk_mem_prod hxY hwB')), hwB⟩

end Embedding

end TauCeti
