/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.RepresentationTheory.Induction.Mackey.Basic
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Topology of Mackey subgroups

For subgroups `U` and `V` of a topological group `G` and `s : G`, the Mackey subgroup
`TauCeti.mackeySubgroup s U V = V ⊓ sUs⁻¹`, read inside `V`, inherits openness and compactness
from `U`. The conjugation `TauCeti.mackeyToH : V ⊓ sUs⁻¹ → U` is continuous, and so is the orbit map
`TauCeti.mackeyCoset : V ⧸ (V ⊓ sUs⁻¹) → G ⧸ U` of the coset `sU`. For `V` open the orbits of `V` on
`G ⧸ U` are open and closed, and the orbit maps are closed embeddings.

## Main definitions

* `Subgroup.continuousMackeyToH`: the conjugation `V ⊓ sUs⁻¹ → U` as a continuous homomorphism;
  `Subgroup.continuous_mackeyToH` states the continuity of `TauCeti.mackeyToH` itself.

## Main results

* `Subgroup.isOpen_mackeySubgroup_subgroupOf`: if `U` is open, `V ⊓ sUs⁻¹` is open in `V`.
* `Subgroup.isCompact_mackeySubgroup_subgroupOf`: if `U` is compact and `V` is closed,
  `V ⊓ sUs⁻¹` is compact in `V`.
* `TauCeti.isOpenMap_mackeyCoset`, `TauCeti.isClosedEmbedding_mackeyCoset`: for `V` open, the orbit
  map `V ⧸ (V ⊓ sUs⁻¹) → G ⧸ U` is open and a closed embedding.
-/

public section

open Set Function Topology

namespace Subgroup

open TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] (U V : Subgroup G)

/-- For an open subgroup `U` of a topological group, every Mackey subgroup `V ⊓ sUs⁻¹` is open in
`V`. -/
theorem isOpen_mackeySubgroup_subgroupOf [ContinuousMul G] (hU : IsOpen (U : Set G)) (s : G) :
    IsOpen (((mackeySubgroup s U V).subgroupOf V : Subgroup V) : Set V) := by
  have h : (((mackeySubgroup s U V).subgroupOf V : Subgroup V) : Set V) =
      (fun x : V => s⁻¹ * (x : G) * s) ⁻¹' (U : Set G) := by
    ext x
    simp [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff]
  rw [h]
  exact hU.preimage (by fun_prop)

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
def continuousMackeyToH [ContinuousMul G] (s : G) :
    ((mackeySubgroup s U V).subgroupOf V) →ₜ* U where
  toMonoidHom := mackeyToH s U V
  continuous_toFun := continuous_induced_rng.2 <| by
    simp only [OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, Function.comp_def,
      coe_mackeyToH_apply]
    fun_prop

/-- `Subgroup.continuousMackeyToH` evaluates as `TauCeti.mackeyToH`. -/
@[simp]
theorem continuousMackeyToH_apply [ContinuousMul G] (s : G)
    (y : (mackeySubgroup s U V).subgroupOf V) :
    continuousMackeyToH U V s y = mackeyToH s U V y :=
  (rfl)

/-- The homomorphism underlying `Subgroup.continuousMackeyToH` is `TauCeti.mackeyToH`. -/
@[simp]
theorem coe_continuousMackeyToH [ContinuousMul G] (s : G) :
    (continuousMackeyToH U V s : (mackeySubgroup s U V).subgroupOf V →* U) = mackeyToH s U V :=
  (rfl)

/-- The conjugation `TauCeti.mackeyToH s U V : V ⊓ sUs⁻¹ → U`, `y ↦ s⁻¹ y s`, is continuous. -/
@[fun_prop]
theorem continuous_mackeyToH [ContinuousMul G] (s : G) : Continuous (mackeyToH s U V) :=
  (continuousMackeyToH U V s).continuous

end Subgroup

namespace TauCeti

variable {G : Type*} [Group G]

private theorem mackeyCoset_comp_mk (s : G) (U V : Subgroup G) :
    mackeyCoset s U V ∘ QuotientGroup.mk = fun x : V ↦ ((x * s : G) : G ⧸ U) :=
  funext (mackeyCoset_mk s U V)

variable [TopologicalSpace G]

/-- The orbit map `V ⧸ (V ⊓ sUs⁻¹) → G ⧸ U` is continuous. -/
theorem continuous_mackeyCoset [SeparatelyContinuousMul G] (s : G) (U V : Subgroup G) :
    Continuous (mackeyCoset s U V) := by
  rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff, mackeyCoset_comp_mk]
  exact QuotientGroup.continuous_mk.comp ((continuous_mul_const s).comp continuous_subtypeVal)

variable [IsTopologicalGroup G] {V : Subgroup G}

/-- For an open subgroup `V`, the orbit map `V ⧸ (V ⊓ sUs⁻¹) → G ⧸ U` is open. -/
theorem isOpenMap_mackeyCoset (hV : IsOpen (V : Set G)) (s : G) (U : Subgroup G) :
    IsOpenMap (mackeyCoset s U V) := by
  have hq : IsQuotientMap (QuotientGroup.mk : V → V ⧸ (mackeySubgroup s U V).subgroupOf V) :=
    QuotientGroup.isQuotientMap_mk _
  refine IsOpenMap.of_comp hq.continuous hq.surjective ?_
  rw [mackeyCoset_comp_mk]
  exact (QuotientGroup.isOpenMap_coe.comp (isOpenMap_mul_right s)).comp hV.isOpenMap_subtypeVal

/-- For an open subgroup `V`, the orbit of `sU` under `V` is open and closed, and the orbit map
`V ⧸ (V ⊓ sUs⁻¹) → G ⧸ U` is a closed embedding. -/
theorem isClosedEmbedding_mackeyCoset (hV : IsOpen (V : Set G)) (s : G) (U : Subgroup G) :
    IsClosedEmbedding (mackeyCoset s U V) := by
  refine ⟨(IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_mackeyCoset s U V)
    (mackeyCoset_injective s U V) (isOpenMap_mackeyCoset hV s U)).isEmbedding, ?_⟩
  -- The orbit of a point outside the orbit of `sU` is an open set disjoint from that orbit.
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro t ht
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective t
  refine Filter.mem_of_superset ((isOpenMap_mackeyCoset hV a U).isOpen_range.mem_nhds
    ⟨(1 : V), by simp⟩) ?_
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  induction x using QuotientGroup.induction_on with | H x =>
  refine ht ⟨x⁻¹ • y, ?_⟩
  rw [mackeyCoset_smul, hy, mackeyCoset_mk, MulAction.Quotient.smul_mk]
  simp

end TauCeti
