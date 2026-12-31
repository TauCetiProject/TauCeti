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
import TauCeti.GroupTheory.GroupAction.Quotient.Basic
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Topology of Mackey subgroups

For subgroups `U` and `V` of a topological group `G` and `s : G`, the Mackey subgroup
`TauCeti.mackeySubgroup s U V = V ⊓ sUs⁻¹`, read inside `V`, inherits openness and compactness
from `U`. The conjugation `TauCeti.mackeyToH : V ⊓ sUs⁻¹ → U` is continuous, and so is the orbit map
`TauCeti.mackeyCoset : V ⧸ (V ⊓ sUs⁻¹) → G ⧸ U` of the coset `sU`. For `V` open the orbit maps are
open and closed embeddings, so the orbits of `V` on `G ⧸ U` are open and closed.

## Main definitions

* `Subgroup.continuousMackeyToH`: the conjugation `V ⊓ sUs⁻¹ → U` as a continuous homomorphism;
  `Subgroup.continuous_mackeyToH` states the continuity of `TauCeti.mackeyToH` itself.

## Main results

* `Subgroup.isOpen_mackeySubgroup_subgroupOf`: if `U` is open, `V ⊓ sUs⁻¹` is open in `V`.
* `Subgroup.isCompact_mackeySubgroup_subgroupOf`: if `U` is compact and `V` is closed,
  `V ⊓ sUs⁻¹` is compact in `V`.
* `Subgroup.compactSpace_quotient_mackeySubgroup_subgroupOf`: if `V` is compact modulo the centre of
  `G` and `U` contains the central elements in `V`, then `V` is compact modulo `V ⊓ sUs⁻¹`.
* `TauCeti.isOpenEmbedding_mackeyCoset`, `TauCeti.isClosedEmbedding_mackeyCoset`: for `V` open, the
  orbit map `V ⧸ (V ⊓ sUs⁻¹) → G ⧸ U` is an open and a closed embedding.
* `TauCeti.finite_setOf_inter_range_mackeyCoset_nonempty`: for `V` open, a compact subset of
  `G ⧸ U` meets only finitely many orbits of `V`.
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

/-- If `V` is compact modulo the centre of `G`, and `U` contains the central elements of `G` lying
in `V`, then `V` is compact modulo every Mackey subgroup `V ⊓ sUs⁻¹`. -/
theorem compactSpace_quotient_mackeySubgroup_subgroupOf {U V : Subgroup G}
    [CompactSpace (V ⧸ (center G).subgroupOf V)] (h : center G ⊓ V ≤ U) (s : G) :
    CompactSpace (V ⧸ (mackeySubgroup s U V).subgroupOf V) := by
  refine compactSpace_quotient_of_le (H := (center G).subgroupOf V) fun z hz ↦ ?_
  have hz' : s * (z : G) = z * s := mem_center_iff.1 hz s
  refine mem_subgroupOf.2 (mem_mackeySubgroup_iff.2 ⟨z.property, ?_⟩)
  rw [mul_assoc, ← hz', inv_mul_cancel_left]
  exact h ⟨hz, z.property⟩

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

end TauCeti
