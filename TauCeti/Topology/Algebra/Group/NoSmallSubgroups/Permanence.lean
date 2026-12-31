/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.SeparatedMap
import TauCeti.Topology.Covering.Quotient

/-!
# Permanence of the no small subgroups property

An open subgroup detects the absence of small subgroups. The property also passes to
extensions and to quotients by discrete normal subgroups. The latter uses
`Subgroup.isLocalHomeomorph_quotientMk` to lift small subgroups without assuming
commutativity or separation.

See T. Tao, *Hilbert's Fifth Problem and Related Topics*, 2012 draft, §1.5.
-/

public section

open Filter Set TauCeti
open scoped Topology

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

namespace Subgroup

/-- If all subgroups contained in some identity neighbourhood lie in `N`, absence of small
subgroups can be tested inside `N`. -/
@[to_additive hasNoSmallAddSubgroups_iff_of_forall_le
  /-- If all additive subgroups contained in some zero neighbourhood lie in `N`, absence of
small additive subgroups can be tested inside `N`. -/]
theorem hasNoSmallSubgroups_iff_of_forall_le (N : Subgroup G)
    (hN : ∃ U ∈ 𝓝 (1 : G), ∀ K : Subgroup G, (K : Set G) ⊆ U → K ≤ N) :
    HasNoSmallSubgroups N ↔ HasNoSmallSubgroups G := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.subgroup N⟩
  obtain ⟨U, hU, hle⟩ := hN
  obtain ⟨V, hV, hbot⟩ := hasNoSmallSubgroups_iff.mp h
  obtain ⟨W, hW, hWV⟩ := (mem_nhds_subtype _ _ _).mp hV
  refine hasNoSmallSubgroups_iff.mpr ⟨U ∩ W, inter_mem hU hW, fun K hK ↦ ?_⟩
  have hd : Disjoint K N := subgroupOf_eq_bot.mp <|
    hbot (K.subgroupOf N) fun x hx ↦ hWV (hK (mem_subgroupOf.mp hx)).2
  exact hd.eq_bot_of_le (hle K fun _ hx ↦ (hK hx).1)

/-- A group has no small subgroups if and only if an open subgroup has none. -/
@[to_additive hasNoSmallAddSubgroups_iff_of_isOpen
  /-- An additive group has no small additive subgroups if and only if an open additive
subgroup has none. -/]
theorem hasNoSmallSubgroups_iff_of_isOpen (N : Subgroup G) (hN : IsOpen (N : Set G)) :
    HasNoSmallSubgroups N ↔ HasNoSmallSubgroups G :=
  N.hasNoSmallSubgroups_iff_of_forall_le ⟨N, hN.mem_nhds N.one_mem, fun _ h ↦ h⟩

/-- If the quotient has no small subgroups, the group has no small subgroups exactly when
the normal subgroup has none. -/
@[to_additive hasNoSmallAddSubgroups_iff_of_quotient
  /-- If the quotient has no small additive subgroups, the additive group has no small
additive subgroups exactly when the normal additive subgroup has none. -/]
theorem hasNoSmallSubgroups_iff_of_quotient (N : Subgroup G) [N.Normal]
    (h : HasNoSmallSubgroups (G ⧸ N)) :
    HasNoSmallSubgroups N ↔ HasNoSmallSubgroups G := by
  apply N.hasNoSmallSubgroups_iff_of_forall_le
  simpa using
    (QuotientGroup.mk' N).exists_mem_nhds_one_forall_le_ker_of_hasNoSmallSubgroups
      QuotientGroup.continuous_mk.continuousAt h

end Subgroup

namespace TauCeti

/-- An open, locally injective homomorphism carries the no small subgroups property to its
codomain. Surjectivity is unnecessary since the image is an identity neighbourhood. -/
@[to_additive
  /-- An open, locally injective additive homomorphism carries the no small additive subgroups
property to its codomain. -/]
theorem HasNoSmallSubgroups.map_of_isOpenMap_of_isLocallyInjective [ContinuousMul G]
    {F : Type*} [FunLike F G H] [MonoidHomClass F G H]
    (hG : HasNoSmallSubgroups G) (f : F) (ho : IsOpenMap f) (hi : IsLocallyInjective f) :
    HasNoSmallSubgroups H := by
  obtain ⟨U, hU, hbot⟩ := hasNoSmallSubgroups_iff.mp hG
  obtain ⟨W, hW, hinj⟩ := isLocallyInjective_iff_nhds.mp hi 1
  obtain ⟨V, hV, hmul⟩ := exists_nhds_one_split (inter_mem hU hW)
  have hsub : V ⊆ U ∩ W := fun x hx ↦ by simpa using hmul x hx 1 (mem_of_mem_nhds hV)
  refine hasNoSmallSubgroups_iff.mpr
    ⟨f '' V, by simpa using ho.image_mem_nhds hV, fun K hK ↦ ?_⟩
  -- Products of small lifts stay in W, so injectivity there forces the lift to be a homomorphism.
  choose g hg hfg using fun x : K ↦ hK x.property
  have hmap (x y : K) : g (x * y) = g x * g y :=
    hinj (hsub (hg _)).2 (hmul _ (hg x) _ (hg y)).2 (by simp [map_mul, hfg])
  have htriv : MonoidHom.mk' g hmap = 1 := by
    apply MonoidHom.range_eq_bot_iff.mp
    apply hbot
    rintro _ ⟨x, rfl⟩
    exact (hsub (hg x)).1
  refine K.eq_bot_iff_forall.mpr fun x hx ↦ ?_
  have hg1 : g ⟨x, hx⟩ = 1 := by
    simpa only [MonoidHom.mk'_apply, one_apply] using DFunLike.congr_fun htriv ⟨x, hx⟩
  simpa [hg1] using (hfg ⟨x, hx⟩).symm

end TauCeti

namespace Subgroup

/-- Quotienting by a discrete normal subgroup preserves and reflects the absence of small
subgroups. -/
@[to_additive hasNoSmallAddSubgroups_quotient_iff_of_discrete
  /-- Quotienting by a discrete normal additive subgroup preserves and reflects the absence of
small additive subgroups. -/]
theorem hasNoSmallSubgroups_quotient_iff_of_discrete [IsTopologicalGroup G]
    (D : Subgroup G) [D.Normal] [DiscreteTopology D] :
    HasNoSmallSubgroups (G ⧸ D) ↔ HasNoSmallSubgroups G := by
  refine ⟨fun h ↦ (D.hasNoSmallSubgroups_iff_of_quotient h).mp
    hasNoSmallSubgroups_of_discreteTopology, fun h ↦ ?_⟩
  have hq := D.isLocalHomeomorph_quotientMk
  exact h.map_of_isOpenMap_of_isLocallyInjective (QuotientGroup.mk' D) hq.isOpenMap
    hq.isLocallyInjective

end Subgroup
