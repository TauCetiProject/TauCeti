/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commensurable
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Algebra.Group.Cocompact

/-!
# Cocompact actions

An action on a topological space is cocompact if the translates of a compact set cover
that space. For group actions this implies compactness of the orbit space. The converse
holds for actions by homeomorphisms on weakly locally compact spaces.

For a subgroup `Γ` of a topological group `G`, compactness of `G ⧸ Γ` can be read on a space on
which `G` acts transitively with compact stabilizers, and does not change when `Γ` is replaced by a
commensurable subgroup.

## Main results

* `TauCeti.compactSpace_quotient_iff_compactSpace_orbitRelQuotient`: if an orbit map `G → X` is
  proper and surjective, then `G ⧸ Γ` is compact exactly when `Γ \ X` is.
* `Subgroup.Commensurable.compactSpace_quotient_iff`: commensurable subgroups are cocompact
  together.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory* (2018), §5.6.
-/

public section

open Set
open scoped Pointwise

namespace TauCeti

variable (G X : Type*) [TopologicalSpace X] [SMul G X]

/-- An action is cocompact if the translates of a compact subset cover the space. -/
@[to_additive IsCocompactAddAction /-- An additive action is cocompact if the translates of a
compact subset cover the space. -/]
def IsCocompactAction : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, ∃ k ∈ K, g • k = x

/-- Cocompactness is equivalent to the existence of a compact set whose translates cover the
space. -/
@[to_additive isCocompactAddAction_def /-- Cocompactness of an additive action is equivalent to
the existence of a compact set whose translates cover the space. -/]
theorem isCocompactAction_def : IsCocompactAction G X ↔
    ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, ∃ k ∈ K, g • k = x := Iff.rfl

variable {H Y : Type*} [Group H] [TopologicalSpace Y] [MulAction H Y]

/-- A cocompact group action has compact orbit space. -/
@[to_additive /-- A cocompact additive group action has compact orbit space. -/]
theorem IsCocompactAction.compactSpace_orbitRelQuotient (h : IsCocompactAction H Y) :
    CompactSpace (MulAction.orbitRel.Quotient H Y) := by
  obtain ⟨K, hK, hcover⟩ := h
  refine MulAction.compactSpace_orbitRelQuotient_of_isCompact hK fun x ↦ ?_
  obtain ⟨g, k, hk, rfl⟩ := hcover x
  exact ⟨g⁻¹, by simpa using hk⟩

/-- For an action by homeomorphisms on a weakly locally compact space, cocompactness is
equivalent to compactness of the orbit space. -/
@[to_additive isCocompactAddAction_iff_compactSpace_orbitRelQuotient /-- For an additive action
by homeomorphisms on a weakly locally compact space, cocompactness is equivalent to compactness
of the orbit space. -/]
theorem isCocompactAction_iff_compactSpace_orbitRelQuotient {H Y : Type*} [Group H]
    [TopologicalSpace Y] [MulAction H Y] [ContinuousConstSMul H Y] [WeaklyLocallyCompactSpace Y] :
    IsCocompactAction H Y ↔ CompactSpace (MulAction.orbitRel.Quotient H Y) := by
  refine ⟨IsCocompactAction.compactSpace_orbitRelQuotient, fun h ↦ ?_⟩
  obtain ⟨K, hK, hcover⟩ := MulAction.compactSpace_orbitRelQuotient_iff_exists_isCompact.1 h
  refine ⟨K, hK, fun x ↦ ?_⟩
  obtain ⟨g, hg⟩ := hcover x
  exact ⟨g⁻¹, g • x, hg, inv_smul_smul g x⟩

/-- **Cocompact subgroups and proper transitive actions.** Let `G` act on a space `X` by
homeomorphisms, and suppose that the orbit map `g ↦ g • x₀` of some point is proper and surjective,
so that `X` is `G` modulo a compact subgroup. Then a subgroup `Γ` is cocompact in `G` exactly when
the orbit space `Γ \ X` is compact. -/
theorem compactSpace_quotient_iff_compactSpace_orbitRelQuotient {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {x₀ : X} (hp : IsProperMap fun g : G ↦ g • x₀)
    (hs : Function.Surjective fun g : G ↦ g • x₀) (Γ : Subgroup G) :
    CompactSpace (G ⧸ Γ) ↔ CompactSpace (MulAction.orbitRel.Quotient Γ X) := by
  have : ContinuousConstSMul Γ X := ⟨fun γ ↦ continuous_const_smul (γ : G)⟩
  -- The map `P : G ⧸ Γ → Γ \ X` induced by `g ↦ g⁻¹ • x₀` is proper and surjective.
  have hp' : IsProperMap fun g : G ↦ g⁻¹ • x₀ := hp.comp (Homeomorph.inv G).isProperMap
  let π : X → MulAction.orbitRel.Quotient Γ X := Quotient.mk _
  have hπ : IsOpenQuotientMap π := MulAction.isOpenQuotientMap_quotientMk
  have hπ' {x y : X} : π x = π y ↔ ∃ γ ∈ Γ, γ • y = x := by
    rw [Quotient.eq, MulAction.orbitRel_apply]
    simp [MulAction.mem_orbit_iff, Subgroup.smul_def]
  let P : G ⧸ Γ → MulAction.orbitRel.Quotient Γ X := Quotient.lift (fun g : G ↦ π (g⁻¹ • x₀))
    fun g h hgh ↦ hπ'.2 ⟨g⁻¹ * h, QuotientGroup.leftRel_apply.1 hgh, by simp [mul_smul]⟩
  have hP (g : G) : P g = π (g⁻¹ • x₀) := rfl
  have hPc : Continuous P := (hπ.continuous.comp hp'.continuous).quotient_lift _
  have hPs : Function.Surjective P := hπ.surjective.forall.2 <| hs.forall.2 fun g ↦
    ⟨(g⁻¹ : G), by simp [hP]⟩
  refine ⟨fun _ ↦ hPs.compactSpace hPc, fun _ ↦ ?_⟩
  suffices h : IsProperMap P from ⟨by simpa using h.isCompact_preimage isCompact_univ⟩
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨hPc, fun C hC ↦ ?_,
    hπ.surjective.forall.2 fun x ↦ ?_⟩
  · have h : π ⁻¹' (P '' C) = (fun g : G ↦ g⁻¹ • x₀) '' ((↑) ⁻¹' C) := by
      ext x
      constructor
      · rintro ⟨q, hq, hx⟩
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        obtain ⟨γ, hγ, hx⟩ := hπ'.1 hx
        refine ⟨g * γ, ?_, by simp [mul_smul, ← hx]⟩
        rwa [mem_preimage, QuotientGroup.mk_mul_of_mem g hγ]
      · rintro ⟨g, hg, rfl⟩
        exact ⟨g, hg, rfl⟩
    rw [← hπ.isQuotientMap.isClosed_preimage, h]
    exact hp'.isClosedMap _ (hC.preimage QuotientGroup.continuous_mk)
  · have h : P ⁻¹' {π x} = (↑) '' ((fun g : G ↦ g⁻¹ • x₀) ⁻¹' {x}) := by
      ext q
      constructor
      · intro hq
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        obtain ⟨γ, hγ, hx⟩ := hπ'.1 hq
        exact ⟨g * γ, by simp [mul_smul, ← hx], QuotientGroup.mk_mul_of_mem g hγ⟩
      · rintro ⟨g, rfl, rfl⟩
        exact hP g
    rw [h]
    exact (hp'.isCompact_preimage isCompact_singleton).image QuotientGroup.continuous_mk

/-- For a compact subgroup `K` of a topological group `G`, a subgroup `Γ` is cocompact in `G`
exactly when the double coset space `Γ \ G / K` is compact. -/
theorem compactSpace_quotient_iff_compactSpace_orbitRelQuotient_quotient {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {K : Subgroup G} (hK : IsCompact (K : Set G))
    (Γ : Subgroup G) :
    CompactSpace (G ⧸ Γ) ↔ CompactSpace (MulAction.orbitRel.Quotient Γ (G ⧸ K)) := by
  have h : (fun g : G ↦ g • ((1 : G) : G ⧸ K)) = (↑) := by
    funext g
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  exact compactSpace_quotient_iff_compactSpace_orbitRelQuotient
    (by rw [h]; exact QuotientGroup.isProperMap_mk_of_isCompact hK)
    (by rw [h]; exact QuotientGroup.mk_surjective) Γ

end TauCeti

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] {Γ Λ : Subgroup G}

/-- **Cocompactness and finite index**: if `Γ` has finite index in `Λ`, then `G ⧸ Γ` is compact
exactly when `G ⧸ Λ` is. -/
theorem compactSpace_quotient_iff_of_isFiniteRelIndex [SeparatelyContinuousMul G] (h : Γ ≤ Λ)
    [Γ.IsFiniteRelIndex Λ] : CompactSpace (G ⧸ Γ) ↔ CompactSpace (G ⧸ Λ) := by
  have : (Γ.subgroupOf Λ).FiniteIndex := IsFiniteRelIndex.to_finiteIndex_subgroupOf
  -- The projection `P : G ⧸ Γ → G ⧸ Λ` is closed, with finite fibres.
  let P : G ⧸ Γ → G ⧸ Λ := quotientMapOfLE h
  have hPc : Continuous P := QuotientGroup.continuous_mk.quotient_lift _
  have hPs : Function.Surjective P := QuotientGroup.mk_surjective.forall.2 fun g ↦ ⟨g, rfl⟩
  have hrep {g k : G} (hgk : (g : G ⧸ Λ) = k) :
      ∃ q : Λ ⧸ Γ.subgroupOf Λ, (g : G ⧸ Γ) = (k * (q.out : G) : G) := by
    let l : Λ := ⟨k⁻¹ * g, QuotientGroup.eq.1 hgk.symm⟩
    refine ⟨l, (QuotientGroup.eq.2 ?_).symm⟩
    have hl : ((l : Λ ⧸ Γ.subgroupOf Λ).out)⁻¹ * l ∈ Γ.subgroupOf Λ :=
      QuotientGroup.eq.1 (Quotient.out_eq' _)
    simpa [l, mem_subgroupOf, mul_assoc] using hl
  refine ⟨fun _ ↦ hPs.compactSpace hPc, fun _ ↦ ?_⟩
  suffices H : IsProperMap P from ⟨by simpa using H.isCompact_preimage isCompact_univ⟩
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨hPc, fun C hC ↦ ?_,
    QuotientGroup.mk_surjective.forall.2 fun k ↦ Set.Finite.isCompact ?_⟩
  · have hpre : ((↑) : G → G ⧸ Λ) ⁻¹' (P '' C) =
        ⋃ q : Λ ⧸ Γ.subgroupOf Λ, (fun g : G ↦ ((g * (q.out : G) : G) : G ⧸ Γ)) ⁻¹' C := by
      ext k
      rw [mem_iUnion]
      constructor
      · rintro ⟨c, hc, hk⟩
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
        obtain ⟨q, hq⟩ := hrep hk
        exact ⟨q, by rwa [mem_preimage, ← hq]⟩
      · rintro ⟨q, hq⟩
        exact ⟨_, hq, QuotientGroup.mk_mul_of_mem k q.out.property⟩
    rw [← QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.isClosed_preimage, hpre]
    exact isClosed_iUnion_of_finite fun q ↦
      hC.preimage (QuotientGroup.continuous_mk.comp (continuous_mul_const _))
  · refine (finite_range fun q : Λ ⧸ Γ.subgroupOf Λ ↦
      ((k * (q.out : G) : G) : G ⧸ Γ)).subset fun c hc ↦ ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    exact (hrep hc).imp fun _ ↦ Eq.symm

/-- **Commensurable subgroups are cocompact together.** -/
theorem Commensurable.compactSpace_quotient_iff [SeparatelyContinuousMul G]
    (h : Commensurable Γ Λ) : CompactSpace (G ⧸ Γ) ↔ CompactSpace (G ⧸ Λ) := by
  have : (Γ ⊓ Λ).IsFiniteRelIndex Γ := ⟨by rw [inf_relIndex_left]; exact h.right.relIndex_ne_zero⟩
  have : (Γ ⊓ Λ).IsFiniteRelIndex Λ := ⟨by rw [inf_relIndex_right]; exact h.left.relIndex_ne_zero⟩
  exact (compactSpace_quotient_iff_of_isFiniteRelIndex inf_le_left).symm.trans
    (compactSpace_quotient_iff_of_isFiniteRelIndex inf_le_right)

end Subgroup
