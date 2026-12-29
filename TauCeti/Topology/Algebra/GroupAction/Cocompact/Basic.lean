/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Cocompact actions

An action on a topological space is cocompact if the translates of a compact set cover
that space. For group actions this implies compactness of the orbit space. The converse
holds for actions by homeomorphisms on weakly locally compact spaces. An action is also cocompact
when it permutes, with finitely many orbits, the members of a family of compact sets that covers the
space.

For a subgroup `Γ` of a topological group `G`, compactness of `G ⧸ Γ` can be read on a space `X` on
which `G` acts with a proper surjective orbit map, for instance `X = G ⧸ K` with `K` compact.

## Main results

* `TauCeti.isCocompactAction_of_finite_orbitRelQuotient`: an action permuting a compact cover with
  finitely many orbits is cocompact.
* `TauCeti.compactSpace_quotient_iff_compactSpace_orbitRelQuotient`: if an orbit map `G → X` is
  proper and surjective, then `G ⧸ Γ` is compact exactly when `Γ \ X` is.
* `TauCeti.compactSpace_quotient_iff_compactSpace_orbitRelQuotient_quotient`: for `K` compact,
  `G ⧸ Γ` is compact exactly when the double coset space `Γ \ G / K` is.
* `QuotientGroup.compactSpace_of_isCompact_subgroup_mul_eq_univ`: if `Γ * K = G` for a compact set
  `K`, then `G ⧸ Γ` is compact, for any topology on the group `G` with continuous inversion.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory* (2018), §5.6.
-/

public section

open Set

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

open scoped Pointwise in
/-- An action is cocompact exactly when the union of the translates of some compact subset is the
whole space. -/
@[to_additive isCocompactAddAction_iff_iUnion_vadd_eq_univ /-- An additive action is cocompact
exactly when the union of the translates of some compact subset is the whole space. -/]
theorem isCocompactAction_iff_iUnion_smul_eq_univ :
    IsCocompactAction G X ↔ ∃ K : Set X, IsCompact K ∧ ⋃ g : G, g • K = univ := by
  simp [isCocompactAction_def, eq_univ_iff_forall, mem_smul_set]

variable {H Y : Type*} [Group H] [TopologicalSpace Y] [MulAction H Y]

section CompactFamily

open scoped Pointwise

variable {ι : Type*} [MulAction H ι] [Finite (MulAction.orbitRel.Quotient H ι)] {U K : ι → Set Y}

/-- Let `H` act on an index type `ι` with finitely many orbits, and let `U` and `K` be families of
subsets indexed by `ι`, each `K i` compact, such that `U (g • i)` lies in `g • K i`. Then the
translates of a single compact subset of `⋃ i, K i` cover `⋃ i, U i`. -/
@[to_additive /-- Let `H` act additively on an index type `ι` with finitely many orbits, and let `U`
and `K` be families of subsets indexed by `ι`, each `K i` compact, such that `U (g +ᵥ i)` lies in
`g +ᵥ K i`. Then the translates of a single compact subset of `⋃ i, K i` cover `⋃ i, U i`. -/]
theorem exists_isCompact_iUnion_subset_iUnion_smul (hK : ∀ i, IsCompact (K i))
    (hUK : ∀ (g : H) (i : ι), U (g • i) ⊆ g • K i) :
    ∃ L : Set Y, IsCompact L ∧ L ⊆ ⋃ i, K i ∧ ⋃ i, U i ⊆ ⋃ g : H, g • L := by
  refine ⟨⋃ q : MulAction.orbitRel.Quotient H ι, K q.out, isCompact_iUnion fun q ↦ hK _,
    iUnion_subset fun q ↦ subset_iUnion K _, iUnion_subset fun i ↦ ?_⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_out_eq (G := H) (y := i) rfl
  calc U i = U (g • Quotient.out _) := by rw [hg]
    _ ⊆ g • K _ := hUK g _
    _ ⊆ _ := subset_iUnion_of_subset g <| smul_set_mono <|
      subset_iUnion (fun q : MulAction.orbitRel.Quotient H ι ↦ K q.out) _

/-- If an invariant family of compact subsets covers the space and has finitely many orbits, the
action is cocompact. -/
@[to_additive isCocompactAddAction_of_finite_orbitRelQuotient /-- If an invariant family of compact
subsets covers the space and has finitely many orbits, the additive action is cocompact. -/]
theorem isCocompactAction_of_finite_orbitRelQuotient (hK : ∀ i, IsCompact (K i))
    (hsmul : ∀ (g : H) (i : ι), K (g • i) = g • K i) (hcover : ⋃ i, K i = univ) :
    IsCocompactAction H Y := by
  obtain ⟨L, hL, -, h⟩ := exists_isCompact_iUnion_subset_iUnion_smul hK fun g i ↦ (hsmul g i).subset
  exact (isCocompactAction_iff_iUnion_smul_eq_univ H Y).2
    ⟨L, hL, univ_subset_iff.1 (hcover ▸ h)⟩

end CompactFamily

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
  suffices h : IsProperMap P from h.compactSpace
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨hPc, fun C hC ↦ ?_,
    hπ.surjective.forall.2 fun x ↦ ?_⟩
  · have h : π ⁻¹' (P '' C) = (fun g : G ↦ g⁻¹ • x₀) '' ((↑) ⁻¹' C) := by
      ext x
      constructor
      · rintro ⟨q, hq, hx⟩
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        rw [hP] at hx
        obtain ⟨γ, hγ, hx⟩ := hπ'.1 hx
        refine ⟨g * γ, ?_, by simp [mul_smul, ← hx]⟩
        rwa [mem_preimage, QuotientGroup.mk_mul_of_mem g hγ]
      · rintro ⟨g, hg, rfl⟩
        exact ⟨g, hg, hP g⟩
    rw [← hπ.isQuotientMap.isClosed_preimage, h]
    exact hp'.isClosedMap _ (hC.preimage QuotientGroup.continuous_mk)
  · have h : P ⁻¹' {π x} = (↑) '' ((fun g : G ↦ g⁻¹ • x₀) ⁻¹' {x}) := by
      ext q
      constructor
      · intro hq
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        rw [mem_preimage, mem_singleton_iff, hP] at hq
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

namespace QuotientGroup

open scoped Pointwise

/-- If the left `Γ`-translates of a compact set `K` cover `G` and inversion is continuous, then
`G ⧸ Γ` is compact. This is `QuotientGroup.compactSpace_of_isCompact_mul_eq_univ` for the compact
set `K⁻¹`. -/
@[to_additive /-- If the left `Γ`-translates of a compact set `K` cover `G` and negation is
continuous, then `G ⧸ Γ` is compact. This is
`QuotientAddGroup.compactSpace_of_isCompact_add_eq_univ` for the compact set `-K`. -/]
theorem compactSpace_of_isCompact_subgroup_mul_eq_univ {G : Type*} [Group G] {Γ : Subgroup G}
    [TopologicalSpace G] [ContinuousInv G] {K : Set G} (hK : IsCompact K)
    (hΓK : (Γ : Set G) * K = univ) : CompactSpace (G ⧸ Γ) :=
  compactSpace_of_isCompact_mul_eq_univ hK.inv <| by
    rw [← inv_univ, ← hΓK, mul_inv_rev, inv_coe_set]

end QuotientGroup
