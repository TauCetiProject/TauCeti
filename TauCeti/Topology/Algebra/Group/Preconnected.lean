/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Homomorphisms and preconnected topological groups

This file records a local-to-global principle for monoid homomorphisms from a preconnected
topological group: two such homomorphisms that agree near the identity agree everywhere.
An open homomorphism into a preconnected group is surjective, and a discrete normal subgroup of a
preconnected group is central.

A proper closed subgroup of a preconnected group has empty interior. Applied to the centre and to
centralizers, this shows that in a noncommutative preconnected Hausdorff group the pairs that do not
commute are dense.

## Main results

* `MonoidHomClass.eq_of_eventuallyEq_one`: agreement near the identity gives global equality.
* `MonoidHom.surjective_of_isOpenMap` and `AddMonoidHom.surjective_of_isOpenMap`: an open
  homomorphism into a preconnected group is onto.
* `Subgroup.le_center_of_discreteTopology`: a discrete normal subgroup of a preconnected group is
  central.
* `Subgroup.dense_compl_of_isClosed`: the complement of a proper closed subgroup of a preconnected
  group is dense.
* `TauCeti.dense_setOf_not_commute`: in a noncommutative preconnected Hausdorff group the
  noncommuting pairs are dense.
-/

public section

open Filter
open scoped Topology

/-- Two monoid homomorphisms from a preconnected topological group that agree near the identity
agree everywhere. -/
@[to_additive /-- Two additive monoid homomorphisms from a preconnected additive topological group
that agree near zero agree everywhere. -/]
theorem MonoidHomClass.eq_of_eventuallyEq_one
    {F G M : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
    [PreconnectedSpace G] [Monoid M] [FunLike F G M] [MonoidHomClass F G M]
    {φ ψ : F} (h : φ =ᶠ[𝓝 (1 : G)] ψ) : φ = ψ := by
  -- Membership in the equality locus is pointwise equality, so `h` says it is a neighbourhood
  -- of `1`; an open subgroup is clopen, hence everything in a preconnected group.
  let S := (φ : G →* M).eqLocus ψ
  have hopen : IsOpen (S : Set G) := S.isOpen_of_mem_nhds h
  have huniv := IsClopen.eq_univ ⟨S.isClosed_of_isOpen hopen, hopen⟩ ⟨1, S.one_mem⟩
  exact DFunLike.ext _ _ fun g => Set.eq_univ_iff_forall.1 huniv g

/-- An open homomorphism into a preconnected group is surjective. -/
@[to_additive /-- An open additive homomorphism into a preconnected additive group is
surjective. -/]
theorem MonoidHom.surjective_of_isOpenMap {G K : Type*} [Group G] [TopologicalSpace G]
    [Group K] [TopologicalSpace K] [SeparatelyContinuousMul K] [PreconnectedSpace K]
    (f : G →* K) (hf : IsOpenMap f) : Function.Surjective f := by
  have hopen : IsOpen (f.range : Set K) := hf.isOpen_range
  have hclopen : IsClopen (f.range : Set K) := ⟨f.range.isClosed_of_isOpen hopen, hopen⟩
  have hfull := hclopen.eq_univ ⟨1, f.range.one_mem⟩
  exact Set.range_eq_univ.mp hfull

/-- **A discrete normal subgroup of a preconnected topological group is central.** -/
@[to_additive /-- A discrete normal additive subgroup of a preconnected additive topological group
is central. -/]
theorem Subgroup.le_center_of_discreteTopology {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [ContinuousInv G] [PreconnectedSpace G] (N : Subgroup G) [N.Normal]
    [DiscreteTopology N] : N ≤ Subgroup.center G := by
  intro n hn
  rw [Subgroup.mem_center_iff]
  intro g
  -- The conjugates of `n` depend continuously on `g` and lie in the discrete subgroup `N`.
  let c : G → N := fun g ↦ ⟨g * n * g⁻¹, Subgroup.Normal.conj_mem n hn g⟩
  have hc : Continuous c := by fun_prop
  have hconj : g * n * g⁻¹ = n := by
    simpa [c] using congrArg Subtype.val (hc.isConst_of_preconnectedSpace g 1)
  calc g * n = g * n * g⁻¹ * g := (inv_mul_cancel_right _ g).symm
    _ = n * g := by rw [hconj]

/-- **The complement of a proper closed subgroup of a preconnected group is dense**: a subgroup with
nonempty interior is open, hence clopen, hence everything. -/
@[to_additive /-- **The complement of a proper closed additive subgroup of a preconnected additive
group is dense**: a subgroup with nonempty interior is open, hence clopen, hence everything. -/]
theorem Subgroup.dense_compl_of_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [PreconnectedSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G))
    (hne : H ≠ ⊤) : Dense (H : Set G)ᶜ := by
  refine interior_eq_empty_iff_dense_compl.1 (Set.not_nonempty_iff_eq_empty.1 ?_)
  rintro ⟨x, hx⟩
  have hopen : IsOpen (H : Set G) := H.isOpen_of_mem_nhds (mem_interior_iff_mem_nhds.1 hx)
  exact hne (SetLike.coe_injective (IsClopen.eq_univ ⟨hH, hopen⟩ ⟨1, H.one_mem⟩))

/-- **Noncommuting pairs are dense** in a noncommutative preconnected Hausdorff group. The centre is
a proper closed subgroup, so `b` can be moved to a noncentral `b'`; then the centralizer of `b'` is
a proper closed subgroup, so `a` can be moved out of it. -/
theorem TauCeti.dense_setOf_not_commute {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [T2Space G] [PreconnectedSpace G] (hG : ∃ a b : G, ¬Commute a b) :
    Dense {p : G × G | ¬Commute p.1 p.2} := by
  obtain ⟨a₀, b₀, h₀⟩ := hG
  have hcenter : Dense (Subgroup.center G : Set G)ᶜ := by
    refine Subgroup.dense_compl_of_isClosed ?_ fun h ↦ h₀ ?_
    · rw [Subgroup.coe_center, ← Set.centralizer_univ]
      exact Set.isClosed_centralizer _
    · exact Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top b₀) a₀
  rw [dense_iff_inter_open]
  rintro W hW ⟨⟨a, b⟩, hab⟩
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := isOpen_prod_iff.1 hW a b hab
  obtain ⟨b', hb'V, hb'⟩ := hcenter.inter_open_nonempty V hV ⟨b, hbV⟩
  have hcent : Dense (Subgroup.centralizer {b'} : Set G)ᶜ := by
    refine Subgroup.dense_compl_of_isClosed (Set.isClosed_centralizer _) fun h ↦ hb' ?_
    refine Subgroup.mem_center_iff.2 fun c ↦ ?_
    exact (Subgroup.mem_centralizer_singleton_iff.1 (h ▸ Subgroup.mem_top c))
  obtain ⟨a', ha'U, ha'⟩ := hcent.inter_open_nonempty U hU ⟨a, haU⟩
  exact ⟨(a', b'), hUV ⟨ha'U, hb'V⟩, fun h ↦ ha' (Subgroup.mem_centralizer_singleton_iff.2 h)⟩
