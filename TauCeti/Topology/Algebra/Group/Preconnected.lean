/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Homomorphisms and preconnected topological groups

This file records a local-to-global principle for monoid homomorphisms from a preconnected
topological group: two such homomorphisms that agree near the identity agree everywhere.
An open homomorphism into a preconnected group is surjective. If a homomorphism from a preconnected
group has totally disconnected kernel, then every element with central image is central; in
particular, a totally disconnected normal subgroup of a preconnected group is central. If the
commutator subgroup of a topological group is discrete, then its identity component is central.

A proper subgroup of a preconnected group has empty interior. Applied to the centre and to
centralizers, this shows that in a noncommutative preconnected group the pairs that do not commute
are dense.

## Main results

* `MonoidHomClass.eq_of_eventuallyEq_one`: agreement near the identity gives global equality.
* `MonoidHom.surjective_of_isOpenMap` and `AddMonoidHom.surjective_of_isOpenMap`: an open
  homomorphism into a preconnected group is onto.
* `MonoidHom.comap_center_le_center`: if the source of a homomorphism is preconnected and the kernel
  is totally disconnected, every element with central image is central.
* `Subgroup.le_center_of_totallyDisconnectedSpace`: a totally disconnected normal subgroup of a
  preconnected group is central.
* `Subgroup.dense_compl_of_ne_top`: the complement of a proper subgroup of a preconnected group is
  dense.
* `TauCeti.dense_setOf_not_commute`: in a noncommutative preconnected group the noncommuting pairs
  are dense.
* `Subgroup.connectedComponentOfOne_le_center_of_discreteTopology_commutator`: the identity
  component of a topological group with discrete commutator subgroup is central.
-/

public section

open Filter
open scoped Topology commutatorElement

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

/-- **The preimage of the centre is central.** If the kernel of a homomorphism from a connected
topological group is totally disconnected, for instance finite in a Hausdorff group, then every
element with central image is central. No topology on the target is involved. -/
@[to_additive /-- If the kernel of an additive homomorphism from a connected topological additive
group is totally disconnected, then every element with central image is central. -/]
theorem MonoidHom.comap_center_le_center {G M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PreconnectedSpace G] [Group M] (f : G →* M)
    [TotallyDisconnectedSpace f.ker] : (Subgroup.center M).comap f ≤ Subgroup.center G := by
  intro z hz
  -- The commutator with `z` is a continuous map from `G` to the kernel, so it is constant.
  have hker (g : G) : ⁅g, z⁆ ∈ f.ker := by
    rw [mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact Subgroup.mem_center_iff.mp hz (f g)
  let c (g : G) : f.ker := ⟨⁅g, z⁆, hker g⟩
  have hc : Continuous c := by simp only [c, commutatorElement_def]; fun_prop
  refine Subgroup.mem_center_iff.mpr fun g ↦ ?_
  have h : ⁅g, z⁆ = ⁅(1 : G), z⁆ :=
    congrArg Subtype.val ((isPreconnected_range hc).subsingleton ⟨g, rfl⟩ ⟨1, rfl⟩)
  rwa [commutatorElement_one_left, commutatorElement_eq_one_iff_mul_comm] at h

/-- **A totally disconnected normal subgroup of a preconnected topological group is central.** This
applies in particular to discrete normal subgroups. -/
@[to_additive /-- A totally disconnected normal additive subgroup of a preconnected additive
topological group is central. This applies in particular to discrete normal additive
subgroups. -/]
theorem Subgroup.le_center_of_totallyDisconnectedSpace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PreconnectedSpace G] (N : Subgroup G) [N.Normal]
    [TotallyDisconnectedSpace N] : N ≤ Subgroup.center G := by
  -- `N` is the kernel of the projection to `G ⧸ N`, so its elements have central image `1`.
  have : TotallyDisconnectedSpace (QuotientGroup.mk' N).ker := by
    rwa [QuotientGroup.ker_mk']
  calc N = (QuotientGroup.mk' N).ker := (QuotientGroup.ker_mk' N).symm
    _ ≤ (Subgroup.center (G ⧸ N)).comap (QuotientGroup.mk' N) := Subgroup.ker_le_comap _ _
    _ ≤ Subgroup.center G := (QuotientGroup.mk' N).comap_center_le_center

/-- **The complement of a proper subgroup of a preconnected group is dense.** -/
@[to_additive /-- **The complement of a proper additive subgroup of a preconnected additive group is
dense.** -/]
theorem Subgroup.dense_compl_of_ne_top {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [PreconnectedSpace G] {H : Subgroup G} (hne : H ≠ ⊤) :
    Dense (H : Set G)ᶜ := by
  -- A subgroup with nonempty interior is open, hence clopen, hence everything.
  refine interior_eq_empty_iff_dense_compl.1 (Set.not_nonempty_iff_eq_empty.1 ?_)
  rintro ⟨x, hx⟩
  have hopen : IsOpen (H : Set G) := H.isOpen_of_mem_nhds (mem_interior_iff_mem_nhds.1 hx)
  exact hne (SetLike.coe_injective
    (IsClopen.eq_univ ⟨H.isClosed_of_isOpen hopen, hopen⟩ ⟨1, H.one_mem⟩))

/-- **Noncommuting pairs are dense** in a noncommutative preconnected group. -/
theorem TauCeti.dense_setOf_not_commute {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [PreconnectedSpace G] (hG : Subgroup.center G ≠ ⊤) :
    Dense {p : G × G | ¬Commute p.1 p.2} := by
  -- The centre is a proper subgroup, so `b` can be moved to a noncentral `b'`; then the
  -- centralizer of `b'` is a proper subgroup, so `a` can be moved out of it.
  rw [dense_iff_inter_open]
  rintro W hW ⟨⟨a, b⟩, hab⟩
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := isOpen_prod_iff.1 hW a b hab
  obtain ⟨b', hb'V, hb'⟩ := (Subgroup.dense_compl_of_ne_top hG).inter_open_nonempty V hV ⟨b, hbV⟩
  have hcent : Dense (Subgroup.centralizer {b'} : Set G)ᶜ := Subgroup.dense_compl_of_ne_top fun h ↦
    hb' (Subgroup.centralizer_eq_top_iff_subset.1 h (Set.mem_singleton b'))
  obtain ⟨a', ha'U, ha'⟩ := hcent.inter_open_nonempty U hU ⟨a, haU⟩
  exact ⟨(a', b'), hUV ⟨ha'U, hb'V⟩, fun h ↦ ha' (Subgroup.mem_centralizer_singleton_iff.2 h)⟩

/-- **The identity component of a topological group with discrete commutator subgroup is
central.** For instance, the commutator subgroup is discrete if the group is Hausdorff and has a
homomorphism with finite kernel to a commutative group. -/
@[to_additive /-- **The identity component of an additive topological group with discrete commutator
subgroup is central.** -/]
theorem Subgroup.connectedComponentOfOne_le_center_of_discreteTopology_commutator {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology (_root_.commutator G)] :
    Subgroup.connectedComponentOfOne G ≤ Subgroup.center G := by
  intro a ha
  rw [Subgroup.mem_center_iff]
  intro g
  -- The commutators `⁅a, g⁆` depend continuously on `a`, in the discrete commutator subgroup.
  have h : ⁅a, g⁆ = ⁅(1 : G), g⁆ := isPreconnected_connectedComponent.constant_of_mapsTo
    (T := (_root_.commutator G : Set G)) (f := fun a ↦ ⁅a, g⁆)
    (isDiscrete_iff_discreteTopology.2 inferInstance)
    (by simp only [commutatorElement_def]; fun_prop)
    (fun a _ ↦ Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top g))
    ha mem_connectedComponent
  rw [commutatorElement_one_left, commutatorElement_eq_one_iff_mul_comm] at h
  exact h.symm
