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
An open homomorphism into a preconnected group is surjective, and a discrete normal subgroup of a
preconnected group is central. If the commutator subgroup of a topological group is discrete, then
its identity component is central.

## Main results

* `MonoidHomClass.eq_of_eventuallyEq_one`: agreement near the identity gives global equality.
* `MonoidHom.surjective_of_isOpenMap` and `AddMonoidHom.surjective_of_isOpenMap`: an open
  homomorphism into a preconnected group is onto.
* `Subgroup.le_center_of_discreteTopology`: a discrete normal subgroup of a preconnected group is
  central.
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
