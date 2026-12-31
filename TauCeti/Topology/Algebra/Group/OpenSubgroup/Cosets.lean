/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Compactness.Compact

/-!
# Finite sets meeting cosets of open subgroups

In a compact group with separately continuous multiplication, a finite subset of
any given dense set meets every right coset of each member of a finite collection
of open subgroups. The subgroups need not be normal.

In any group with continuous right translations, a compact set is covered by finitely many
translates `U x` of a neighbourhood `U` of `1`, for instance by finitely many cosets `H x` of an
open subgroup `H` (`IsCompact.exists_finite_subset_mul_of_mem_nhds_one`). If the multiplication is
separately continuous, a product of finitely many compact sets is also covered by finitely many
cosets `H x` (`Subgroup.exists_finite_list_prod_subset_mul_of_isCompact`). Such a product need not
be compact, since the multiplication need not be jointly continuous.
-/

public section

open scoped Pointwise Topology

/-- If the right translations of a group are continuous, then a compact set `C` is covered by
finitely many translates `U x` of a neighbourhood `U` of `1`, with `x ∈ C`. -/
theorem IsCompact.exists_finite_subset_mul_of_mem_nhds_one {G : Type*} [Group G]
    [TopologicalSpace G] [ContinuousConstSMul Gᵐᵒᵖ G] {C U : Set G} (hC : IsCompact C)
    (hU : U ∈ 𝓝 1) : ∃ F ⊆ C, F.Finite ∧ C ⊆ U * F := by
  obtain ⟨F, hFC, hF⟩ := hC.elim_nhds_subcover (fun x ↦ U * {x}) fun x _ ↦
    mul_singleton_mem_nhds_of_nhds_one x hU
  refine ⟨F, hFC, F.finite_toSet, hF.trans (Set.iUnion₂_subset fun x hx ↦ ?_)⟩
  exact Set.mul_subset_mul_left (Set.singleton_subset_iff.2 hx)

/-- A product of finitely many compact sets is covered by finitely many cosets `H x` of an open
subgroup `H`. If the multiplication is not jointly continuous, the product need not be compact. -/
theorem Subgroup.exists_finite_list_prod_subset_mul_of_isCompact {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] {H : Subgroup G} (hH : IsOpen (H : Set G))
    {l : List (Set G)} (hl : ∀ C ∈ l, IsCompact C) :
    ∃ F : Set G, F.Finite ∧ l.prod ⊆ (H : Set G) * F := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨{1}, Set.finite_singleton 1, by simp⟩
  | append_singleton l B ih =>
    obtain ⟨F, hF, hlF⟩ := ih fun C hC ↦ hl C (List.mem_append_left _ hC)
    -- `F * B` is a finite union of translates of `B`, hence compact
    have hFB : IsCompact (F * B) := by
      rw [← Set.iUnion_mul_left_image]
      exact hF.isCompact_biUnion fun x _ ↦ (hl B (by simp)).image (continuous_const_mul x)
    obtain ⟨F', -, hF', h⟩ := hFB.exists_finite_subset_mul_of_mem_nhds_one (hH.mem_nhds H.one_mem)
    refine ⟨F', hF', ?_⟩
    calc (l ++ [B]).prod = l.prod * B := by simp
      _ ⊆ (H : Set G) * (F * B) := by rw [← mul_assoc]; exact Set.mul_subset_mul_right hlF
      _ ⊆ (H : Set G) * ((H : Set G) * F') := Set.mul_subset_mul_left h
      _ = (H : Set G) * F' := by rw [← mul_assoc, coe_mul_coe]

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace G]
  {D : Set G}

/-- A dense set contains a finite set meeting every right coset of an open subgroup. -/
theorem Dense.exists_finset_mul_inv_mem (hD : Dense D)
    {H : Subgroup G} (ho : IsOpen (H : Set G)) :
    ∃ s : Finset G, ↑s ⊆ D ∧ ∀ g : G, ∃ x ∈ s, x * g⁻¹ ∈ H := by
  classical
  let U (x : D) := {g : G | x.val * g⁻¹ ∈ H}
  have hu (x : D) : IsOpen (U x) := by
    have he : U x = (· * x.val⁻¹) ⁻¹' (H : Set G) := by
      ext g
      simp only [U, Set.mem_ofPred, Set.mem_preimage, SetLike.mem_coe]
      rw [← H.inv_mem_iff, mul_inv_rev, inv_inv]
    rw [he]
    exact ho.preimage (continuous_mul_const _)
  have hc : Set.univ ⊆ ⋃ x, U x := by
    intro g _
    have hg : g ∈ (fun x ↦ x * g⁻¹) ⁻¹' (H : Set G) := by simp
    obtain ⟨x, hx, hxD⟩ := dense_iff_inter_open.mp hD _
      (ho.preimage (continuous_mul_const g⁻¹)) ⟨g, hg⟩
    exact Set.mem_iUnion.mpr ⟨⟨x, hxD⟩, hx⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hu hc
  refine ⟨s.image Subtype.val, ?_, fun g ↦ ?_⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact a.property
  obtain ⟨x, hx, hxg⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ g))
  exact ⟨x.val, Finset.mem_image_of_mem _ hx, hxg⟩

/-- A common finite set can be chosen for a finite collection of open subgroups. -/
theorem Dense.exists_finset_forall_mul_inv_mem (hD : Dense D)
    {S : Set (Subgroup G)} (hs : S.Finite) (ho : ∀ H ∈ S, IsOpen (H : Set G)) :
    ∃ s : Finset G, ↑s ⊆ D ∧ ∀ H ∈ S, ∀ g : G, ∃ x ∈ s, x * g⁻¹ ∈ H := by
  classical
  have : Fintype S := hs.fintype
  choose s hd h using fun H : S ↦ hD.exists_finset_mul_inv_mem (ho H.val H.property)
  refine ⟨Finset.univ.biUnion s, ?_, ?_⟩
  · intro x hx
    obtain ⟨H, _, hH⟩ := Finset.mem_biUnion.mp hx
    exact hd H hH
  intro H hH g
  let a : S := ⟨H, hH⟩
  obtain ⟨x, hx, he⟩ := h a g
  exact ⟨x, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hx⟩, he⟩
