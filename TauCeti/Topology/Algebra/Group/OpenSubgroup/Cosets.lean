/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Dynamics.Minimal
import Mathlib.Topology.Compactness.Compact
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Cosets of open subgroups

Let `G` be a group with separately continuous multiplication. For an open subgroup `U`, the function
`g ↦ g⁻¹ U` with values in the left cosets of `U` is locally constant, even if the inversion of `G`
is not continuous (`OpenSubgroup.isLocallyConstant_mk_inv`, with an additive version).

A product of finitely many compact subsets of `G` is covered by finitely many cosets `H x` of an
open subgroup `H` (`Subgroup.exists_finite_list_prod_subset_mul_of_isCompact`). The product need not
be compact, since the multiplication need not be jointly continuous.

If `G` is compact, a finite subset of any given dense set meets every right coset of each member of
a finite collection of open subgroups (`Dense.exists_finset_forall_mul_inv_mem`). The subgroups need
not be normal.
-/

public section

open scoped Pointwise

/-- For an open subgroup `U`, the function `g ↦ g⁻¹ U` is locally constant, even if the inversion is
not continuous. -/
@[to_additive /-- For an open additive subgroup `U`, the function `g ↦ -g + U` is locally constant,
even if the negation map is not continuous. -/]
theorem OpenSubgroup.isLocallyConstant_mk_inv {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (U : OpenSubgroup G) :
    IsLocallyConstant fun g : G ↦ ((g⁻¹ : G) : G ⧸ U.toSubgroup) :=
  U.isLocallyConstant_of_forall_mul_eq fun u hu g ↦ by simpa [QuotientGroup.eq] using hu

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
    -- so finitely many right translates of `H` cover it
    obtain ⟨I, hI⟩ := hFB.exists_finite_cover_smul Gᵐᵒᵖ hH ⟨1, H.one_mem⟩
    let F' : Set G := MulOpposite.unop '' (I : Set Gᵐᵒᵖ)
    have h : F * B ⊆ (H : Set G) * F' := hI.trans <| Set.iUnion₂_subset fun g hg ↦
      Set.op_smul_set_subset_mul (Set.mem_image_of_mem _ hg)
    refine ⟨F', I.finite_toSet.image _, ?_⟩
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
