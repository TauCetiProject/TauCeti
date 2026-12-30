/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Compactness.Compact
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Finite sets meeting cosets of open subgroups

In a compact group with separately continuous multiplication, a finite subset of
any given dense set meets every right coset of each member of a finite collection
of open subgroups. The subgroups need not be normal.

In a group that need not be compact, a compact set meets only finitely many left cosets of an open
subgroup, so finitely many points represent these cosets, each of them once
(`IsCompact.exists_finset_existsUnique_inv_mul_mem`).
-/

public section

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- **Representatives of the cosets that meet a compact set.** For a compact set `C` and an open
subgroup `J` there is a finite set that contains exactly one element of the left coset `h J`, for
every `h ∈ C`. -/
theorem IsCompact.exists_finset_existsUnique_inv_mul_mem {C : Set G} (hC : IsCompact C)
    {J : Subgroup G} (hJ : IsOpen (J : Set G)) :
    ∃ t : Finset G, ∀ h ∈ C, ∃! s, s ∈ t ∧ s⁻¹ * h ∈ J := by
  classical
  have hfin := hC.finite_image_mk ⟨J, hJ⟩
  refine ⟨hfin.toFinset.image Quotient.out, fun h hh ↦ ⟨(h : G ⧸ J).out,
    ⟨Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 (Set.mem_image_of_mem _ hh)),
      QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩, ?_⟩⟩
  rintro _ ⟨hs, hsh⟩
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hs
  rw [← QuotientGroup.eq.2 hsh, QuotientGroup.out_eq']

variable [CompactSpace G] {D : Set G}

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
