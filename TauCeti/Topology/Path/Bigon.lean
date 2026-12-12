/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Path.Basic
public import TauCeti.Topology.JordanCurve.Path

/-!
# Extracting a simple bigon from two arcs

Two injective paths with the same endpoints, one of which has a point outside the other's
range, contain two subarcs meeting exactly at two distinct endpoints. Their union is a Jordan
curve. The subarcs are actual restrictions, so any geometric properties preserved under
restriction remain available.

This provides the closed-curve input for constructing disk boundaries from intersecting
geodesic arcs. It requires no minimizing-distance hypothesis on the arcs.

* `Path.exists_subpaths_range_inter_eq_pair` extracts the two subarcs and their endpoint equations.
* `Path.exists_isJordanCurve_subpath_union_subpath` gives the Jordan curve they bound.
-/

public section

open Function Set

namespace Path

variable {X : Type*} [TopologicalSpace X] [T2Space X] {x y : X}

/-- Two paths with common endpoints, the first injective and having a point outside the
second's range, contain subpaths meeting exactly at two distinct endpoints. The chosen point
lies strictly between the first subpath's parameters. The second subpath may run backwards. -/
theorem exists_subpaths_range_inter_eq_pair (γ δ : Path x y) (hγ : Injective γ)
    {t : unitInterval} (ht : γ t ∉ range δ) :
    ∃ a b c d : unitInterval, a < t ∧ t < b ∧ c ≠ d ∧ γ a = δ c ∧ γ b = δ d ∧
      range (γ.subpath a b) ∩ range (δ.subpath c d) = {γ a, γ b} := by
  obtain ⟨a, b, hat, htb, ⟨c, hc⟩, ⟨d, hd⟩, hmeet⟩ :=
    γ.exists_subpath_range_inter_eq_pair (isCompact_range δ.continuous).isClosed
      δ.source_mem_range δ.target_mem_range ht
  have hcd : c ≠ d := fun h ↦ (hat.trans htb).ne (hγ (hc.symm.trans (h ▸ hd)))
  refine ⟨a, b, c, d, hat, htb, hcd, hc.symm, hd.symm, Subset.antisymm ?_ ?_⟩
  · exact (inter_subset_inter_right _ (δ.range_subpath_subset c d)).trans_eq hmeet
  · rintro _ (rfl | rfl)
    · exact ⟨(γ.subpath a b).source_mem_range, hc ▸ (δ.subpath c d).source_mem_range⟩
    · exact ⟨(γ.subpath a b).target_mem_range, hd ▸ (δ.subpath c d).target_mem_range⟩

/-- Two injective paths with common endpoints and a point of the first outside the second
contain a simple bigon: two subpaths with common distinct endpoints whose union is a Jordan
curve. The first subpath contains the chosen point in its interior. -/
theorem exists_isJordanCurve_subpath_union_subpath (γ δ : Path x y)
    (hγ : Injective γ) (hδ : Injective δ) {t : unitInterval} (ht : γ t ∉ range δ) :
    ∃ a b c d : unitInterval, a < t ∧ t < b ∧ γ a = δ c ∧ γ b = δ d ∧
      TauCeti.IsJordanCurve (range (γ.subpath a b) ∪ range (δ.subpath c d)) := by
  obtain ⟨a, b, c, d, hat, htb, hcd, hc, hd, hmeet⟩ :=
    γ.exists_subpaths_range_inter_eq_pair δ hγ ht
  let β := (δ.subpath c d).cast hc hd
  have hβ : (β : unitInterval → X) = δ.subpath c d := Path.cast_coe _ _ _
  have hiβ : Injective β := hβ ▸ δ.injective_subpath hδ hcd
  have hmβ : range (γ.subpath a b) ∩ range β = {γ a, γ b} := hβ ▸ hmeet
  refine ⟨a, b, c, d, hat, htb, hc, hd, ?_⟩
  have hJ := TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair
    (γ.injective_subpath hγ (hat.trans htb).ne) hiβ hmβ
  rwa [hβ] at hJ

end Path
