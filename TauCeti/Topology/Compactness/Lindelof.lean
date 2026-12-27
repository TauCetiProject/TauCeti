/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Lindelöf sets, proper maps and products with compact spaces

The preimage of a Lindelöf set under a closed map with Lindelöf fibres is Lindelöf
(`IsClosedMap.isLindelof_preimage`). This applies to proper maps
(`IsProperMap.isLindelof_preimage`), so the domain of a proper map to a Lindelöf space is Lindelöf
(`IsProperMap.lindelofSpace`). In particular, a pseudometrizable space with a proper map to a
second-countable space is second countable, since Lindelöf pseudometrizable spaces are.

The product `s ×ˢ t` of a Lindelöf set `s : Set X` and a compact set `t : Set Y` is Lindelöf
(`IsLindelof.prod_isCompact`), since the projection `X × t → X` is proper. Specializing to `univ`
yields the whole-space instance `TauCeti.lindelofSpace_prod_of_compactSpace`.

Products of two Lindelöf spaces need not be Lindelöf (the Sorgenfrey plane), so some
compactness assumption on one factor is needed. This is used for the levels `Xₙ × Δⁿ` of
geometric realizations, where `Δⁿ` is a topological simplex.

In a nonempty Lindelöf space, neighbourhoods `U x` of all points `x` are covered by the
neighbourhoods of a sequence of points (`TauCeti.exists_seq_iUnion_eq_univ_of_mem_nhds`), the
sequence form of `countable_cover_nhds` used to enumerate countable covers by local charts.

## References

* R. Engelking, *General Topology*, Revised and completed edition, Heldermann Verlag, 1989,
  Theorem 3.8.10.
-/

public section

open Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The preimage of a Lindelöf set under a closed map is Lindelöf if the fibres over its points are
Lindelöf. The map need not be continuous, and no separation axiom is needed. -/
theorem IsClosedMap.isLindelof_preimage {f : X → Y} (hf : IsClosedMap f) {s : Set Y}
    (hs : IsLindelof s) (hfs : ∀ y ∈ s, IsLindelof (f ⁻¹' {y})) : IsLindelof (f ⁻¹' s) := by
  refine isLindelof_of_countable_subcover fun U hUo hU ↦ ?_
  -- Countably many members of the cover contain the fibre over `y`, hence all fibres over a
  -- neighbourhood of `y`.
  have hfib (y : Y) (hy : y ∈ s) : ∃ t : Set _, t.Countable ∧ f ⁻¹' {y} ⊆ ⋃ i ∈ t, U i :=
    (hfs y hy).elim_countable_subcover U hUo <|
      (preimage_mono (singleton_subset_iff.2 hy)).trans hU
  choose t ht hty using hfib
  obtain ⟨c, hc, hsc⟩ := hs.elim_nhds_subcover' (fun y hy ↦ kernImage f (⋃ i ∈ t y hy, U i))
    fun y hy ↦ (isClosedMap_iff_kernImage.1 hf (isOpen_biUnion fun i _ ↦ hUo i)).mem_nhds
      (hty y hy)
  refine ⟨⋃ y ∈ c, t y.val y.property, hc.biUnion fun y _ ↦ ht _ _, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hsc hx)
  exact biUnion_subset_biUnion_left (subset_biUnion_of_mem (u := fun y : s ↦ t y y.property) hy)
    (hxy rfl)

/-- The preimage of a Lindelöf set under a proper map is Lindelöf. No separation axiom is
needed. -/
theorem IsProperMap.isLindelof_preimage {f : X → Y} (hf : IsProperMap f) {s : Set Y}
    (hs : IsLindelof s) : IsLindelof (f ⁻¹' s) :=
  hf.isClosedMap.isLindelof_preimage hs fun _ _ ↦
    (hf.isCompact_preimage isCompact_singleton).isLindelof

/-- The domain of a proper map to a Lindelöf space is Lindelöf. No separation axiom is needed. -/
theorem IsProperMap.lindelofSpace [LindelofSpace Y] {f : X → Y} (hf : IsProperMap f) :
    LindelofSpace X :=
  ⟨hf.isLindelof_preimage isLindelof_univ⟩

/-- The product of a Lindelöf set and a compact set is Lindelöf. -/
theorem IsLindelof.prod_isCompact {s : Set X} {t : Set Y} (hs : IsLindelof s) (ht : IsCompact t) :
    IsLindelof (s ×ˢ t) := by
  have := isCompact_iff_compactSpace.1 ht
  have h := (isProperMap_fst_of_compactSpace (Y := t) |>.isLindelof_preimage hs).image
    (continuous_id.prodMap continuous_subtypeVal)
  rwa [← prod_univ, prodMap_image_prod, image_id, image_univ, Subtype.range_coe] at h

/-- The product of a Lindelöf space and a compact space is Lindelöf. -/
instance TauCeti.lindelofSpace_prod_of_compactSpace [LindelofSpace X] [CompactSpace Y] :
    LindelofSpace (X × Y) where
  isLindelof_univ := by
    rw [← univ_prod_univ]
    exact isLindelof_univ.prod_isCompact isCompact_univ

/-- A nonempty Lindelöf space in which each point `x` has a neighbourhood `U x` is covered by the
neighbourhoods `U (s n)` of a sequence of points `s n`. -/
theorem TauCeti.exists_seq_iUnion_eq_univ_of_mem_nhds [LindelofSpace X] [Nonempty X]
    {U : X → Set X} (hU : ∀ x, U x ∈ 𝓝 x) : ∃ s : ℕ → X, ⋃ n, U (s n) = univ := by
  obtain ⟨t, htc, ht⟩ := countable_cover_nhds hU
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (ht.symm ▸ mem_univ x : x ∈ ⋃ y ∈ t, U y)
  obtain ⟨s, rfl⟩ := htc.exists_eq_range ⟨y, hy⟩
  exact ⟨s, by rwa [biUnion_range] at ht⟩
