/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyFinite

/-!
# Locally finite families on disjoint unions

Locally finite families on the summands of a topological disjoint union combine into one locally
finite family, even when neither the set of summands nor the individual families are finite.

Closed maps with locally finite ranges induce a closed map on the disjoint union
(`LocallyFinite.isClosedMap_sigma`). Continuous closed maps covering the target with
locally finite ranges induce a quotient
map from the disjoint union (`LocallyFinite.isQuotientMap_sigma`).
-/

public section

open Set Topology

/-- The union of locally finite families in the summands of a disjoint union is locally finite,
with the family indexed by the disjoint union of the original index types. -/
theorem LocallyFinite.sigmaMk_image {ι : Type*} {X I : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {s : ∀ i, I i → Set (X i)}
    (hs : ∀ i, LocallyFinite (s i)) :
    LocallyFinite fun j : Σ i, I i ↦ Sigma.mk j.1 '' s j.1 j.2 := by
  rintro ⟨i, x⟩
  obtain ⟨U, hU, hfin⟩ := hs i x
  refine ⟨Sigma.mk i '' U, IsOpenEmbedding.sigmaMk.image_mem_nhds.mpr hU,
    (hfin.image (Sigma.mk i)).subset ?_⟩
  rintro ⟨j, a⟩ ⟨_, ⟨y, hy, rfl⟩, z, hz, he⟩
  obtain rfl : i = j := congrArg Sigma.fst he
  have hzy : z = y := sigma_mk_injective he
  exact ⟨a, ⟨y, hy, hzy ▸ hz⟩, rfl⟩

/-- Closed maps with locally finite ranges induce a closed map from the disjoint union. -/
theorem LocallyFinite.isClosedMap_sigma {ι M : Type*} {X : ι → Type*}
    [TopologicalSpace M] [∀ i, TopologicalSpace (X i)] {f : ∀ i, X i → M}
    (hl : LocallyFinite fun i ↦ range (f i)) (hf : ∀ i, IsClosedMap (f i)) :
    IsClosedMap (fun x : Σ i, X i ↦ f x.1 x.2) := by
  intro s hs
  rw [← iUnion_image_preimage_sigma_mk_eq_self s, image_iUnion]
  simp only [← image_comp, Function.comp_def]
  exact (hl.subset fun i ↦ image_subset_range _ _).isClosed_iUnion fun i ↦
    hf i _ (hs.preimage continuous_sigmaMk)

/-- Continuous closed maps whose ranges form a locally finite cover give a quotient map
from the disjoint union of their domains. -/
theorem LocallyFinite.isQuotientMap_sigma {ι M : Type*} {X : ι → Type*}
    [TopologicalSpace M] [∀ i, TopologicalSpace (X i)] {f : ∀ i, X i → M}
    (hl : LocallyFinite fun i ↦ range (f i)) (hc : ∀ i, Continuous (f i))
    (hf : ∀ i, IsClosedMap (f i)) (hu : ⋃ i, range (f i) = univ) :
    IsQuotientMap (fun x : Σ i, X i ↦ f x.1 x.2) := by
  refine (hl.isClosedMap_sigma hf).isQuotientMap (continuous_sigma_iff.mpr hc) ?_
  rw [← range_eq_univ, range_sigma_eq_iUnion_range]
  exact hu
