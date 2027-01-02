/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Topology.Sets.Compacts

/-!
# The trace of a compact subset of a one-point compactification

Let `Z ⊆ M` be a subset of a topological space, with one-point compactification
`Z⁺ = Z ∪ {∞}` (`OnePoint Z`). A compact set `K ⊆ Z⁺` has a trace `K ∩ Z` in `M`, the points of
`Z` that lie in `K` (`TauCeti.onePointPreimage`). This trace is monotone in `K` and sends `⊥`,
`⊤` and `⊔` to `∅`, `Z` and `∪`, the singleton of a point `z` of `Z` to `{z}`, and the singleton of
`∞` to `∅`. When `Z⁺` is Hausdorff it also sends `⊓` to `∩`, and the trace is closed in `M` when
`Z` is (`TauCeti.isClosed_onePointPreimage`); moreover a compact subset of `M` which misses the
trace of `K` misses that of a compact neighbourhood of `K`
(`TauCeti.exists_mem_compactNhds_disjoint_onePointPreimage`). It is how sheaf-theoretic data on `M`
along a closed, possibly noncompact, set `Z` is transported to the compact space `Z⁺`.

## Main definitions

* `TauCeti.onePointPreimage`: the trace `K ↦ K ∩ Z` in `M` of the compact subsets of `Z⁺`.
-/

public section

open Set TopologicalSpace

universe w

namespace TauCeti

variable {M : Type w} [TopologicalSpace M]

/-- The trace `K ∩ Z` in `M` of a compact subset `K` of the one-point compactification `Z⁺` of a
subset `Z ⊆ M`: the points of `Z` that lie in `K`. -/
def onePointPreimage (Z : Set M) : Compacts (OnePoint Z) →o Set M where
  toFun K := {x | ∃ h : x ∈ Z, ((⟨x, h⟩ : Z) : OnePoint Z) ∈ K}
  monotone' _ _ h _ := fun ⟨hx, hK⟩ ↦ ⟨hx, h hK⟩

variable {Z : Set M}

@[simp]
lemma mem_onePointPreimage {K : Compacts (OnePoint Z)} {x : M} :
    x ∈ onePointPreimage Z K ↔ ∃ h : x ∈ Z, ((⟨x, h⟩ : Z) : OnePoint Z) ∈ K :=
  Iff.rfl

/-- A point of `Z` lies in the trace `K ∩ Z` exactly when it lies in `K`. -/
lemma coe_mem_onePointPreimage {K : Compacts (OnePoint Z)} {z : Z} :
    (z : M) ∈ onePointPreimage Z K ↔ (z : OnePoint Z) ∈ K :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨z.property, h⟩⟩

/-- The trace `K ∩ Z` lies in `Z`. -/
lemma onePointPreimage_subset (K : Compacts (OnePoint Z)) : onePointPreimage Z K ⊆ Z :=
  fun _ h ↦ h.1

/-- The trace `K ∩ Z` is the image in `M` of the preimage of `K` in `Z`. -/
lemma onePointPreimage_eq_image (K : Compacts (OnePoint Z)) :
    onePointPreimage Z K = Subtype.val '' (((↑) : Z → OnePoint Z) ⁻¹' (K : Set (OnePoint Z))) := by
  ext; simp

/-- The trace of the image in `Z⁺` of a compact subset of `Z` is its image in `M`. -/
@[simp]
lemma onePointPreimage_map_coe (K : Compacts Z) :
    onePointPreimage Z (K.map _ OnePoint.continuous_coe) = Subtype.val '' (K : Set Z) := by
  rw [onePointPreimage_eq_image, Compacts.coe_map, OnePoint.coe_injective.preimage_image]

@[simp]
lemma onePointPreimage_bot : onePointPreimage Z ⊥ = ∅ := by
  ext; simp [← SetLike.mem_coe]

@[simp]
lemma onePointPreimage_top : onePointPreimage Z ⊤ = Z := by
  ext; simp [← SetLike.mem_coe]

@[simp]
lemma onePointPreimage_sup (K L : Compacts (OnePoint Z)) :
    onePointPreimage Z (K ⊔ L) = onePointPreimage Z K ∪ onePointPreimage Z L := by
  ext; simp [← SetLike.mem_coe, exists_or]

@[simp]
lemma onePointPreimage_inf [T2Space (OnePoint Z)] (K L : Compacts (OnePoint Z)) :
    onePointPreimage Z (K ⊓ L) = onePointPreimage Z K ∩ onePointPreimage Z L := by
  ext
  simp only [mem_onePointPreimage, ← SetLike.mem_coe, Compacts.coe_inf, mem_inter_iff]
  exact ⟨fun ⟨h, hK, hL⟩ ↦ ⟨⟨h, hK⟩, h, hL⟩, fun ⟨⟨h, hK⟩, _, hL⟩ ↦ ⟨h, hK, hL⟩⟩

@[simp]
lemma onePointPreimage_singleton_coe (z : Z) :
    onePointPreimage Z {(z : OnePoint Z)} = {(z : M)} := by
  ext; simp [← SetLike.mem_coe]

@[simp]
lemma onePointPreimage_singleton_infty :
    onePointPreimage Z {(OnePoint.infty : OnePoint Z)} = ∅ := by
  ext; simp [← SetLike.mem_coe]

/-- The trace `K ∩ Z` of a compact subset of `Z⁺` is closed in `M` when `Z` is. -/
lemma isClosed_onePointPreimage [T2Space (OnePoint Z)] (hZ : IsClosed Z)
    (K : Compacts (OnePoint Z)) : IsClosed (onePointPreimage Z K) :=
  onePointPreimage_eq_image K ▸ hZ.isClosedEmbedding_subtypeVal.isClosedMap _
    (K.isCompact.isClosed.preimage OnePoint.continuous_coe)

/-- For a closed set `Z ⊆ M` and a compact `K ⊆ Z⁺`, every compact subset of `M` disjoint from the
trace `K ∩ Z` is disjoint from the trace `L ∩ Z` of some compact neighbourhood `L` of `K`. -/
lemma exists_mem_compactNhds_disjoint_onePointPreimage [T2Space (OnePoint Z)] (hZ : IsClosed Z)
    (K : Compacts (OnePoint Z)) {T : Set M} (hT : IsCompact T)
    (hTK : Disjoint T (onePointPreimage Z K)) :
    ∃ L ∈ K.compactNhds, Disjoint T (onePointPreimage Z L) := by
  -- The points of `Z⁺` coming from `T ∩ Z` form a compact set disjoint from `K`, so some compact
  -- neighbourhood of `K` misses it.
  have hT' : IsCompact (((↑) : Z → OnePoint Z) '' (Subtype.val ⁻¹' T)) :=
    (hZ.isClosedEmbedding_subtypeVal.isCompact_preimage hT).image OnePoint.continuous_coe
  obtain ⟨L, hL, hLT⟩ := K.exists_mem_compactNhds_disjoint hT'.isClosed <| by
    rw [Set.disjoint_left]
    rintro _ hzK ⟨z, hzT, rfl⟩
    exact Set.disjoint_left.1 hTK hzT (coe_mem_onePointPreimage.2 hzK)
  refine ⟨L, hL, Set.disjoint_left.2 fun x hxT hxL ↦ ?_⟩
  obtain ⟨hxZ, hxL⟩ := mem_onePointPreimage.1 hxL
  exact Set.disjoint_left.1 hLT hxL ⟨⟨x, hxZ⟩, hxT, rfl⟩

end TauCeti
