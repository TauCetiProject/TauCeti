/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Constructions

/-!
# Embeddings onto the complement of a closed set

Let `g : A → B` be an embedding whose values lie in a subset `S` of `B`. If the range of `g` is the
part of `S` outside a closed subset `C` of `B`, then `g`, read as a map into `S`, is an open
embedding (`Topology.IsEmbedding.isOpenEmbedding_codRestrict_of_range_eq_sdiff`): its range is the
preimage in `S` of the open set `Cᶜ`. This is how the interior of a face of a compactified moduli
space, the image of a product of interiors, is shown to be open in the boundary.

Read the same way, an embedding carries neighbourhoods to neighbourhoods within its range
(`Topology.IsEmbedding.mem_nhdsWithin_of_image_subset`): a subset `T` of `S` whose image in `B`
contains the values of `g` near `a` is a neighbourhood of `g a` within the range of `g`. This is
how a face of a compactified moduli space is seen to contain a neighbourhood of a point in it.

Two embeddings `a : A → C` and `b : B → C` whose ranges agree inside an open set `W`,
`range b = range a ∩ W`, compare by an open embedding: `b` factors through `a` as `a ∘ e = b`
(`Function.comp_invFun_comp_of_range_subset`) with `e = invFun a ∘ b` an open embedding of `B` into
`A` (`Topology.IsEmbedding.isOpenEmbedding_invFun_comp`) with range `a⁻¹(W)`
(`Function.Injective.range_invFun_comp`). This is how a neighbourhood in one space is identified
with an open subset of a model space when both embed in a common third space. The factorisation
and the range only use that `range b ⊆ range a` and that `a` is injective.
-/

public section

open Set

namespace Function

variable {A B C : Type*} [Nonempty A] {a : A → C} {b : B → C}

/-- If the range of `b` lies in the range of `a`, then `b` factors through `a` as
`a ∘ (invFun a ∘ b) = b`. -/
theorem comp_invFun_comp_of_range_subset (h : range b ⊆ range a) : a ∘ (invFun a ∘ b) = b :=
  funext fun y ↦ invFun_eq (h (mem_range_self y))

/-- If `a` is injective and `range b = range a ∩ W`, then `invFun a ∘ b` has range `a⁻¹(W)`. -/
theorem Injective.range_invFun_comp (ha : Injective a) {W : Set C} (h : range b = range a ∩ W) :
    range (invFun a ∘ b) = a ⁻¹' W := by
  have hab := comp_invFun_comp_of_range_subset (h.trans_le inter_subset_left)
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, rfl⟩
    exact ((congrFun hab y).symm ▸ h.le (mem_range_self y)).2
  · obtain ⟨y, hy⟩ := h.ge ⟨mem_range_self x, hx⟩
    exact ⟨y, by rw [comp_apply, hy, leftInverse_invFun ha]⟩

end Function

namespace Topology.IsEmbedding

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {g : A → B} {S C : Set B}

/-- **An embedding onto the complement of a closed set is an open embedding.** If `g` is an
embedding with values in `S` and its range is `S \ C` for a closed set `C`, then `g`, read as a map
into `S`, is an open embedding. -/
theorem isOpenEmbedding_codRestrict_of_range_eq_sdiff (hg : IsEmbedding g) (hS : ∀ a, g a ∈ S)
    (hC : IsClosed C) (h : range g = S \ C) : IsOpenEmbedding (S.codRestrict g hS) := by
  refine ⟨hg.codRestrict S hS, ?_⟩
  rw [range_codRestrict, h, sdiff_eq, preimage_inter, Subtype.coe_preimage_self, univ_inter]
  exact hC.isOpen_compl.preimage continuous_subtypeVal

/-- **An embedding is open onto its range, inside a subset.** If `g` is an embedding with values in
`S`, a subset `T` of `S` whose image in `B` contains the values of `g` on a neighbourhood of `a` is
a neighbourhood of `g a` within the points of `S` in the range of `g`. -/
theorem mem_nhdsWithin_of_image_subset (hg : IsEmbedding g) (hS : ∀ a, g a ∈ S) {a : A} {v : S}
    (hv : g a = v) {U : Set A} (hU : U ∈ 𝓝 a) {T : Set S} (hUT : g '' U ⊆ Subtype.val '' T) :
    T ∈ 𝓝[Subtype.val ⁻¹' range g] v := by
  obtain rfl : S.codRestrict g hS a = v := Subtype.ext hv
  rw [← range_codRestrict hS]
  refine Filter.mem_of_superset ((hg.codRestrict S hS).isInducing.image_mem_nhdsWithin hU) ?_
  rintro _ ⟨a', ha', rfl⟩
  obtain ⟨p, hp, hpa⟩ := hUT ⟨a', ha', rfl⟩
  obtain rfl : p = S.codRestrict g hS a' := Subtype.ext hpa
  exact hp

/-- **Comparing two embeddings with the same range inside an open set.** Let `a : A → C` and
`b : B → C` be embeddings with `range b = range a ∩ W` for an open set `W`. Then the map
`invFun a ∘ b`, through which `b` factors (`Function.comp_invFun_comp_of_range_subset`) and whose
range is `a⁻¹(W)` (`Function.Injective.range_invFun_comp`), is an open embedding. -/
theorem isOpenEmbedding_invFun_comp {B C : Type*} [TopologicalSpace B] [TopologicalSpace C]
    [Nonempty A] {a : A → C} {b : B → C} (ha : IsEmbedding a) (hb : IsEmbedding b) {W : Set C}
    (hW : IsOpen W) (h : range b = range a ∩ W) : IsOpenEmbedding (Function.invFun a ∘ b) := by
  have hab := Function.comp_invFun_comp_of_range_subset (h.trans_le inter_subset_left)
  refine ⟨ha.of_comp_iff.1 (by rw [hab]; exact hb), ?_⟩
  rw [ha.injective.range_invFun_comp h]
  exact hW.preimage ha.continuous

end Topology.IsEmbedding
