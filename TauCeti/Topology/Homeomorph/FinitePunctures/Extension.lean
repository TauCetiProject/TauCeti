/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homeomorph.FinitePunctures
import Mathlib.Topology.DenseEmbedding
import TauCeti.Topology.Constructions.SumProd
import TauCeti.Topology.Homeomorph.IsEmbedding
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Extending a homeomorphism between two finitely punctured spaces

`TauCeti.existsUnique_homeomorph_extension_of_compl` extends a homeomorphism between the
complements of finite puncture sets in two compact Hausdorff spaces.
The homeomorphism and its inverse exchange the punctured summands in the disjoint sum, where
`TauCeti.existsUnique_homeomorph_extension` gives an extension. The ambient summands are the
closures of the punctured summands, so the extension exchanges them as well.

A related cluster-point criterion for a proposed extension on complex surfaces appears in
[Lean Low Dimensional Topology](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Topology/FinitePunctureExtension.lean#L262-L272).
-/

public section

open Filter Set Topology

namespace TauCeti

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {P : Set X} {Q : Set Y}

/-- An open embedding preserves the local connected puncture basis condition. -/
private theorem hasConnectedPunctureBasis_image (h : HasConnectedPunctureBasis P) {i : X → Y}
    (hi : IsOpenEmbedding i) : HasConnectedPunctureBasis (i '' P) := by
  rw [hasConnectedPunctureBasis_iff]
  rintro _ ⟨x, hx, rfl⟩
  have hb := (h.hasBasis hx).map i
  rw [hi.map_nhds_eq] at hb
  refine hb.to_hasBasis' ?_ fun U hU ↦ hU.1
  rintro U ⟨hU, hc, hd⟩
  refine ⟨i '' U, ⟨hi.image_mem_nhds.2 hU, hc.image hi.continuous, ?_⟩, Subset.rfl⟩
  simpa only [image_sdiff hi.injective, image_singleton] using
    hd.image i hi.continuous.continuousOn

/-- A homeomorphism between the complements of finite puncture sets in two compact Hausdorff
spaces extends uniquely when each puncture has a basis of compact neighbourhoods with connected
deleted neighbourhoods. -/
theorem existsUnique_homeomorph_extension_of_compl
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    (hP : P.Finite) (hQ : Q.Finite) (hlocP : HasConnectedPunctureBasis P)
    (hlocQ : HasConnectedPunctureBasis Q) (f : (Pᶜ : Set X) ≃ₜ (Qᶜ : Set Y)) :
    ∃! e : X ≃ₜ Y, ∀ x : (Pᶜ : Set X), e x = (f x : Y) := by
  let S : Set (X ⊕ Y) := {z | Sum.elim (· ∈ P) (· ∈ Q) z}
  have hS : S = Sum.inl '' P ∪ Sum.inr '' Q :=
    (image_preimage_inl_union_image_preimage_inr S).symm
  have hfin : S.Finite := (finite_preimage_inl_and_inr (s := S)).1 ⟨hP, hQ⟩
  have hb : HasConnectedPunctureBasis S := by
    rw [hS, hasConnectedPunctureBasis_iff]
    rintro z (hz | hz)
    · exact (hasConnectedPunctureBasis_image hlocP IsOpenEmbedding.inl).hasBasis hz
    · exact (hasConnectedPunctureBasis_image hlocQ IsOpenEmbedding.inr).hasBasis hz
  let t : (Sᶜ : Set (X ⊕ Y)) ≃ₜ (Pᶜ : Set X) ⊕ (Qᶜ : Set Y) :=
    Homeomorph.subtypeSum (p := fun z ↦ z ∉ S)
  let F := ((t.trans (f.sumCongr f.symm)).trans (Homeomorph.sumComm _ _)).trans t.symm
  obtain ⟨E, hE, -⟩ := existsUnique_homeomorph_extension hfin hb F
  let i : X → X ⊕ Y := E ∘ Sum.inl
  have hswap (x : (Pᶜ : Set X)) : i x = .inr (f x).val := by
    have ht : t ⟨.inl x.val, x.property⟩ = .inl x :=
      Homeomorph.subtypeSum_apply_inl (p := fun z ↦ z ∉ S) x.val x.property
    have ht' : t.symm (.inr (f x)) = ⟨.inr (f x).val, (f x).property⟩ :=
      Homeomorph.subtypeSum_symm_apply_inr (p := fun z ↦ z ∉ S) (f x)
    have hF : F ⟨.inl x.val, x.property⟩ = t.symm (.inr (f x)) := by
      simp only [F, Homeomorph.trans_apply, ht]
      rfl
    simpa only [hF, ht', i, Function.comp_apply] using hE ⟨.inl x.val, x.property⟩
  have hi : IsClosedEmbedding i := E.isClosedEmbedding.comp IsClosedEmbedding.inl
  have hj : IsClosedEmbedding (Sum.inr : Y → X ⊕ Y) := IsClosedEmbedding.inr
  have hPd := hlocP.dense_compl hP
  have hQd := hlocQ.dense_compl hQ
  have himage : i '' Pᶜ = Sum.inr '' Qᶜ := by
    simp only [image_eq_range, hswap]
    exact f.surjective.range_comp (fun y : (Qᶜ : Set Y) ↦ Sum.inr y.val)
  have hrange : range i = range (Sum.inr : Y → X ⊕ Y) := by
    simpa only [hi.closure_image_eq, hj.closure_image_eq, hPd.closure_eq, hQd.closure_eq,
      image_univ] using congrArg closure himage
  let e := (hi.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)).trans
    hj.isEmbedding.toHomeomorph.symm
  have he (x : (Pᶜ : Set X)) : e x = (f x : Y) := by
    apply hj.injective
    simpa only [e, Homeomorph.trans_apply, hj.isEmbedding.apply_toHomeomorph_symm,
      Homeomorph.setCongr_apply, IsEmbedding.toHomeomorph_apply_coe] using hswap x
  refine ⟨e, he, fun g hg ↦ DFunLike.ext' ?_⟩
  exact hPd.denseRange_subtypeVal.equalizer g.continuous e.continuous
    (funext fun x ↦ (hg x).trans (he x).symm)

end TauCeti
