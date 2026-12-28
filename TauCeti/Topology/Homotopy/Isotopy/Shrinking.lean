/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.Basic
import TauCeti.Data.Set.Function
import TauCeti.Logic.Function.Extend

/-!
# Alexander's trick for shrinking compact sets

Conjugate a homeomorphism along the positive-time embeddings of a shrinking compact set,
extending by the identity outside each image. Pasting over the closed swept image and the
complement of its open part gives continuity, including at the time-zero collapse. In a surface
chart at a boundary point, the open part of a half-ball can include points on its flat face.
-/

open Set Function Topology unitInterval

namespace TauCeti

private theorem continuous_of_swept_image {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]
    [CompactSpace K] [T2Space X] {j : I → K → X} {H : K → K}
    (hj : Continuous fun p : I × K ↦ j p.1 p.2) (hH : Continuous H)
    {W : Set (I × X)} (hW : IsOpen W) (hsub : ∀ p ∈ W, p.2 ∈ range (j p.1))
    {F : I × X → X} (hF : ∀ t y, F (t, j t y) = j t (H y))
    (hfix : EqOn F Prod.snd Wᶜ) : Continuous F := by
  let J : I × K → I × X := fun p ↦ (p.1, j p.1 p.2)
  have hJ : Continuous J := continuous_fst.prodMk hj
  -- The parametrization of the swept set is a quotient map, including at time zero.
  have hFr : ContinuousOn F (range J) := by
    have hq := IsQuotientMap.of_surjective_continuous
      (rangeFactorization_surjective (f := J)) hJ.rangeFactorization
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply hq.continuous_iff.mpr
    have he : (range J).domRestrict F ∘ rangeFactorization J =
        fun p : I × K ↦ j p.1 (H p.2) := funext fun p ↦ hF p.1 p.2
    rw [he]
    exact hj.comp (continuous_fst.prodMk (hH.comp continuous_snd))
  have hJW : W ⊆ range J := by
    rintro ⟨t, x⟩ hx
    obtain ⟨y, hy⟩ := hsub (t, x) hx
    exact ⟨(t, y), Prod.ext rfl hy⟩
  have hFc : ContinuousOn F Wᶜ := continuous_snd.continuousOn.congr hfix
  apply continuousOn_univ.mp
  rw [← union_compl_self W]
  exact (hFr.union_of_isClosed hFc hJ.isClosedMap.isClosed_range hW.isClosed_compl).mono
    (union_subset_union hJW Subset.rfl)

private theorem isClosedEmbedding_extend_comp_id {X K : Type*}
    [TopologicalSpace X] [TopologicalSpace K] [CompactSpace K] [T2Space X]
    {j : K → X} {H : K → K} (hj : Continuous j) (hji : Injective j) (hH : Injective H)
    (hcont : Continuous (extend j (j ∘ H) id)) :
    IsClosedEmbedding (extend j (j ∘ H) id) := by
  let C := range j
  let G := extend j (j ∘ H) id
  have hout : EqOn G id Cᶜ := fun x hx ↦ extend_apply' _ _ x hx
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (f := G) hcont ?_ ?_
  · have hin (y : K) : G (j y) = j (H y) := hji.extend_apply _ _ y
    rw [← injOn_univ, ← union_compl_self C, injOn_union disjoint_compl_right]
    refine ⟨hji.extend_injOn (hji.comp hH), (injOn_id _).congr hout.symm, ?_⟩
    rintro _ ⟨y, rfl⟩ x hx he
    rw [hin, hout hx] at he
    exact hx ⟨H y, he⟩
  · intro S hS
    have hC : IsCompact C := isCompact_range hj
    have hcl : EqOn G id (closure Cᶜ) := hout.closure hcont continuous_id
    have hcover : C ∪ closure Cᶜ = univ := compl_subset_iff_union.mp subset_closure
    have hsplit : S = (S ∩ C) ∪ (S ∩ closure Cᶜ) := by
      rw [← inter_union_distrib_left, hcover, inter_univ]
    have hpiece : G '' (S ∩ closure Cᶜ) = S ∩ closure Cᶜ :=
      (hcl.mono inter_subset_right).image_eq_self
    rw [hsplit, image_union, hpiece]
    exact ((hC.inter_left hS).image hcont).isClosed.union (hS.inter isClosed_closure)

variable {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]
  [CompactSpace K] [T2Space X]

/-- A homeomorphism fixing the complement of `j 1 '' A` is isotopic to the identity if the
continuous family `j` consists of embeddings at positive times, collapses at time zero, and
the positive-time images of `A` sweep out an open subset of `I × X`. -/
public theorem isotopic_of_shrinking (j : I → K → X)
    (hj : Continuous fun p : I × K ↦ j p.1 p.2) (hj₀ : ∀ y z, j 0 y = j 0 z)
    (hji : ∀ t ≠ 0, Injective (j t)) (A : Set K)
    (hA : IsOpen {p : I × X | p.1 ≠ 0 ∧ p.2 ∈ j p.1 '' A})
    (f : X ≃ₜ X) (hf : EqOn f id (j 1 '' A)ᶜ) :
    Isotopic (ContinuousMap.id X) f.toContinuousMap := by
  have hj₁ := hji 1 one_ne_zero
  have hf_out (x : X) (hx : x ∉ range (j 1)) : f x = x :=
    hf (fun h ↦ hx (image_subset_range _ _ h))
  have hm := f.injective.mapsTo_of_eq_self hf_out
  choose H hH using fun y ↦ mem_range.mp (hm (mem_range_self (f := j 1) y))
  have hconj : j 1 ∘ H = f ∘ j 1 := funext hH
  have hH_cont : Continuous H := by
    have hc : Continuous (j 1) := hj.comp (continuous_const.prodMk continuous_id)
    apply (hc.isClosedEmbedding hj₁).isEmbedding.continuous_iff.mpr
    rw [hconj]
    exact f.continuous.comp hc
  have hH_inj : Injective H := by
    apply Injective.of_comp (f := j 1)
    rw [hconj]
    exact f.injective.comp hj₁
  let F : I × X → X := fun p ↦ extend (j p.1) (j p.1 ∘ H) id p.2
  have hF (t : I) (y : K) : F (t, j t y) = j t (H y) := by
    have ht : (j t ∘ H).FactorsThrough (j t) := by
      rcases eq_or_ne t 0 with rfl | ht
      · exact fun _ _ _ ↦ hj₀ _ _
      · exact (hji t ht).factorsThrough _
    exact ht.extend_apply id y
  let W : Set (I × X) := {p | p.1 ≠ 0 ∧ p.2 ∈ j p.1 '' A}
  have hfix : EqOn F Prod.snd Wᶜ := by
    rintro ⟨t, x⟩ hx
    dsimp only [F]
    refine extend_eq_of_forall (f := j t) (b := x) (j t ∘ H) id ?_
    rintro y rfl
    rcases eq_or_ne t 0 with rfl | ht
    · exact hj₀ _ _
    have hy : y ∉ A := fun hy ↦ hx ⟨ht, mem_image_of_mem _ hy⟩
    have hHy : H y = y := hj₁ ((hH y).trans (hf (fun he ↦ hy (hj₁.mem_set_image.mp he))))
    exact congrArg (j t) hHy
  have hzero (x : X) : F (0, x) = x := hfix (fun h ↦ h.1 rfl)
  have hone (x : X) : F (1, x) = f x := by
    dsimp only [F]
    rw [hconj]
    exact congrFun (extend_comp_eq_of_forall_notMem_range (e := id) hf_out) x
  have hc : Continuous F := continuous_of_swept_image hj hH_cont hA
    (fun _ h ↦ image_subset_range _ _ h.2) hF hfix
  refine Isotopic.of_isotopy ⟨⟨⟨F, hc⟩, hzero, hone⟩, fun t ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht
  · have hslice : (fun x ↦ F (0, x)) = id := funext hzero
    exact Eq.mpr (congrArg IsEmbedding hslice) IsEmbedding.id
  exact (isClosedEmbedding_extend_comp_id (hj.comp (continuous_const.prodMk continuous_id))
    (hji t ht) hH_inj (hc.comp (continuous_const.prodMk continuous_id))).isEmbedding

end TauCeti
