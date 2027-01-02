/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.Basic
import Mathlib.Tactic.TypeStar
import TauCeti.Data.Set.Function
import TauCeti.Logic.Function.Extend
import TauCeti.Topology.ContinuousOn.ParametrizedCover
import TauCeti.Topology.Maps.Extend

/-!
# Alexander's trick for shrinking compact sets

`TauCeti.isotopic_of_shrinking` joins the identity to a continuous injective self-map of a
Hausdorff space `X` by an isotopy through embeddings. The continuous family `j t : K → X`
from a compact space `K` is an embedding at positive times and constant at time zero.
For a subset `A : Set K`, the theorem assumes that the self-map fixes the complement of
`j 1 '' A` and that the positive-time images `j t '' A` sweep out an open subset of the
whole cylinder `I × X`.

For local corrections in a surface boundary chart, `K` can be a closed half-ball and `A`
its relatively open part in the half-plane, including points on the flat face. Swept
openness concerns the images of this part in the topology of the surface as time varies.

The normed-space counterpart is `Homeomorph.alexanderIsotopy` in
`TauCeti.Topology.Homotopy.Isotopy.Alexander`.

## References

* B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Section 2.2.1, Lemma 2.1
  (the Alexander lemma).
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
  have hcomp : Continuous (F ∘ J) :=
    (hj.comp (continuous_fst.prodMk (hH.comp continuous_snd))).congr
      (fun p ↦ (hF p.1 p.2).symm)
  have hJW : W ⊆ range J := by
    rintro ⟨t, x⟩ hx
    obtain ⟨y, hy⟩ := hsub (t, x) hx
    exact ⟨(t, y), Prod.ext rfl hy⟩
  exact hJ.isClosedMap.continuous_of_range_union_eq_univ hW.isClosed_compl
    (eq_univ_of_subset (union_subset_union_left _ hJW) (union_compl_self W))
    hcomp (continuous_snd.continuousOn.congr hfix)

variable {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]
  [CompactSpace K] [T2Space X]

/-- A continuous injective self-map fixing the complement of `j 1 '' A` is isotopic to the
identity if the continuous family `j` consists of embeddings at positive times, collapses at
time zero, and the positive-time images of `A` sweep out an open subset of `I × X`. -/
public theorem isotopic_of_shrinking (j : I → K → X)
    (hj : Continuous fun p : I × K ↦ j p.1 p.2) (hj₀ : ∀ y z, j 0 y = j 0 z)
    (hji : ∀ t ≠ 0, Injective (j t)) (A : Set K)
    (hA : IsOpen {p : I × X | p.1 ≠ 0 ∧ p.2 ∈ j p.1 '' A})
    (f : C(X, X)) (hfi : Injective f) (hf : EqOn f id (j 1 '' A)ᶜ) :
    Isotopic (ContinuousMap.id X) f := by
  have hj₁ : IsEmbedding (j 1) :=
    (hj.curry_right.isClosedEmbedding (hji 1 one_ne_zero)).isEmbedding
  have hf_out (x : X) (hx : x ∉ range (j 1)) : f x = x :=
    hf (fun h ↦ hx (image_subset_range _ _ h))
  have hm := hfi.mapsTo_of_eq_self hf_out
  choose H hH using fun y ↦ mem_range.mp (hm (mem_range_self (f := j 1) y))
  have hconj : j 1 ∘ H = f ∘ j 1 := funext hH
  have hH_emb : IsEmbedding H := by
    apply hj₁.of_comp_iff.mp
    rw [hconj]
    exact ((f.continuous.comp hj₁.continuous).isClosedEmbedding
      (hfi.comp hj₁.injective)).isEmbedding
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
    have hHy : H y = y :=
      hj₁.injective ((hH y).trans (hf (fun he ↦ hy (hj₁.injective.mem_set_image.mp he))))
    exact congrArg (j t) hHy
  have hzero (x : X) : F (0, x) = x := hfix (fun h ↦ h.1 rfl)
  have hone (x : X) : F (1, x) = f x := by
    dsimp only [F]
    rw [hconj]
    exact congrFun (extend_comp_eq_of_forall_notMem_range (e := id) hf_out) x
  have hc : Continuous F := continuous_of_swept_image hj hH_emb.continuous hA
    (fun _ h ↦ image_subset_range _ _ h.2) hF hfix
  have hemb (t : I) : IsEmbedding (fun x ↦ F (t, x)) := by
    rcases eq_or_ne t 0 with rfl | ht
    · have hslice : (fun x ↦ F (0, x)) = id := funext hzero
      rw [hslice]
      exact IsEmbedding.id
    have hjt : IsCompact (range (j t)) := isCompact_range (hj.curry_right (x := t))
    exact (hjt.isClosedEmbedding_extend_comp_id (hji t ht) hH_emb.injective
      (hc.curry_right (x := t))).isEmbedding
  exact Isotopic.of_isotopy ⟨⟨⟨F, hc⟩, hzero, hone⟩, hemb⟩

end TauCeti
