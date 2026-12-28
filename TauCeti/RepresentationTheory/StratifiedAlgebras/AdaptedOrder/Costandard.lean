/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.CommonFactor
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Support
import TauCeti.CategoryTheory.Abelian.SimpleDetection

/-!
# Costandards and maximal labels

For an adapted preorder, a map to the injective envelope at a maximal label in
the support factors through its costandard. In particular, if a module is a quotient
of the covering projective at i and embeds in the envelope at j, any maximal label k
witnesses both i in the costandard at k and j in the standard at k.

## References

* M. Flores, Y. Kimura and B. Rognerud,
  [Combinatorics of quasi-hereditary structures](https://arxiv.org/abs/2004.04726),
  Proposition 2.9.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {D : LabelledCovers.{u, v} R I}
  {M : ModuleCat.{v} R} {E : I → ModuleCat.{v} R} {i j k : I}

variable {ι : ∀ i, D.L i ⟶ E i} (hι : ∀ i, IsEssentialMono (ι i))

variable [Preorder I]

/-- For an adapted preorder, suppose no label in the projective support of `M` is strictly
above `i`. A map from `M` to an essential extension of the simple at `i` then vanishes after
composition with any map to an essential extension of the simple at `j` whenever `¬ j ≤ i`. -/
theorem IsAdapted.comp_eq_zero_of_maximal (h : IsAdapted D)
    {X Y : ModuleCat.{v} R} {u : D.L i ⟶ X} (hu : IsEssentialMono u)
    (hmax : ∀ k, (∃ g : D.P k ⟶ M, g ≠ 0) → ¬ i < k)
    (g : M ⟶ X) (hj : ¬ j ≤ i) {t : D.L j ⟶ Y} (ht : IsEssentialMono t)
    (f : X ⟶ Y) : g ≫ f = 0 := by
  by_contra hf
  have hn : g ≠ 0 := fun e ↦ hf (by rw [e, zero_comp])
  obtain ⟨s, -, hs⟩ := hu.exists_comp_eq_of_mono _ (image_ne_zero_of_ne_zero hn)
  have ne : image.ι g ≫ f ≠ 0 := fun e ↦ hf (by
    rw [← image.fac g, Category.assoc, e, comp_zero])
  obtain ⟨a, ha'⟩ := ht.exists_ne_zero_of_epi (D.projection j) ne
  obtain ⟨l, hjl, hl, c, hc⟩ :=
    D.exists_maximal_ne_zero_to_image (j := j) g ⟨a, ha'⟩
  have hil := h.le_of_maximal s hs hl.prop fun _ ↦ hl.not_gt
  exact hmax l ⟨c, fun e ↦ hc (by rw [e, zero_comp])⟩
    (lt_of_le_not_ge hil fun hli ↦ hj (hjl.trans hli))

/-- For an adapted preorder, suppose no label in the projective support of `M` is strictly
above `i`. If the ambient modules at `i` and at every `j` with `¬ j ≤ i` are essential extensions
of their labelled simples, every map from `M` into `E i` factors through the costandard. -/
theorem IsAdapted.exists_comp_costandardι_eq_of_maximal (h : IsAdapted D)
    {u : D.L i ⟶ E i} (hu : IsEssentialMono u)
    (hmax : ∀ k, (∃ g : D.P k ⟶ M, g ≠ 0) → ¬ i < k)
    (g : M ⟶ E i) (hE : ∀ j, ¬ j ≤ i → ∃ t : D.L j ⟶ E j, IsEssentialMono t) :
    ∃ a : M ⟶ costandard E i, a ≫ costandardι E i = g := by
  refine ⟨costandardLift E i g ?_, costandardLift_ι ..⟩
  intro j hj f
  obtain ⟨t, ht⟩ := hE j hj
  exact h.comp_eq_zero_of_maximal hu hmax g hj ht f

include hι in
/-- A nonzero composite through a module from a covering projective to an envelope
gives a common upper label in the module, witnessed by the two support relations. -/
theorem IsAdapted.exists_support_pair [∀ i, Injective (E i)] (h : IsAdapted D)
    (a : D.P i ⟶ M) (b : M ⟶ E j) (hab : a ≫ b ≠ 0) :
    ∃ k, (∃ u : D.P k ⟶ M, u ≠ 0) ∧
      (∃ v : D.P i ⟶ costandard E k, v ≠ 0) ∧
      ∃ w : D.P j ⟶ standardQuotient D.P k, w ≠ 0 := by
  let f := a ≫ b
  have he : factorThruImage f ≠ 0 := fun e ↦ hab (by
    rw [← image.fac (a ≫ b), e, zero_comp])
  obtain ⟨k, -, hk, t, ht⟩ :=
    D.exists_maximal_ne_zero_to_image (j := i) (a ≫ b) ⟨_, he⟩
  obtain ⟨g, hg⟩ := hk.prop
  have hmax : ∀ l, (∃ u : D.P l ⟶ image f, u ≠ 0) → ¬ k < l := fun _ ↦ hk.not_gt
  refine ⟨k, ⟨t ≫ a, fun e ↦ ht (by rw [← Category.assoc, e, zero_comp])⟩, ?_, ?_⟩
  · obtain ⟨u, hu⟩ :=
      ((D.cover k).isEssentialEpi.exists_ne_zero_iff_of_isEssentialMono (hι k)).mp hk.prop
    obtain ⟨v, hv⟩ := h.exists_comp_costandardι_eq_of_maximal (hι k) hmax u
      (fun l _ ↦ ⟨ι l, hι l⟩)
    exact ⟨factorThruImage f ≫ v, fun e ↦ hu (by
      rw [← hv, zero_of_epi_comp _ e, zero_comp])⟩
  · obtain ⟨w, hw, -⟩ := (existsUnique_standardQuotientπ_comp_eq_iff_supportedOn_range D k g).mpr
      (h.supportedOn_of_maximal g hmax)
    exact (hι j).exists_ne_zero_of_epi (D.projection j) (g := w ≫ image.ι f)
      (fun e ↦ hg (by rw [← hw, zero_of_comp_mono _ e, comp_zero]))

end TauCeti.StratifiedAlgebras
