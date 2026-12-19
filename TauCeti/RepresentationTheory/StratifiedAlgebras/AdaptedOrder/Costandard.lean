/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.CommonFactor
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Basic
import Mathlib.Order.Preorder.Finite
import TauCeti.CategoryTheory.Abelian.Projective.Envelope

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

include hι in
/-- The projective support of a costandard is contained in the lower set of its label. -/
theorem supportedOn_costandard [LE I] [∀ i, Injective (E i)] (i : I) :
    D.supportedOn {j | j ≤ i} (costandard E i) := by
  refine (D.supportedOn_iff _ _).mpr fun j hj f ↦ ?_
  by_contra hf
  obtain ⟨g, hg⟩ :=
    ((D.cover j).isEssentialEpi.exists_ne_zero_iff_of_isEssentialMono (hι j)).mp ⟨f, hf⟩
  exact hg (costandard_hom_eq_zero E i j hj g)

variable [Preorder I]

/-- At a maximal label every map into the envelope lands in the costandard. -/
theorem IsAdapted.exists_costandardLift_of_maximal (h : IsAdapted D)
    {u : D.L i ⟶ E i} (hu : IsEssentialMono u)
    (hmax : ∀ k, (∃ g : D.P k ⟶ M, g ≠ 0) → ¬ i < k)
    (g : M ⟶ E i) (hE : ∀ j, ¬ j ≤ i → ∃ t : D.L j ⟶ E j, IsEssentialMono t) :
    ∃ a : M ⟶ costandard E i, a ≫ costandardι E i = g := by
  refine ⟨costandardLift E i g ?_, costandardLift_ι ..⟩
  intro j hj f
  by_contra hf
  have hn : g ≠ 0 := fun e ↦ hf (by rw [e, zero_comp])
  obtain ⟨s, -, hs⟩ := hu.exists_comp_eq_of_mono _ (image_ne_zero_of_ne_zero hn)
  have ne : image.ι g ≫ f ≠ 0 := fun e ↦ hf (by
    rw [← image.fac g, Category.assoc, e, comp_zero])
  obtain ⟨t, ht⟩ := hE j hj
  obtain ⟨a, ha'⟩ := ht.exists_ne_zero_of_epi (D.projection j) ne
  have : Finite I := D.finite
  obtain ⟨l, hjl, hl⟩ := Finite.exists_le_maximal
    (p := fun k ↦ ∃ b : D.P k ⟶ image g, b ≠ 0) (a := j) ⟨a, ha'⟩
  have hil := h.le_of_maximal s hs hl.prop fun _ ↦ hl.not_gt
  obtain ⟨b, hb⟩ := hl.prop
  obtain ⟨c, hc⟩ := Projective.factors b (factorThruImage g)
  exact hmax l ⟨c, fun e ↦ hb (by rw [← hc, e, zero_comp])⟩
    (lt_of_le_not_ge hil fun hli ↦ hj (hjl.trans hli))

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
  have : Finite I := D.finite
  obtain ⟨k, -, hk⟩ := Finite.exists_le_maximal
    (p := fun k ↦ ∃ g : D.P k ⟶ image f, g ≠ 0) (a := i) ⟨_, he⟩
  obtain ⟨g, hg⟩ := hk.prop
  have hmax : ∀ l, (∃ u : D.P l ⟶ image f, u ≠ 0) → ¬ k < l := fun _ ↦ hk.not_gt
  obtain ⟨t, ht⟩ := Projective.factors g (factorThruImage f)
  refine ⟨k, ⟨t ≫ a, ?_⟩, ?_, ?_⟩
  · intro e
    apply hg
    apply zero_of_comp_mono (image.ι f)
    rw [← ht, Category.assoc, image.fac]
    dsimp only [f]
    rw [← Category.assoc, e, zero_comp]
  · obtain ⟨u, hu⟩ :=
      ((D.cover k).isEssentialEpi.exists_ne_zero_iff_of_isEssentialMono (hι k)).mp hk.prop
    obtain ⟨v, hv⟩ := h.exists_costandardLift_of_maximal (hι k) hmax u
      (fun l _ ↦ ⟨ι l, hι l⟩)
    exact ⟨factorThruImage f ≫ v, fun e ↦ hu (by
      rw [← hv, zero_of_epi_comp _ e, zero_comp])⟩
  · obtain ⟨w, hw, -⟩ := (existsUnique_standardQuotientπ_comp_eq_iff_supportedOn_range D k g).mpr
      (h.supportedOn_of_maximal g hmax)
    exact (hι j).exists_ne_zero_of_epi (D.projection j) (g := w ≫ image.ι f)
      (fun e ↦ hg (by rw [← hw, zero_of_comp_mono _ e, comp_zero]))

end TauCeti.StratifiedAlgebras
