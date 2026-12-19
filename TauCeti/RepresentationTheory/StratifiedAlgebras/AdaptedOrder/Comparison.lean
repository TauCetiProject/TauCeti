/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Costandard
import TauCeti.CategoryTheory.Abelian.Projective.Envelope

/-!
# Comparing standard and costandard supports

For an adapted preorder r and a partial order s, bounding the r-standard supports
by s forces the s-costandard supports to be bounded by r. The converse exchange
works with the two families interchanged. Neither argument uses a length bound.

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
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i} (hι : ∀ i, IsEssentialMono (ι i))

variable [r : LE I] in
/-- Mutual support bounds give an isomorphism identifying both inclusions
into the same ambient module. -/
theorem exists_costandard_iso_of_supportedOn (s : I → I → Prop) (i : I)
    (hu : ∀ j, IsEssentialMono (ι j))
    (hr : D.supportedOn {j | s j i} (costandard E i))
    (hs : D.supportedOn {j | j ≤ i} (@costandard R _ I ⟨s⟩ E i)) :
    ∃ e : costandard E i ≅ @costandard R _ I ⟨s⟩ E i,
      e.hom ≫ @costandardι R _ I ⟨s⟩ E i = costandardι E i := by
  have aux {M : ModuleCat.{v} R} {S : Set I} (hm : D.supportedOn S M)
      (j : I) (hj : j ∉ S) (f : M ⟶ E j) : f = 0 := by
    by_contra hf
    obtain ⟨g, hg⟩ := (hu j).exists_ne_zero_of_epi (D.projection j) hf
    exact hg ((D.supportedOn_iff _ _).mp hm j hj g)
  obtain ⟨a, ha, -⟩ := (@existsUnique_comp_costandardι_iff R _ I ⟨s⟩ E i _
    (costandardι E i)).mpr fun j hj f ↦ aux hr j hj (_ ≫ f)
  obtain ⟨b, hb, -⟩ := (existsUnique_comp_costandardι_iff E i _
    (@costandardι R _ I ⟨s⟩ E i)).mpr fun j hj f ↦ aux hs j hj (_ ≫ f)
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · rw [← cancel_mono (costandardι E i), Category.assoc, hb, ha, Category.id_comp]
  · rw [← cancel_mono (@costandardι R _ I ⟨s⟩ E i), Category.assoc, ha, hb, Category.id_comp]

variable [∀ i, Injective (E i)] [r : Preorder I]

include hι

/-- Bounding the old standard supports bounds the new costandard supports
in the opposite direction. -/
theorem IsAdapted.supportedOn_costandard_of_standardQuotient (h : IsAdapted D)
    (s : PartialOrder I)
    (hs : ∀ i, D.supportedOn {j | s.le j i} (standardQuotient D.P i)) (i : I) :
    D.supportedOn {j | j ≤ i} (@costandard R _ I s.toPreorder.toLE E i) := by
  refine (D.supportedOn_iff _ _).mpr fun j hj f ↦ ?_
  by_contra hf
  obtain ⟨k, ⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩ :=
    h.exists_support_pair hι f (@costandardι R _ I s.toPreorder.toLE E i)
      (fun e ↦ hf (zero_of_comp_mono _ e))
  have hki : s.le k i := by
    by_contra e
    exact hu ((D.supportedOn_iff _ _).mp
      (@supportedOn_costandard R _ I D E ι hι s.toPreorder.toLE _ i)
      k e u)
  have hik : s.le i k := by
    by_contra e
    exact hw ((D.supportedOn_iff _ _).mp (hs k) i e w)
  obtain rfl := s.le_antisymm k i hki hik
  exact hv ((D.supportedOn_iff _ _).mp (supportedOn_costandard hι _) j hj v)

/-- Bounding the old costandard supports bounds the new standard supports
in the opposite direction. -/
theorem IsAdapted.supportedOn_standardQuotient_of_costandard (h : IsAdapted D)
    (s : PartialOrder I)
    (hs : ∀ i, D.supportedOn {j | s.le j i} (costandard E i)) (i : I) :
    D.supportedOn {j | j ≤ i} (@standardQuotient R _ I s.toPreorder.toLE D.P i) := by
  refine (D.supportedOn_iff _ _).mpr fun j hj f ↦ ?_
  by_contra hf
  obtain ⟨g, hg⟩ :=
    ((D.cover j).isEssentialEpi.exists_ne_zero_iff_of_isEssentialMono (hι j)).mp ⟨f, hf⟩
  obtain ⟨k, ⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩ :=
    h.exists_support_pair hι (@standardQuotientπ R _ I s.toPreorder.toLE D.P i) g
      (fun e ↦ hg (zero_of_epi_comp _ e))
  have hki : s.le k i := by
    by_contra e
    exact hu ((D.supportedOn_iff _ _).mp (@supportedOn_standardQuotient R _ I D s.toPreorder.toLE i)
      k e u)
  have hik : s.le i k := by
    by_contra e
    exact hv ((D.supportedOn_iff _ _).mp (hs k) i e v)
  obtain rfl := s.le_antisymm k i hki hik
  exact hw ((D.supportedOn_iff _ _).mp (supportedOn_standardQuotient D _) j hj w)

end TauCeti.StratifiedAlgebras
