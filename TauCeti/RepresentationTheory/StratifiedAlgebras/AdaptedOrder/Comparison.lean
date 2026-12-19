/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Costandard
import TauCeti.CategoryTheory.Abelian.Projective.CoverEnvelope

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

variable [∀ i, Injective (E i)] [r : Preorder I]

include hι

/-- Bounding the old standard supports bounds the new costandard supports
in the opposite direction. -/
theorem IsAdapted.supportedOn_costandard_of_standardQuotient (h : IsAdapted D)
    (s : PartialOrder I)
    (hs : ∀ i, D.supportedOn {j | s.le j i} (standardQuotient D.P i)) (i : I) :
    D.supportedOn {j | j ≤ i} (letI := s.toPreorder.toLE; costandard E i) := by
  refine (D.supportedOn_iff _ _).mpr fun j hj f ↦ ?_
  by_contra hf
  obtain ⟨k, ⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩ :=
    h.exists_support_pair hι f (letI := s.toPreorder.toLE; costandardι E i)
      (fun e ↦ hf (zero_of_comp_mono _ e))
  have hki : s.le k i :=
    D.mem_of_supportedOn_of_ne_zero (supportedOn_costandard (r := s.toPreorder.toLE) hι i) u hu
  have hik : s.le i k := D.mem_of_supportedOn_of_ne_zero (hs k) w hw
  obtain rfl := s.le_antisymm k i hki hik
  exact hj (D.mem_of_supportedOn_of_ne_zero (supportedOn_costandard hι _) v hv)

/-- Bounding the old costandard supports bounds the new standard supports
in the opposite direction. -/
theorem IsAdapted.supportedOn_standardQuotient_of_costandard (h : IsAdapted D)
    (s : PartialOrder I)
    (hs : ∀ i, D.supportedOn {j | s.le j i} (costandard E i)) (i : I) :
    D.supportedOn {j | j ≤ i} (letI := s.toPreorder.toLE; standardQuotient D.P i) := by
  refine (D.supportedOn_iff _ _).mpr fun j hj f ↦ ?_
  by_contra hf
  obtain ⟨g, hg⟩ :=
    ((D.cover j).isEssentialEpi.exists_ne_zero_iff_of_isEssentialMono (hι j)).mp ⟨f, hf⟩
  obtain ⟨k, ⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩ :=
    h.exists_support_pair hι (letI := s.toPreorder.toLE; standardQuotientπ D.P i) g
      (fun e ↦ hg (zero_of_epi_comp _ e))
  have hki : s.le k i :=
    D.mem_of_supportedOn_of_ne_zero
      (letI := s.toPreorder.toLE; supportedOn_standardQuotient D i) u hu
  have hik : s.le i k := D.mem_of_supportedOn_of_ne_zero (hs k) v hv
  obtain rfl := s.le_antisymm k i hki hik
  exact hj (D.mem_of_supportedOn_of_ne_zero (supportedOn_standardQuotient D _) w hw)

end TauCeti.StratifiedAlgebras
