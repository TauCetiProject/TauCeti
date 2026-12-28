/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.ShiftedFree

/-!
# Complete filtrations with a noetherian associated graded ring

Let `F` be a decreasing ideal filtration of a possibly noncommutative ring `A` which is complete
and separated (`TauCeti.IsCompleteFiltration`): `⋂ₙ Fⁿ = 0`, and every sequence whose successive
differences lie in `F⁰, F¹, F², …` converges. If the associated graded ring `gr A` is left
noetherian, then so is `A`. No hypothesis such as `F¹ ⊆ Jac(A)` is needed; it follows from
completeness.

We specialize strict generation in a shifted free module to one coordinate of weight zero.
The proof lifts generators. For a left ideal `J` of `A`, the principal symbols of elements of `J`
span a left ideal of `gr A`, which is finitely generated, by symbols of finitely many `gᵢ ∈ J` of
orders `dᵢ`. The symbol of any `x ∈ J ∩ Fⁿ` is then a combination of the symbols of the `gᵢ`;
reading off its degree-`n` component gives `aᵢ ∈ Fⁿ⁻ᵈⁱ` with `x - ∑ aᵢ gᵢ ∈ J ∩ Fⁿ⁺¹`. Repeating
this on the error produces coefficient series which converge by completeness, and their limits
`cᵢ` satisfy `x - ∑ cᵢ gᵢ ∈ ⋂ₙ Fⁿ = 0`. Hence the `gᵢ` generate `J`.

This is the noetherian half of the transfer from graded to filtered rings used for Iwasawa
algebras of compact `p`-adic analytic groups, whose associated graded rings for suitable
filtrations are polynomial rings or their skew analogues. The right-sided statement, for the
opposite ring, is in `TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Opposite`.

## Main results

* `TauCeti.AlgFiltration.isNoetherianRing_of_isNoetherianRing_associatedGraded`: a complete
  separated filtered ring with left noetherian associated graded ring is left noetherian.

## References

* P. Schneider and J. Teitelbaum, *Algebras of `p`-adic distributions and admissible
  representations*, Invent. Math. 153 (2003), Proposition 1.1 and Lemma 1.4.
* J.-E. Björk, *Filtered Noetherian rings*, in *Noetherian rings and their applications*, Math.
  Surveys Monogr. 24 (1987).
-/

public section

namespace TauCeti.AlgFiltration

variable {A : Type*} [Ring A] {F : AlgFiltration A}

/-- A ring with a complete separated decreasing ideal filtration whose associated graded ring is
left noetherian is left noetherian. -/
theorem isNoetherianRing_of_isNoetherianRing_associatedGraded (hF : IsCompleteFiltration F.ideal)
    [IsNoetherianRing F.AssociatedGraded] :
    IsNoetherianRing A := by
  have : IsNoetherian A (Unit → A) := by
    refine ⟨fun K => ?_⟩
    obtain ⟨_, _, _, _, h⟩ := exists_strict_generators hF (fun _ => 0) K
    specialize h 0
    rw [shiftedPi_zero, shiftedPi_zero, Submodule.map_top, top_inf_eq] at h
    rw [← h]
    exact Submodule.fg_range _
  exact isNoetherian_of_linearEquiv (LinearEquiv.piUnique A fun _ : Unit => A)

end TauCeti.AlgFiltration
