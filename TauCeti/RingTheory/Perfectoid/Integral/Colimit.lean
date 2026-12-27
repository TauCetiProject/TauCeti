/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import TauCeti.RingTheory.Perfectoid.Integral.Completion
import TauCeti.Algebra.Category.Ring.FilteredColimits
import TauCeti.RingTheory.Ideal.Quotient.Frobenius.Colimit

/-!
# Completed filtered colimits that are integral perfectoid

Let `F` be a filtered diagram of commutative rings with elements `π j ∈ F j` that the transition
maps preserve, and let `ϖ` be their common image in the colimit `A`. Suppose that each `π j` is a
nonzerodivisor with `π j ^ p ∣ p` and that each relative Frobenius
`F j ⧸ π j → F j ⧸ π j ^ p`, `[x] ↦ [x ^ p]`, is bijective. Then `ϖ` is a nonzerodivisor of `A`,
the relative Frobenius `A ⧸ ϖ → A ⧸ ϖ ^ p` is bijective, and the `ϖ`-adic completion of `A` is
integral perfectoid. No flatness, injectivity or density of the transition maps is assumed.

The intended use is for perfectoid Tate rings `R j` with `F j` the ring of power-bounded elements of
`R j` and compatible pseudo-uniformizers `π j`: the completion is meant to be a ring of definition
of the completed filtered colimit of the `R j`. That application is not proved here.

## Main results

* `TauCeti.Perfectoid.isIntegralPerfectoid_adicCompletion_of_isColimit`: the completed filtered
  colimit is integral perfectoid.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Lemma 3.10.
-/

public section

open CategoryTheory Limits Ideal
open scoped nonZeroDivisors

universe u

namespace TauCeti.Perfectoid

variable {J : Type*} [Category* J] [IsFiltered J] {F : J ⥤ CommRingCat.{u}}
  [PreservesColimit F (forget CommRingCat.{u})] {c : Cocone F}
  {π : ∀ j, F.obj j} {ϖ : c.pt}

variable {p : ℕ} [Fact p.Prime]

/-- **The completed filtered colimit is integral perfectoid.** Let `π j` be nonzerodivisors with
`π j ^ p ∣ p` in the rings of a filtered diagram, preserved by the transition maps, such that each
relative Frobenius `F j ⧸ π j → F j ⧸ π j ^ p` is bijective. Then the `ϖ`-adic completion of the
colimit, for `ϖ` the common image of the `π j`, is integral perfectoid. -/
theorem isIntegralPerfectoid_adicCompletion_of_isColimit (hc : IsColimit c)
    (hπ : ∀ ⦃i j⦄ (a : i ⟶ j), F.map a (π i) = π j) (hϖ : ∀ j, c.ι.app j (π j) = ϖ)
    (hreg : ∀ j, π j ∈ (F.obj j)⁰) {h : ∀ j, π j ^ p ∣ (p : F.obj j)}
    (hbij : ∀ j, Function.Bijective (frobeniusModPow p (h j))) :
    IsIntegralPerfectoid p (AdicCompletion (span {ϖ}) c.pt) := by
  obtain ⟨j⟩ := IsFiltered.nonempty (C := J)
  have hdvd : ϖ ^ p ∣ (p : c.pt) := by
    simpa only [map_pow, map_natCast, hϖ] using map_dvd (c.ι.app j).hom (h j)
  exact isIntegralPerfectoid_adicCompletion_of_bijective_frobeniusModPow
    (CommRingCat.mem_nonZeroDivisors_of_isColimit hc hπ hϖ hreg) hdvd
    (frobeniusModPow_bijective_of_isColimit hc hπ hϖ hbij hdvd)

end TauCeti.Perfectoid
