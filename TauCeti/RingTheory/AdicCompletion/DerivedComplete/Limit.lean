/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.DerivedLimit
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Localization

/-!
# Derived limits of derived complete objects

* `DerivedCategory.derivedComplete_derivedLimit`: for any ideal of a commutative ring,
  derived completeness passes from all stages of a tower to its derived limit.
* `DerivedCategory.derivedCompleteAt_derivedLimit`: the same holds for derived completeness
  at any multiplicative submonoid.

## References

* B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, §3.4, after Definition 3.4.1.
* [Stacks, Tag 091D](https://stacks.math.columbia.edu/tag/091D).
-/

public section

open CategoryTheory Opposite TauCeti

universe w w' u

namespace DerivedCategory

open ModuleTower

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleTower.{u} R)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- The derived limit of a tower with derived `I`-complete stages is derived `I`-complete. -/
theorem derivedComplete_derivedLimit {I : Ideal R} (M : DerivedCategory (ModuleTower.{u} R))
    (h : ∀ n : ℕ, derivedComplete I
      (((evaluation ℕᵒᵖ (ModuleCat.{u} R)).obj (op n)).mapDerivedCategory.obj M)) :
    derivedComplete I ((derivedLimit R).obj M) :=
  (derivedComplete I).prop_derivedLimit M h

/-- If every stage is derived complete at the submonoid `S`, so is the derived limit. -/
theorem derivedCompleteAt_derivedLimit {S : Submonoid R} (M : DerivedCategory (ModuleTower.{u} R))
    (h : ∀ n : ℕ, derivedCompleteAt S
      (((evaluation ℕᵒᵖ (ModuleCat.{u} R)).obj (op n)).mapDerivedCategory.obj M)) :
    derivedCompleteAt S ((derivedLimit R).obj M) :=
  (derivedCompleteAt S).prop_derivedLimit M h

end DerivedCategory
