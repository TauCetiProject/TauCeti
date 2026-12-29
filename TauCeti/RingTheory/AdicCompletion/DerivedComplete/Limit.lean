/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.DerivedLimit
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete

/-!
# Derived limits of derived complete objects

* `DerivedCategory.derivedComplete_derivedLimit` proves that derived completeness passes from
  the stages of a tower to its derived limit. The fibre triangle reduces this to completeness
  of the product complex, which can be checked on cohomology since products of modules are exact.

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
    derivedComplete I ((derivedLimit R).obj M) := by
  let P := productFunctor.{u} R
  have := P.preservesFiniteLimits_of_preservesHomology
  have := P.preservesFiniteColimits_of_preservesHomology
  have hp : derivedComplete I (P.mapDerivedCategory.obj M) := by
    refine derivedComplete_iff_isDerivedComplete_homology.2 fun i ↦ ?_
    have hc : IsDerivedComplete I ((homologyFunctor _ i).obj M).Product := by
      refine IsDerivedComplete.pi fun n ↦ ?_
      let F := (evaluation ℕᵒᵖ (ModuleCat.{u} R)).obj (op n)
      exact (derivedComplete_iff_isDerivedComplete_homology.1 (h n) i).of_linearEquiv
        ((F.mapDerivedCategoryCompHomologyFunctorIso i).app M).toLinearEquiv
    exact hc.of_linearEquiv
      ((P.mapDerivedCategoryCompHomologyFunctorIso i).app M).symm.toLinearEquiv
  let K := Q.objPreimage M
  have hK : derivedComplete I (Q.obj ((productComplexFunctor R).obj K)) :=
    (derivedComplete I).prop_of_iso
      (P.mapDerivedCategory.mapIso (Q.objObjPreimageIso M).symm ≪≫
        P.mapDerivedCategoryFactors.app K) hp
  let e := ((derivedLimitFactors R).app K).symm ≪≫
    (derivedLimit R).mapIso (Q.objObjPreimageIso M)
  exact (derivedComplete I).prop_of_iso e
    ((derivedComplete I).ext_of_isTriangulatedClosed₁ _
      (homotopyLimitTriangle_distinguished K) hK hK)

end DerivedCategory
