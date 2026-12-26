/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.PartitionDescent
public import TauCeti.RingTheory.Perfectoid.PadicTest.Partitions
public import TauCeti.RingTheory.TestRing

/-!
# Zariski descent for the generic rings of `p`-adic tests

The coefficients `S ↦ T = S[1/p]` on `p`-adic tests have partitions along the rings `S` of the
tests (`TauCeti.PadicTest.hasPartitions_genericAddCommGrp`). An element of `T` is a unit multiple
of an element of `S`, and `S` is a test ring, so any two elements of `T` become comparable for
divisibility after splitting along an idempotent of `S`
(`TauCeti.IsTestRing.exists_isIdempotentElem_dvd_algebraMap_mul`). Hence, for any functor `Θ` to
`p`-adic tests, coefficients with partitions along the rings of the tests `Θ c` have Zariski
descent for their rings `T`, with any `k`-algebra structure
(`TauCeti.PadicTest.hasZariskiDescent_genericAlgFunctor`); in particular `S ↦ S[1/p]` does
(`TauCeti.PadicTest.hasZariskiDescent_genericAddCommGrp`).

## Main results

* `TauCeti.PadicTest.hasZariskiDescent_genericAlgFunctor`: Zariski descent for the rings `T` from
  partitions along the rings `S`, for any functor to `p`-adic tests.
* `TauCeti.PadicTest.hasZariskiDescent_genericAddCommGrp`: `S ↦ S[1/p]`, raised to the universe
  of the category of tests, has Zariski descent for the rings `S[1/p]` of
  `PadicTest.genericAlgFunctor ψ`.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/HodgeTate/GenericFibre.lean`: declaration
  `New.Variety.hasZariskiDescent_genericOver`; and file
  `src/Lib/PadicComparison/HodgeTate/Map.lean`: declaration
  `New.Variety.hasPartitions_genericCoeff`. There the partitions come from the period rings; here
  they come from `TauCeti.PadicTest.bijective_prod_genericRing`.
-/

public section

noncomputable section

universe t t' w u u' v'

open CategoryTheory Abelian

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

variable {k : Type u} [CommRing k]

/-- **Zariski descent for the generic rings of `p`-adic tests.** For a functor `Θ` from `C` to
`p`-adic tests, a coefficient functor on `C` with partitions along the rings `S` of the tests
`Θ c` has Zariski descent for their generic rings `T = S[1/p]`. -/
theorem hasZariskiDescent_genericAlgFunctor {C : Type u'} [Category.{v'} C]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u' v' w})]
    [∀ X : C ⥤ Type (max u' v' w), HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{max u' v' w})]
    (Θ : C ⥤ PadicTest p R) (ψ : k →+* Localization.Away (p : R))
    {F : C ⥤ AddCommGrpCat.{max u' v' w}} (hF : HasPartitions (Θ ⋙ ringFunctor) F) :
    HasZariskiDescent.{t} (Θ ⋙ genericAlgFunctor ψ ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat.{u})
      F :=
  -- `S → T` is injective, and two elements of `T` are comparable after splitting along an
  -- idempotent of `S`
  have hη (c : C) : ConcreteCategory.hom ((Θ.whiskerLeft (ringToGenericAlg ψ)).app c) =
      algebraMap (Θ.obj c).ProdRing (Θ.obj c).GenericRing :=
    ringToGenericAlg_app_hom ψ (Θ.obj c)
  hF.hasZariskiDescent (Θ.whiskerLeft (ringToGenericAlg ψ))
    (fun c ↦ hη c ▸ (Θ.obj c).algebraMap_genericRing_injective)
    fun c x y ↦ hη c ▸ IsTestRing.exists_isIdempotentElem_dvd_algebraMap_mul
      (B := (Θ.obj c).GenericRing) (Submonoid.powers (p : (Θ.obj c).ProdRing)) x y

/-- **Zariski descent for the generic rings of `p`-adic tests.** The coefficients `S ↦ S[1/p]`,
raised to the universe of the category of tests, have Zariski descent for the rings `S[1/p]`. -/
theorem hasZariskiDescent_genericAddCommGrp (ψ : k →+* Localization.Away (p : R))
    [HasExt.{t} (PadicTest p R ⥤ AddCommGrpCat.{u + 1})]
    [∀ X : PadicTest p R ⥤ Type (u + 1), HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{u + 1})] :
    HasZariskiDescent.{t} (genericAlgFunctor ψ ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat.{u})
      (genericAddCommGrp p R ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}) :=
  hasZariskiDescent_genericAlgFunctor.{t, t', u, u, u + 1, u} (𝟭 _) ψ
    (hasPartitions_genericAddCommGrp p R).ulift

end TauCeti.PadicTest
