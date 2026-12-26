/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.AffineDescent
public import TauCeti.RingTheory.Perfectoid.PadicTest.Covering

/-!
# Flat base change for represented functors on `p`-adic tests

For every `R`-algebra `A`, the functor `S ↦ Hom_R(A, S)` of `p`-adic tests is the restriction
of a represented, hence affinely covered, functor along the underlying-algebra functor
`TauCeti.PadicTest.algFunctor`, which is fully faithful and has covering points
(`TauCeti.PadicTest.hasCoveringPoints_algFunctor`). So
`CategoryTheory.Functor.IsAffinelyCovered.hasFlatBaseChange` shows that its free abelian functor
has flat base change.

* `TauCeti.PadicTest.hasFlatBaseChange_algFunctor_coyoneda`: flat base change for
  `Hom_R(A, -)` on tests.

## Provenance

Adapted from `New.Variety.hasFlatBaseChange_of_iso_reprBy` in
`src/Lib/PadicComparison/Descent/TestCovers.lean` of `leanprover-community/riemann-hypothesis` at
`bc0e48a9c6` (Apache 2.0, descended from `lsernau/grh-lean`).
-/

public section

universe u t

open CategoryTheory CategoryTheory.Functor

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

/-- For every `R`-algebra `A`, the free abelian functor on `S ↦ Hom_R(A, S)` on `p`-adic tests
has flat base change. -/
theorem hasFlatBaseChange_algFunctor_coyoneda [HasExt.{t} (PadicTest p R ⥤ AddCommGrpCat.{u})]
    (A : CommAlgCat.{u} R) :
    HasFlatBaseChange.{t}
      ((algFunctor (p := p) (R := R) ⋙ coyoneda.obj (Opposite.op A)) ⋙ AddCommGrpCat.free) :=
  (isAffinelyCovered_coyoneda _ A).hasFlatBaseChange _ hasCoveringPoints_algFunctor

end TauCeti.PadicTest
